/-!
# Chapter 5 — Failure, Effects, and `do`

Lean has no `null`, no exceptions, and no ambient mutable state. So how do
you write a program that can fail, or read a file, or count things?

You *return* the effect instead of performing it. `Option` says "might be
missing". `Except` says "might fail, with a reason". `IO` says "talks to the
world". And they all share one interface, which is where `do` comes in.

A word you will see in this chapter: **monad**. Don't worry about it yet.
Section 6 gives the actual definition, and it turns out to be two functions
and nothing else. Until then, read "monad" as a label for *the thing that
decides what `←` means for a given type*. That is genuinely all you need
in sections 1 to 5.
-/

namespace Ch05

/-! ## 1. `Option` — the honest null -/

def safeDiv (a b : Nat) : Option Nat :=
  if b == 0 then none else some (a / b)

#eval safeDiv 10 2
#eval safeDiv 10 0

/-
Now chain three of them. Written by hand, it's a staircase of matches: -/

def calcUgly (a b c : Nat) : Option Nat :=
  match safeDiv 100 a with
  | none => none
  | some x =>
    match safeDiv x b with
    | none => none
    | some y =>
      match safeDiv y c with
      | none => none
      | some z => some (z + 1)

#eval calcUgly 2 5 2

/-! ## 2. `do` — the same thing, unstaircased -/

def calcNice (a b c : Nat) : Option Nat := do
  let x ← safeDiv 100 a
  let y ← safeDiv x b
  let z ← safeDiv y c
  return z + 1

#eval calcNice 2 5 2
#eval calcNice 2 0 2          -- none: the whole chain short-circuits

/-
`let x ← e` means "run `e`; if it produced a value, bind it to `x`;
otherwise stop and propagate the failure." The `←` (type `\l`) is the
*only* new idea. `calcNice` and `calcUgly` compile to the same thing.

The plain `let x := e` (no arrow) is still ordinary binding, no effect.
-/

/-! ## 3. `Except` — failure that explains itself -/

inductive DivError where
  | divByZero
  | notDivisible (a b : Int)
  deriving Repr

/-
### A detour: what `==` actually is

Before we go on, some scaffolding — and an explanation of something that has
been invisible since Chapter 1.

`==` is **not built into the language**. It is notation for a type class
method, exactly the way `+` is notation for `Add.add`:

    class BEq (α : Type) where
      beq : α → α → Bool

`BEq` is short for "Boolean equality". `a == b` means `BEq.beq a b`. Every
`==` you have written so far — `n % 2 == 0`, `compass north == "N"` — went
through this class. `Nat`, `String`, `List` and friends all ship with
instances, so you never noticed. Take the instance away and `==` vanishes:

    structure P where x : Nat
    #eval P.mk 1 == P.mk 1
    -- failed to synthesize instance of type class  BEq P

(This is also what `deriving BEq` did for `Money` in Chapter 4: it asked
Lean to write the instance for you, comparing field by field.)

Now the scaffolding. Exercise 5.7 asks you to compare two `Except` values
with `#guard`, and core Lean provides no `BEq` for `Except`. So without the
instance below, every guard in that exercise would fail to compile for a
reason having nothing to do with monads. We add it ourselves.

Read `[BEq ε] [BEq α]` as: *if* error values can be compared and *if*
success values can be compared, *then* `Except`s can be. A conditional
instance — the same shape as `Describable (List α)` in exercise 4.6. Two
`ok`s match when their payloads do, two `error`s likewise, and an `ok` is
never equal to an `error`.

Note that nothing in the standard library has to know or be recompiled.
-/
instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-- *Exact* integer division: refuse anything that would round.
Both failure modes are real, and one of them carries the offending
numbers along so the caller can report them. -/
def checkedDiv (a b : Int) : Except DivError Int :=
  if b == 0 then .error .divByZero
  else if a % b != 0 then .error (.notDivisible a b)
  else .ok (a / b)

#eval checkedDiv 10 2
#eval checkedDiv 10 0
#eval checkedDiv 10 3      -- would be 3.33...; refused, and says which numbers

/-- Now compare this with `calcNice` above. The two `do` blocks have the
same shape — a run of `let x ← ...` lines and a `return` — but the `←`
does something different in each:

  * in `calcNice`, over `Option`: unwrap a `some`, and abandon the block
    on `none`
  * here, over `Except`: unwrap an `.ok`, and abandon the block on
    `.error e` — carrying `e` out as the result

One notation, two behaviours. You never wrote the "if it failed, stop and
pass the failure along" logic in either case; the *type* supplied it. That
is the whole trick, and the machinery behind it is section 6. -/
def twoDivs (a b c : Int) : Except DivError Int := do
  let x ← checkedDiv a b
  let y ← checkedDiv x c
  return y

#eval twoDivs 100 5 2
#eval twoDivs 100 0 2
#eval twoDivs 100 5 3      -- fails at the *second* step, and says so

/-! ## 4. `IO` — actually doing something -/

def hello : IO Unit := do
  IO.println "Hello from inside IO."
  IO.println "This line runs second, genuinely."

#eval hello

def askAndDouble : IO Unit := do
  let now ← IO.monoMsNow
  IO.println s!"Milliseconds since boot: {now}"

#eval askAndDouble

/-
`#eval` on an `IO` action *runs* it. That makes the InfoView a real
scratchpad — you can print, read the clock, list a directory, all inline.
-/

/-! ## 5. Loops inside `do` -/

def countdown (n : Nat) : IO Unit := do
  for i in List.range n |>.reverse do
    IO.println s!"{i + 1}..."
  IO.println "Liftoff."

#eval countdown 3

/-- Mutable-looking state inside `do`. It's still pure underneath —
`mut` compiles to threading the value through. -/
def sumTo (n : Nat) : Nat := Id.run do
  let mut total := 0
  for i in List.range (n + 1) do
    total := total + i
  return total

#eval sumTo 100

/-
`Id.run` runs the trivial monad — meaning: "I want `do` notation and `mut`,
but no actual effects." This is how you write imperative-looking pure code
in Lean, and it's completely respectable. `sumTo` is a pure function; you
could prove theorems about it.
-/

/-! ## 6. What a monad actually is

Two operations. That's all. -/

#check @pure                  -- α → m α                    ("wrap a value")
#check @bind                  -- m α → (α → m β) → m β      ("then")

#eval (pure 5 : Option Nat)
#eval bind (some 5) (fun x => some (x + 1))
#eval some 5 >>= fun x => some (x + 1)     -- >>= is bind, type \>>=

/-
And `do` is *just* sugar for nested `bind`. Every monad you meet — Option,
Except, IO, State, parsers, probability distributions — is a different
answer to "what does 'then' mean here?"
-/

/-!
## Exercises
-/

/-- **5.1** — Look up a key in a list of key–value pairs.

Such a list — `[("ada", 36), ("alan", 41)]` — is the simplest dictionary
there is; the traditional name for it is an *association list*. Walk it and
return the first value whose key matches, or `none` if none does.

Recall from Chapter 4 that you can destructure a pair in a pattern, so the
cons case can name both halves at once:

    | (k, v) :: rest => ...
-/
def lookup (key : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k == key then some v else lookup key rest

#guard lookup "b" [("a", 1), ("b", 2)] == some 2
#guard lookup "z" [("a", 1), ("b", 2)] == none

/-- **5.2** — Given a name, look up the person's age *and* their city
(from two separate tables) and format them. Use `do`. -/
def ages : List (String × Nat) := [("ada", 36), ("alan", 41)]
def cities : List (String × Nat) := [("ada", 44), ("grace", 55)]

def profile (name : String) : Option String := do
  let a ← lookup name ages
  let c ← lookup name cities
  return s!"{name}: {a} / {c}"

#guard profile "ada" == some "ada: 36 / 44"
#guard profile "alan" == none
#guard profile "grace" == none

/-- **5.3** — The first element of a list, or `none`. Then **5.4** uses it. -/
def head? : List α → Option α
  | [] => none
  | a :: _ => some a

#guard head? [1, 2, 3] == some 1
#guard head? ([] : List Nat) == none

/-- **5.4** — The *second* element of a list, using `do` and `head?` twice.
Hint: you'll want the tail. Match it out, or use `List.tail`. -/
def second? (xs : List α) : Option α := do
  let t ← xs.tail?
  let s ← head? t
  return s

#guard second? [1, 2, 3] == some 2
#guard second? [1] == none
#guard second? ([] : List Nat) == none

/-- **5.5** — Turn a list of `Option`s into an `Option` of a list:
`none` if *any* element is `none`, otherwise all the values.
This is a genuinely useful function (the library calls it `sequence`). -/
def allSome : List (Option α) → Option (List α)
  | [] => some []
  | h :: t => do
      let v ← h              -- the value in this element, or bail out
      let rest ← allSome t   -- the list for everything after it, or bail out
      return v :: rest       -- combine v and rest

#guard allSome [some 1, some 2, some 3] == some [1, 2, 3]
#guard allSome [some 1, none, some 3] == (none : Option (List Nat))
#guard allSome ([] : List (Option Nat)) == some []

/-- **5.6** — A safe square root over `Except`. Reject negatives with a
message; otherwise return the `Float.sqrt`. -/
def safeSqrt (x : Float) : Except String Float :=
  if x < 0 then Except.error "negative input"
  else Except.ok (Float.sqrt x)

#guard safeSqrt 9.0 == Except.ok 3.0
#guard safeSqrt (-1.0) == Except.error "negative input"

/-- **5.7** — Evaluate an expression tree that can divide by zero.
Reuse the `Expr` idea from Chapter 2, now with failure. Use `do`. -/
inductive Expr where
  | lit (n : Int)
  | add (a b : Expr)
  | div (a b : Expr)
  deriving Repr

def Expr.eval : Expr → Except String Int
  | lit n => Except.ok n
  | add a b => do
    let x ← a.eval
    let y ← b.eval
    return x + y
  | div a b => do
      let x ← a.eval
      let y ← b.eval
      if y == 0 then Except.error "divide by zero"
      else return x / y

#guard Expr.eval (.add (.lit 1) (.lit 2)) == Except.ok 3
#guard Expr.eval (.div (.lit 10) (.lit 2)) == Except.ok 5
#guard Expr.eval (.div (.lit 10) (.lit 0)) == Except.error "divide by zero"
#guard Expr.eval (.add (.lit 1) (.div (.lit 1) (.lit 0))) == Except.error "divide by zero"

/-- **5.8** — Sum the *even* numbers from 0 to n, imperatively, with
`Id.run do`, `let mut`, and a `for` loop. -/
def sumEvensTo (n : Nat) : Nat := Id.run do
  let mut total := 0
  for i in List.range (n + 1) do
    if i % 2 == 0 then
      total := total + i
  return total

#guard sumEvensTo 10 == 30
#guard sumEvensTo 0 == 0
#guard sumEvensTo 1 == 0

/-! ## Playground

  * `#eval (← IO.getEnv "HOME")` won't work at top level — but
    `#eval do IO.println (← IO.getEnv "HOME")` will. Why?
  * `#eval IO.FS.readFile "lakefile.toml"` — Lean can touch your disk.
  * Write a `State` monad from scratch:
    `def State (σ α : Type) := σ → α × σ` plus a `Monad` instance.
    It's about fifteen lines and it will teach you more than any explanation.
  * `#eval [1,2,3].flatMap fun x => [x, x*10]` — this is `bind` for lists
    (Lean keeps it under a name rather than the `>>=` operator). What does
    "then" mean for a list? Nondeterminism: *every* choice, all at once.
-/

#eval [1,2,3].flatMap fun x => [x, x*10]

end Ch05
