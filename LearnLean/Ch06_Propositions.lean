/-!
# Chapter 6 — Propositions Are Types, Proofs Are Programs

Here is the idea the whole system rests on, and you already know enough to
see it. Everything in this chapter is a rearrangement of things you learned
in Chapters 1–5. **You are not learning a new language. You are noticing
that the language you learned was already a proof language.**

The correspondence (Curry–Howard):

| Logic                   | Programming                        |
|-------------------------|------------------------------------|
| proposition `P`         | a type                             |
| proof of `P`            | a value of that type               |
| `P → Q`                 | function type                      |
| `P ∧ Q`                 | pair / structure                   |
| `P ∨ Q`                 | sum type (inductive, 2 ctors)      |
| `True`                  | `Unit` (one trivial value)         |
| `False`                 | `Empty` (no values at all)         |
| `¬P`                    | `P → Empty`                        |
| `∀ x, P x`              | dependent function                 |
| `∃ x, P x`              | dependent pair                     |

Proving something = constructing a value. That's it. That's the trick.

There is a companion applet for this chapter:
`applets/curry-howard.html` — open it in a browser alongside this file.
-/

namespace Ch06

/-! ## 1. A proposition is a type -/

#check (2 + 2 = 4)            -- Prop  ← this is a *type*, not a Bool!
#check (2 + 2 = 5)            -- also Prop. Being false doesn't stop it existing.

/-
`2 + 2 = 5` is a perfectly good type. It just happens to have no values.
"Proving it false" means "showing the type is uninhabited".
-/

#check Prop                   -- Type
#check True
#check False

/-! ## 2. A proof is a term of that type -/

theorem two_plus_two : 2 + 2 = 4 := rfl

#check two_plus_two           -- 2 + 2 = 4

/-
`rfl` is a *value* — the proof of reflexivity, `a = a`. Lean checks that
both sides reduce to the same thing, then accepts `rfl` as inhabiting the
type `2 + 2 = 4`. Nothing else happened. No solver, no search.
-/

#print two_plus_two

/-
`def` works on a proposition too. Proving and defining really are the same
operation — both check that a term has a stated type.
(The `set_option` silences a style linter that would otherwise nag you to
write `theorem` here.)
-/
set_option linter.all false in
def two_plus_two' : 2 + 2 = 4 := rfl

/-
They are not fully interchangeable, though: `def` is the general command,
and `theorem` is `def` restricted to propositions. Try it —

    theorem five : Nat := 5
    -- error: type of theorem `five` is not a proposition

Why the distinction exists: **proof irrelevance**. Any two proofs of the
same proposition are *definitionally* equal, not merely both valid —

    theorem p2 : 2 + 2 = 4 := rfl
    theorem p3 : 2 + 2 = 4 := by decide   -- a different proof term
    example : p2 = p3 := rfl              -- ...yet accepted

Lean does not look inside a proof. Only its existence carries information.
That is emphatically *not* true of data: `4` and `2 + 2` are equal because
they compute to the same value, not because Lean stopped caring.

So `theorem` tells Lean "this is a certificate, not a computation", which
lets it erase the body from compiled code and never unfold it.
-/

/-! ## 3. Implication is just a function -/

variable (P Q R : Prop)

/-- The identity function, retyped. Compare: `def id (x : α) : α := x`. -/
theorem self_implies : P → P :=
  fun h => h

/-- Constant function, retyped. -/
theorem imp_intro : P → (Q → P) :=
  fun hp => fun _ => hp

/-- Function composition, retyped. This is *modus ponens chaining*. -/
theorem imp_trans : (P → Q) → (Q → R) → (P → R) :=
  fun hpq hqr => fun hp => hqr (hpq hp)

/-
Stare at `imp_trans` for a moment. It is literally `∘`. You wrote this
function in Chapter 1 without knowing it was a theorem of propositional
logic.
-/

/-! ## 4. Conjunction is a pair -/

#print And                    -- structure And (a b : Prop) : Prop with left, right

theorem and_comm' : P ∧ Q → Q ∧ P :=
  fun h => ⟨h.right, h.left⟩

/-
`⟨_, _⟩` — the anonymous constructor from Chapter 4, on a structure whose
fields happen to be proofs. `h.left` is field access. Same syntax, same
meaning, and now it's logic.
-/

theorem and_assoc' : (P ∧ Q) ∧ R → P ∧ (Q ∧ R) :=
  fun h => ⟨h.left.left, ⟨h.left.right, h.right⟩⟩

/-! ## 5. Disjunction is a sum type -/

#print Or                     -- inductive Or with inl, inr

theorem or_intro_left : P → P ∨ Q :=
  fun hp => Or.inl hp

/-- To *use* an `Or`, you must handle both cases — a pattern match. -/
theorem or_comm' : P ∨ Q → Q ∨ P :=
  fun h =>
    match h with
    | Or.inl hp => Or.inr hp
    | Or.inr hq => Or.inl hq

/-! ## 6. `False` and negation

`False` is an inductive type with **zero** constructors. Nothing can build
one. So if someone hands you a `False`, they've handed you an impossibility,
and you may conclude anything — that's `False.elim`. -/

#print False
#check @False.elim            -- False → C   (for *any* C)

-- `¬P` is *defined* as `P → False`. Not a primitive.
#print Not

theorem not_not_intro : P → ¬¬P :=
  fun hp => fun hnp => hnp hp

/-
Follow the types: `¬¬P` is `(P → False) → False`. So we take `hnp : P → False`,
and we have `hp : P`, so `hnp hp : False`. Done. Pure function application.
-/

theorem contradiction_implies_anything : P → ¬P → Q :=
  fun hp hnp => absurd hp hnp

/-! ## 7. `∀` is a dependent function, `∃` is a dependent pair -/

theorem forall_example : ∀ n : Nat, n + 0 = n :=
  fun _ => rfl

#check forall_example         -- ∀ (n : Nat), n + 0 = n

/-
Compare the type of a normal function: `Nat → Nat`. Here the *return type*
mentions the argument: `(n : Nat) → n + 0 = n`. That's all `∀` is —
Lean even lets you write it either way.
-/

theorem exists_example : ∃ n : Nat, n * n = 49 :=
  ⟨7, rfl⟩

/-
A proof of `∃ x, P x` is a pair: the witness, and the proof that it works.
Constructive logic has no "there exists but I can't tell you which".
-/

/-! ## 8. Prop vs Bool — a distinction that matters

`isEven 4` is a `Bool`: a value you can compute and branch on.
`4 % 2 = 0` is a `Prop`: a statement you can prove.
`decide` bridges them when the Prop is decidable. -/

#check (4 % 2 == 0)           -- Bool
#check (4 % 2 = 0)            -- Prop
#eval (4 % 2 == 0)            -- true
-- #eval (4 % 2 = 0)          -- error: can't evaluate a Prop

theorem four_is_even : 4 % 2 = 0 := by decide

/-!
## Exercises

**Term mode only** for this chapter — build the proof as a value, using
`fun`, `⟨_, _⟩`, `.left`, `.right`, `Or.inl`, `Or.inr`, and `match`.
No tactics yet; that's Chapter 7. The point is to feel that these are
programs.

Your feedback signal here is the yellow **"declaration uses `sorry`"**
warning. When it disappears, you've proven it.

### The one technique that makes this bearable

Term mode makes you track two things in your head: what you are holding,
and what you still owe. You do not have to. Write `_` wherever you are
stuck, and Lean prints both:

    theorem contrapositive : (P → Q) → (¬Q → ¬P) :=
      fun f => fun g => fun h => _

    don't know how to synthesize placeholder
    context:
    P Q : Prop
    f : P → Q
    g : ¬Q
    h : P
    ⊢ False

Everything above the `⊢` is yours; the line below it is the debt. In VS Code
the `_` gets a red squiggle and the same block appears in the InfoView.

Use it after *every* step. Add a `fun`, look at the new goal, decide the
next move. You can nest them too — writing `g _` will tell you exactly what
`g` wants as its argument. This is the term-mode equivalent of watching the
goal state in Chapter 7, and it turns most of these exercises from puzzles
into bookkeeping.
-/

/-! ### Warm-ups

Three rungs before the real exercises. Each needs exactly one move, and
between them they cover everything the rest of the chapter is built from:
taking a structure apart, putting one together, and applying a function. -/

/-- **6.0a** — Take a pair apart. One `fun`, then reach into `h`.
See `and_comm'` above for the accessor. -/
theorem warmA : P ∧ Q → P :=
  fun f => f.left

/-- **6.0b** — Put a pair together. Two `fun`s, then `⟨_, _⟩`. -/
theorem warmB : P → Q → P ∧ Q :=
  fun h => fun g => ⟨h, g⟩

/-- **6.0c** — Apply a proof to a proof. You will have `f : P → Q` and
`hp : P`, and you owe a `Q`. This is function application, nothing more. -/
theorem warmC : (P → Q) → P → Q :=
  fun f => fun hp => f hp

/-! ### Exercises proper

`6.1` is exactly `6.0b` and `6.0c` combined: introduce three things, build
a pair out of two of them, apply the third to it. -/

/-- **6.1** — Currying, as a theorem of logic. -/
theorem curry : (P ∧ Q → R) → (P → Q → R) :=
  fun h => fun hp => fun hq => h ⟨hp, hq⟩

/-- **6.2** — And uncurrying. -/
theorem uncurry : (P → Q → R) → (P ∧ Q → R) :=
  fun h => fun hpq => h hpq.left hpq.right

/-- **6.3** — Distribute a function over a conjunction. -/
theorem and_map : (P → Q) → (P ∧ R → Q ∧ R) :=
  fun f => fun h => ⟨f h.left, h.right⟩

/-- **6.4** — Case-analysis on the left of a disjunction. -/
theorem or_map : (P → Q) → (P ∨ R → Q ∨ R) :=
  fun f => fun h =>                   -- f: P → Q
    match h with                      -- h: P v R
    | Or.inl hp => Or.inl (f hp)      -- hp : P,  still owe Q ∨ R
    | Or.inr hr => Or.inr hr          -- hr : R,  still owe Q ∨ R

/-- **6.5** — Eliminating a disjunction into a common conclusion.
This is "proof by cases", and it is a `match`. -/
theorem or_elim : (P → R) → (Q → R) → (P ∨ Q → R) :=
  fun pr => fun qr => fun pq =>
    match pq with
    | Or.inl p => pr p
    | Or.inr q => qr q

/-- **6.6** — Contraposition. Remember `¬X` unfolds to `X → False`. -/
theorem contrapositive : (P → Q) → (¬Q → ¬P) :=
  fun f => fun g => fun h => g (f h)

/-- **6.7** — One half of De Morgan. (The other half needs classical logic —
try it and see where you get stuck. That's a real and famous wall.) -/
theorem demorgan : ¬P ∧ ¬Q → ¬(P ∨ Q) :=
  -- f: ~P ^ ~Q
  -- g: P v Q
  fun f => fun pq =>
    match pq with
    | Or.inl p => f.left p
    | Or.inr q => f.right q

/-- **6.8** — From a contradiction, anything. Use `False.elim` or `absurd`. -/
theorem explosion : P ∧ ¬P → Q :=
  -- fun f => absurd f.left f.right
  fun f => (f.right f.left).elim

/-- **6.9** — A witness for an existential. -/
theorem exists_cube : ∃ n : Nat, n * n * n = 27 :=
  ⟨3, rfl⟩

/-! ### Three rungs up to 6.10

`6.10` is the hardest exercise in the chapter — it is the only one that
introduces new *ideas* rather than recombining old ones. Three of them, at
once: predicates that depend on a value, applying a `∀`, and choosing a
witness. These rungs isolate them one at a time. -/

/-- **6.9a** — Applying a `∀`.

`h : ∀ n, p n → q n` is a **function that takes a number**. Feed it `5` and
you get back an ordinary implication `p 5 → q 5`; feed *that* the proof you
were given, and you have your answer. Two applications in a row, like
`add 3 10` — except the first argument is a number and the second is a proof.

No `fun` needed here at all: everything is already in scope. -/
-- p q : Nat → Prop
-- h : ∀ (n : Nat), p n → q n
-- h5 : p 5
-- ⊢ q 5
theorem forall_apply (p q : Nat → Prop) (h : ∀ n, p n → q n) (h5 : p 5) : q 5 :=
  h 5 h5

/-- **6.9b** — Taking an `∃` apart, and putting one back.

You can destructure directly in the binder — `fun ⟨w, hw⟩ => ...` — which
gives you `w : Nat` (the number someone chose) and `hw` (their proof about
it). Then build a new existential with the *same* witness.

No `∀` involved. Just: unpack, discard half of what you found, repack. -/
theorem exists_weaken (p q : Nat → Prop) : (∃ n, p n ∧ q n) → (∃ n, p n) :=
  fun ⟨w, hw⟩ => ⟨w, hw.left⟩

/-- **6.9c** — Both moves together, with a concrete function.

Now the witness has to *change*: you receive a number that satisfies `p`,
and must produce one that satisfies `p` after doubling. `h` is the only
thing that can justify the new one — which is what forces your choice of
witness. Look at what `h` concludes, and put that in the first slot. -/
theorem exists_double (p q : Nat → Prop) (h : ∀ n, p n → q (n + n)) : (∃ n, p n) → (∃ m, q m) :=
  fun ⟨w, hw⟩ => ⟨w + w, h w hw⟩

/-- **6.10** — Exactly `6.9c`, with the doubling replaced by an arbitrary
`f`, and a second predicate. If `6.9c` is solved, this is the same term with
`w + w` replaced by `f w`.

Destructure the incoming pair in the binder: `fun ⟨w, hw⟩ => ...` -/
theorem exists_map (f : Nat → Nat) (p q : Nat → Prop)
    (h : ∀ n, p n → q (f n)) : (∃ n, p n) → (∃ m, q m) :=
  -- after `fun ⟨w, hw⟩ =>` you will have:
  --   h  : ∀ (n : Nat), p n → q (f n)
  --   w  : Nat
  --   hw : p w
  --   ⊢ ∃ m, q m
  fun ⟨w, hw⟩ => ⟨f w, h w hw⟩

theorem exists_double_with_map (p q : Nat → Prop) (h : ∀ n, p n → q (n + n)) : (∃ n, p n) → (∃ m, q m) :=
  exists_map (fun n => n + n) p q h

/-! ## Playground

  * Try to prove `¬¬P → P`. You will fail. This is **not** your fault:
    it's not provable constructively. Lean offers `Classical.byContradiction`
    as an axiom when you want it. `#check Classical.em`.
  * `#print axioms two_plus_two` — see exactly what a proof depends on.
    Now try `#print axioms` on a theorem you proved with `Classical.em`.
  * What is `Nat.le`? `#print Nat.le`. Ordering is an inductive type too.
  * `#check @Eq` — even equality is just an inductive family with one
    constructor, `rfl`. Everything is made of the same three ideas.
-/

#print axioms two_plus_two

end Ch06
