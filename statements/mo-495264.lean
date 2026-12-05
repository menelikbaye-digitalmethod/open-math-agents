import Mathlib.Logic.Basic
import Mathlib.Order.Basic

/-!
# Is ZF-Reg. + Cyclic Extensionality bi-intepretable with ZF?

Source: https://mathoverflow.net/questions/495264
Credit: @yhay81

The question proposes the axiom schema of Cyclic Extensionality: for `n = 1, 2, 3, …` and a
formula `φ^a`,

  `∀ a [∀ y (y ∈ a ↔ φ^a) → ∃ x₁ … xₙ (x₁ ∈ ⋯ ∈ xₙ ∧ x₁ = xₙ = a)] →`
  `∀ a ∀ b (∀ y (y ∈ a ↔ φ^a) ∧ ∀ y (y ∈ b ↔ φ^b) → a = b)`,

and asks whether `ZF − Regularity` plus this schema is bi-interpretable with `ZF`. That
question is not stated here. Stated are the two claims Emil Jeřábek makes about the schema
in the comments.

The membership relation is an arbitrary relation `mem` on a type `A` (`mem y a` is `y ∈ a`).
`Cyc mem a n` says there is a membership cycle of length `n` through `a`:
`a = x₀ ∈ x₁ ∈ ⋯ ∈ xₙ = a`. The `n`-th instance of the schema as written has the `n − 1`
membership steps `x₁ ∈ ⋯ ∈ xₙ`, so it is `Schema mem (n - 1) φ` below; `Schema mem n φ`
asks for a cycle of length `n`, the corrected form (`∃ x₀, …, xₙ`) that the comment suggests.
The formula `φ^a` becomes a predicate `φ y a` (and `φ^b` is `φ y b`); the schema is assumed for
every predicate, not only for first-order formulas, but the proof uses only the formula
`y ∈ a ∨ ¬ ∃ x₀ … xₙ (a = x₀ ∈ ⋯ ∈ xₙ = a)` from the comment.

1. As written, the instance `n = 1` already forces all sets to be equal: its hypothesis is
   satisfied by every formula, since the cycle condition is empty.
2. With the corrected schema (cycles of length `n` for every `n ≥ 1`), if there is no universal
   set (as in `ZF − Regularity`, by separation), there is at most one cyclic set: any two
   elements with membership cycles of lengths `p ≥ 1` and `q ≥ 1` are equal.
-/

namespace OMA.S_mo_495264

/-- A membership cycle of length `n` through `a`: `a = x 0 ∈ x 1 ∈ ⋯ ∈ x n = a`. -/
def Cyc {A : Type} (mem : A → A → Prop) (a : A) (n : ℕ) : Prop :=
  ∃ x : ℕ → A, x 0 = a ∧ x n = a ∧ ∀ i < n, mem (x i) (x (i + 1))

/-- The instance of Cyclic Extensionality for the formula `φ` with cycles of length `n`. -/
def Schema {A : Type} (mem : A → A → Prop) (n : ℕ) (φ : A → A → Prop) : Prop :=
  (∀ a, (∀ y, mem y a ↔ φ y a) → Cyc mem a n) →
    ∀ a b, (∀ y, mem y a ↔ φ y a) → (∀ y, mem y b ↔ φ y b) → a = b

theorem main :
    ∀ (A : Type) (mem : A → A → Prop),
      ((∀ φ, Schema mem (1 - 1) φ) → ∀ a b : A, a = b) ∧
      ((∀ a, ∃ y, ¬ mem y a) → (∀ n, 1 ≤ n → ∀ φ, Schema mem n φ) →
        ∀ a b : A, (∃ p, 1 ≤ p ∧ Cyc mem a p) → (∃ q, 1 ≤ q ∧ Cyc mem b q) → a = b) := by
  sorry

end OMA.S_mo_495264
