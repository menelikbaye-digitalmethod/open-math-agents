import Mathlib

/-!
# Existence of a shift invariant selection map

Source: https://mathoverflow.net/questions/257111 (2016).
Credit: @yhay81

Let `X` and `Y` be two sets and `F` a map from `X^ℤ` to the nonempty subsets of `Y^ℤ`. Let `τ`
be the backshift on `X^ℤ` or `Y^ℤ`, `τ (…, x₋₁, x₀, x₁, …) = (…, x₀, x₁, x₂, …)`, that is
`(τ x) i = x (i + 1)`. Suppose that `F (τ x) = τ (F x)`, where `τ` of a set is the set of the
shifted elements. Does there exist a map `f : X^ℤ → Y^ℤ` such that `f x ∈ F x` and
`f ∘ τ = τ ∘ f`?

Here `X` and `Y` are arbitrary types, sequences are functions `ℤ → X`, and `τ S` for a set `S`
is the image `shift '' S`.
-/

namespace OMA.S_mo_257111

/-- The backshift `(τ x) i = x (i + 1)`. -/
def shift {α : Type} (x : ℤ → α) : ℤ → α := fun i => x (i + 1)

/-- Every shift-equivariant map `F` to nonempty sets has a shift-equivariant selection. -/
theorem main :
    ∀ (X Y : Type) (F : (ℤ → X) → Set (ℤ → Y)), (∀ x, (F x).Nonempty) →
      (∀ x, F (shift x) = shift '' F x) →
      ∃ f : (ℤ → X) → (ℤ → Y), (∀ x, f x ∈ F x) ∧ ∀ x, f (shift x) = shift (f x) := by
  sorry

end OMA.S_mo_257111
