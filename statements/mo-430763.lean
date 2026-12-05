import Mathlib

/-!
# Embedding a monoid into a group via its monoid ring

Source: https://mathoverflow.net/questions/430763
Credit: @jwr404

Let `M` be a cancellative monoid equipped with a length homomorphism `length : M → (ℕ, +)`
such that `1` is the unique element of length `0`, and let `I = {p ∈ ℤ[M] | ∑_x p(x) = 0}`
be the augmentation ideal of the monoid ring `ℤ[M]`. We formalize the key claimed identity
`(★)` from the post (including the update's cancellativity hypothesis): whether
`⋂_{n > 0} I^n = {0}` holds for every such monoid `M`.
-/

namespace OMA.S_mo_430763

/-- The augmentation ideal `I = {p ∈ ℤ[M] | ∑_x p(x) = 0}` of the monoid ring `ℤ[M]`. -/
noncomputable def augIdeal (M : Type*) [Monoid M] : Set (MonoidAlgebra ℤ M) :=
  {p | MonoidAlgebra.lift ℤ ℤ M (1 : M →* ℤ) p = 0}

/-- The `n`-th power `I^n` of a two-sided ideal `I ⊆ ℤ[M]`, as an additive subgroup. -/
noncomputable def idealPow {M : Type*} [Monoid M] (I : Set (MonoidAlgebra ℤ M)) :
    ℕ → AddSubgroup (MonoidAlgebra ℤ M)
  | 0 => ⊤
  | n + 1 => AddSubgroup.closure {z | ∃ x ∈ I, ∃ y ∈ idealPow I n, z = x * y}

theorem main :
    ∀ (M : Type) [Monoid M] [IsCancelMul M] (length : M → ℕ),
      length 1 = 0 →
      (∀ x y : M, length (x * y) = length x + length y) →
      (∀ x : M, length x = 0 → x = 1) →
      ∀ p : MonoidAlgebra ℤ M,
        (∀ n : ℕ, 0 < n → p ∈ idealPow (augIdeal M) n) → p = 0 := by
  sorry

end OMA.S_mo_430763
