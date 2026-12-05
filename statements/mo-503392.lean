import Mathlib

/-!
# Highest-weight vectors from a simple-root string

Source: https://mathoverflow.net/questions/503392
Credit: @romechenko

The strings are normalized so the raising operator sends each successive
vector to the preceding one. Alternating tensor sums then cancel under
raising. For a simple root, the other simple raising operators commute
with the chosen lowering operator.
-/

namespace OMA.S_mo_503392

open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def rootString (F : V →ₗ[K] V) (v : V) (m : ℕ) : ℕ → V
  | 0 => v
  | j + 1 => (((j : K) + 1) * ((m : K) - (j : K)))⁻¹ • F (rootString F v m j)

noncomputable def tensorVector (F : V →ₗ[K] V) (v : V) (m k : ℕ) : V ⊗[K] V :=
  ∑ j ∈ Finset.range (k + 1),
    ((-1 : K) ^ j) • (rootString F v m j ⊗ₜ[K] rootString F v m (k - j))

noncomputable def diagonalAction (A : V →ₗ[K] V) : V ⊗[K] V →ₗ[K] V ⊗[K] V :=
  TensorProduct.map A LinearMap.id + TensorProduct.map LinearMap.id A

/-- The k-th alternating tensor sum is a nonzero highest-weight vector for
each k up to the simple-root highest weight. Its swap parity is (-1)^k. -/
theorem main :
    ∀ (K V I : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      (E : I → V →ₗ[K] V) (i : I) (F H : V →ₗ[K] V) (v : V) (m : ℕ),
      v ≠ 0 → (∀ j : I, E j v = 0) → H v = (m : K) • v →
      (E i).comp F - F.comp (E i) = H →
      H.comp F - F.comp H = (-2 : K) • F →
      (∀ j : I, j ≠ i → (E j).comp F = F.comp (E j)) →
      ∀ k : ℕ, k ≤ m →
        let w := tensorVector F v m k
        w ≠ 0 ∧ (∀ j : I, diagonalAction (E j) w = 0) ∧
        diagonalAction H w = (2 * (m : K) - 2 * (k : K)) • w ∧
        TensorProduct.comm K V V w = ((-1 : K) ^ k) • w := by
  sorry

end OMA.S_mo_503392
