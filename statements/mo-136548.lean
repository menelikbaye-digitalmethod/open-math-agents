import Mathlib

/-!
# Ring of Witt Vectors and Tensor product of Fields

Source: https://mathoverflow.net/questions/136548

Let `p` be a prime, `k₁` a finite field of characteristic `p`, and `k` a perfect field of
characteristic `p`. Suppose `k₁ ⊗[ZMod p] k ≃+* Π i : Fin n, l i` where each `l i` is a finite
field extension of `k` (compatible with the `k`-algebra structure). Then
`WittVector p k₁ ⊗[ℤ_[p]] WittVector p k ≃+* Π i : Fin n, WittVector p (l i)`.
-/

namespace OMA.S_mo_136548

open scoped TensorProduct

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (k₁ k : Type) [Field k₁] [Finite k₁] [CharP k₁ p] [Algebra (ZMod p) k₁]
      [Field k] [PerfectField k] [CharP k p] [Algebra (ZMod p) k]
      (n : ℕ) (l : Fin n → Type) [∀ i, Field (l i)] [∀ i, Algebra k (l i)]
      [∀ i, Module.Finite k (l i)]
      (e : k₁ ⊗[ZMod p] k ≃+* Π i : Fin n, l i),
      (∀ (c : k) (i : Fin n), (e (1 ⊗ₜ[ZMod p] c)) i = algebraMap k (l i) c) →
      letI := ((WittVector.map (algebraMap (ZMod p) k₁)).comp
        (WittVector.equiv p).symm.toRingHom).toAlgebra
      letI := ((WittVector.map (algebraMap (ZMod p) k)).comp
        (WittVector.equiv p).symm.toRingHom).toAlgebra
      Nonempty (WittVector p k₁ ⊗[ℤ_[p]] WittVector p k ≃+* Π i : Fin n, WittVector p (l i)) := by
  sorry

end OMA.S_mo_136548
