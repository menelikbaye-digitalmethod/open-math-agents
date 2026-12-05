import Mathlib

/-! Source: https://mathoverflow.net/questions/92751 -/

namespace OMA.S_mo_92751

instance linearAction (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    MulAction (V ≃ₗ[K] V) (Submodule K V) where
  smul g P := P.map g.toLinearMap
  one_smul P := Submodule.map_id P
  mul_smul g h P := Submodule.map_comp h.toLinearMap g.toLinearMap P

/-- The finite-field Grassmannian of (k)-planes is the homogeneous space
of the general linear group by the stabilizer of any reference (k)-plane.
The stabilizer consists of the invertible linear maps that preserve that plane. -/
theorem main : ∀ (K : Type) [Field K] [Finite K] (n k : ℕ)
    (P : Submodule K (Fin n → K)), Module.finrank K P = k →
    Nonempty ({Q : Submodule K (Fin n → K) // Module.finrank K Q = k} ≃
      ((Fin n → K) ≃ₗ[K] (Fin n → K)) ⧸
        MulAction.stabilizer ((Fin n → K) ≃ₗ[K] (Fin n → K)) P) := by sorry

end OMA.S_mo_92751
