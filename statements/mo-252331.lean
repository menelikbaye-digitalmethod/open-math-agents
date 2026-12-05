import Mathlib

/-! # Young symmetrizer and exterior products: the direct dimension question
Source: https://mathoverflow.net/questions/252331

After choosing a basis of V, its tensor cube is the coefficient space `Cube K n`.
The four terms of `young` send a basis tensor xyz to xyz + yxz - zyx - zxy.
-/
namespace OMA.S_mo_252331

abbrev Cube (K : Type*) (n : ℕ) := (Fin n × Fin n × Fin n) → K

def young (K : Type*) [Field K] (n : ℕ) : Cube K n →ₗ[K] Cube K n where
  toFun f p := f p + f (p.2.1,p.1,p.2.2) - f (p.2.2,p.2.1,p.1) - f (p.2.1,p.2.2,p.1)
  map_add' f g := by ext; simp [Pi.add_apply]; ring
  map_smul' a f := by ext; simp [Pi.smul_apply, smul_eq_mul]; ring

 theorem main : ∀ (K : Type*) [Field K] [CharZero K] (n : ℕ),
    Module.finrank K (LinearMap.range (young K n)) = (n+1)*n*(n-1)/3 := by sorry
end OMA.S_mo_252331
