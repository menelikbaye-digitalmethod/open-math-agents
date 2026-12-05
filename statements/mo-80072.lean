import Mathlib

namespace OMA.S_mo_80072

open MvPolynomial

variable (k : Type*) [Field k] {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))

/-- The subalgebra fixed by all variable permutations in H. -/
def invariants : Subalgebra k (MvPolynomial (Fin n) k) where
  carrier := {p | ∀ g : H, rename (g.val : Fin n → Fin n) p = p}
  algebraMap_mem' c g := rename_C _ c
  add_mem' hp hq g := by rw [map_add, hp g, hq g]
  mul_mem' hp hq g := by rw [map_mul, hp g, hq g]

/-- The fully symmetric elements inside the H-invariants. -/
def symmetricElements : Set (invariants k H) := {p | p.val.IsSymmetric}

/-- Modding out by this vector subspace removes symmetric elements and
products of two invariants vanishing at the origin. -/
noncomputable def relations : Submodule k (invariants k H) :=
  Submodule.span k (symmetricElements k H ∪
    {p | ∃ a b : invariants k H, constantCoeff a.val = 0 ∧
      constantCoeff b.val = 0 ∧ p = a * b})

/-- The dimension of relative indecomposables gives the least number of algebra
generators over the symmetric polynomials. Taking m = 1 tests monogenicity. -/
theorem main : ∀ (k : Type*) [Field k] (n : ℕ) (_ : 0 < n)
    (H : Subgroup (Equiv.Perm (Fin n))) (m : ℕ),
    (∃ s : Finset (invariants k H), s.card ≤ m ∧
      Algebra.adjoin k (symmetricElements k H ∪ (s : Set (invariants k H))) = ⊤) ↔
    Module.finrank k (invariants k H ⧸ relations k H) ≤ m := by sorry

end OMA.S_mo_80072
