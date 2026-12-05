import OMAStatements.S_mo_96765
import Mathlib
open TensorProduct MvPolynomial OMA.S_mo_96765
private theorem swap {n : ℕ} (s : List (Fin n)) (i : Fin n) :
 ((-1 : ℂ)^s.length) • (wedge s * dx i) = dx i * wedge s := by
 induction s with
 | nil => simp [wedge]
 | cons j s ih =>
   have h : -(dx j * dx i) = dx i * dx j := by
     apply neg_eq_iff_add_eq_zero.mpr
     exact ExteriorAlgebra.ι_add_mul_swap _ _
   simp only [List.length_cons, pow_succ, wedge, List.map_cons, List.prod_cons] at ih ⊢
   rw [mul_neg_one, neg_smul, mul_assoc, ← Algebra.mul_smul_comm, ih, ← mul_assoc, ← neg_mul, h, mul_assoc]
theorem OMA.solution : type_of% @OMA.S_mo_96765.main := by
 intro n
 classical
 let D : Forms n →ₗ[ℂ] Forms n := ∑ i : Fin n, TensorProduct.map (pderiv i).toLinearMap (LinearMap.mulLeft ℂ (dx i))
 have act (p : P n) (a : E n) : D (p ⊗ₜ[ℂ] a) = ∑ i, pderiv i p ⊗ₜ[ℂ] (dx i * a) := by simp [D]
 refine ⟨D, ?_, ?_, act, ?_⟩
 · intro i
   simp [act, pderiv_X, Pi.single_apply, ite_tmul]
 · intro i
   simp [act]
 · intro p q s b
   simp only [Algebra.TensorProduct.tmul_mul_tmul, act, pderiv_mul, TensorProduct.add_tmul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
   congr 1
   · apply Finset.sum_congr rfl
     intro i _
     simp [mul_assoc]
   · apply Finset.sum_congr rfl
     intro i _
     rw [← TensorProduct.tmul_smul, ← mul_assoc (wedge s), ← Algebra.smul_mul_assoc, swap, mul_assoc]
