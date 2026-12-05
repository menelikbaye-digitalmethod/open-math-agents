import OMAStatements.S_mo_217986
import Mathlib
open OMA.S_mo_217986
private theorem act {n : ℕ} (F P : M n) : (coeff F).mulVec (vec P) = vec (F.transpose * P + P * F) := by
  funext ⟨a,b⟩
  simp [Matrix.mulVec, dotProduct, coeff, vec, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib, ite_mul, Finset.sum_ite_irrel, Matrix.mul_apply]
  simp [mul_comm]
private theorem scale {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (v : I n → ℝ) : cost x (c • v) = c * cost x v := by
  simp only [cost, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intros; ring
theorem OMA.solution : type_of% @OMA.S_mo_217986.main := by
  intro n m d A Q B K R E t x J F W L h
  constructor
  · rintro ⟨P,hP,hJ⟩
    have e : L.mulVec (vec P) = vec (-W) := by rw [act, eq_neg_of_add_eq_zero_left hP]
    rw [← e, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, scale, hJ]
  · intro hj
    let v := L.adjugate.mulVec (vec (-W))
    let P : M n := fun i j => L.det⁻¹ * v (i,j)
    have hv : vec P = L.det⁻¹ • v := rfl
    refine ⟨P, ?_, ?_⟩
    · have e : L.mulVec (vec P) = vec (-W) := by
        rw [hv, Matrix.mulVec_smul]; dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ h, one_smul]
      rw [act] at e
      ext i j
      have hh := congrFun e (i,j)
      change (F.transpose * P + P * F) i j + W i j = 0
      exact eq_neg_iff_add_eq_zero.mp hh
    · rw [hv, scale]; dsimp only [v]; rw [hj]; field_simp
