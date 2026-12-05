import OMAStatements.S_mo_459818

open OMA.S_mo_459818 Matrix
open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_459818.main := by
  intro n g _ _ x
  let D := fderiv ℝ g x
  let B := Pi.basisFun ℝ (Fin n)
  let T : E n →ₗ[ℝ] E n →ₗ[ℝ] E n :=
    Matrix.toLin'.toLinearMap.comp (D.toLinearMap.comp (g x).mulVecLin)
  have direction (v : E n) (j k : Fin n) :
      D v j k = ∑ s, v s * D (Pi.single s 1) j k := by
    conv_lhs => rw [← B.sum_repr v]
    simp [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have component (i k j : Fin n) :
      T (B i) (B k) j = ∑ s, g x s i * D (Pi.single s 1) j k := by
    change ((D ((g x) *ᵥ B i)) *ᵥ B k) j = _
    simp only [B, Pi.basisFun_apply, mulVec_single_one, col_apply]
    exact direction _ _ _
  constructor
  · intro h
    have hs : T = T.flip := by
      apply B.ext
      intro i
      apply B.ext
      intro k
      funext j
      change T (B i) (B k) j = T (B k) (B i) j
      rw [component, component]
      simpa [Finset.sum_sub_distrib, sub_eq_zero, D] using h i j k
    exact fun a b => LinearMap.congr_fun (LinearMap.congr_fun hs a) b
  · intro h i j k
    have h' : T (B i) (B k) = T (B k) (B i) := h _ _
    have e := congrFun h' j
    rw [component, component] at e
    simpa [Finset.sum_sub_distrib, sub_eq_zero, D] using e
