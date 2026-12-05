import OMAStatements.S_mo_212234

/-! The affine moment calculation serves twice: it yields the diagonal lower
bound, and gives the norm of the Hahn–Banach functional in the upper bound.
The change-of-domain witnesses are explicitly the intervals of lengths 1 and 1/2. -/

namespace OMA.R_mo_212234_R1
open OMA.S_mo_212234 MeasureTheory Set

/-- Average absolute value of all normalized centered affine tests. -/
def H1 : Prop := ∀ t ∈ Icc (0 : ℝ) 1, affineMoment t = 1/4 + t^2/12

/-- Test the BV inequality with the diagonal affine function and its gradient. -/
def H2 : Prop := ∀ c ∈ admissible unitSquare, Real.sqrt 2 ≤ c * affineMoment 1

/-- The translational calibration and the curl test control the size of the
rigid field. Here B is the size of its center value, A its angular speed,
T the variation, V the residual, and U the L¹ norm. -/
def H3 : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (1+t^2) ≤ squareConstant * affineMoment t) →
  ∀ (u : Space 2 → ℝ), IntegrableOn u unitSquare →
    BddAbove (testValues unitSquare u 0) →
    ∀ w : Space 2 → Space 2, rigid w →
    let T := sSup (testValues unitSquare u 0)
    let V := sSup (testValues unitSquare u w)
    let U := ∫ x in unitSquare, |u x|
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ 0 ≤ V ∧ 0 ≤ U ∧
      B ≤ 3*V + squareConstant*U ∧ A ≤ 3*V ∧ T ≤ V + Real.sqrt (B^2 + A^2/6)

/-- The exact one-dimensional constants for these two smooth intervals are 4 and 8. -/
def H4 : Prop :=
  let I := Metric.ball (0 : Space 1) (1/2)
  let J := Metric.ball (0 : Space 1) (1/4)
  smoothDomain I ∧ smoothDomain J ∧ IsLeast (admissible I) 4 ∧ IsLeast (admissible J) 8

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_212234.main := by
  intro moment_eq diagonal calibration intervals
  have Kpos : 0 < squareConstant := by unfold squareConstant; positivity
  have sqK : squareConstant^2 = 18 := by
    unfold squareConstant
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hK : 17/4 ≥ squareConstant := by
    nlinarith [Kpos, sqK]
  have hgap : (21/2 : ℝ) ≤ (squareConstant-1)^2 := by nlinarith [sqK, hK]
  have Klo : 4 ≤ squareConstant := by nlinarith [Kpos, sqK]
  obtain ⟨ds, dt, I, J⟩ := intervals
  refine ⟨⟨1, _, _, 4, 8, by norm_num, ds, dt, I, J, by norm_num⟩, ?_, ?_⟩
  · refine ⟨Kpos.le, ?_⟩
    intro u hu hbv w hw
    have slope (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Real.sqrt (1+t^2) ≤ squareConstant * affineMoment t := by
      rw [moment_eq t ht]
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity), mul_pow, sqK]
      nlinarith [sq_nonneg (t^2-1)]
    obtain ⟨B,A,hB,hA,hV,hU,boundB,boundA,boundT⟩ := calibration slope u hu hbv w hw
    let V := sSup (testValues unitSquare u w)
    let U := ∫ x in unitSquare, |u x|
    change B ≤ 3*V+squareConstant*U at boundB
    change A ≤ 3*V at boundA
    change 0 ≤ U at hU
    change 0 ≤ V at hV
    change _ ≤ V + Real.sqrt (B^2+A^2/6) at boundT
    have sqB := pow_le_pow_left₀ hB boundB 2
    have sqA := pow_le_pow_left₀ hA boundA 2
    have boundR : Real.sqrt (B^2+A^2/6) ≤ (squareConstant-1)*V + squareConstant*U := by
      apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (by linarith) hV) (mul_nonneg Kpos.le hU))
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (sq_nonneg V),
        mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr Klo) Kpos.le) hV) hU]
    change _ ≤ squareConstant*(V+U)
    linarith
  · intro c hc
    have h := diagonal c hc
    rw [moment_eq 1 (by constructor <;> norm_num)] at h
    unfold squareConstant
    linarith

end OMA.R_mo_212234_R1
