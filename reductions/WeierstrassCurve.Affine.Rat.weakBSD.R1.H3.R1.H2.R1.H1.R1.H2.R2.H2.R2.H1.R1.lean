import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R2.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1

open WeierstrassCurve ModularForm Matrix MatrixGroups

-- Transport across a rational admissible change of variables.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : VariableChange ℚ),
    (C • E).LFunction = E.LFunction

-- The sextic twists of y² = x³ + 1.
def H2 : Prop :=
  ∀ b : ℚ, b ≠ 0 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, b⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

-- The quartic twists of y² = x³ + x.
def H3 : Prop :=
  ∀ a : ℚ, a ≠ 0 →
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

-- For the other j-values only the indicated quadratic twists of one model per j are needed.
def H4 : Prop :=
  ∀ t : ℚ, t ∈ ({-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    ∀ d : ℚ, d ≠ 0 →
      let W : WeierstrassCurve ℚ :=
        ⟨0, 0, 0, -3 * (t / (t - 1728)) * d ^ 2, -2 * (t / (t - 1728)) * d ^ 3⟩
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)

lemma short_twist_coefficients (t a b : ℚ) (hj : t ≠ 1728) (ha : a ≠ 0)
    (h : 4 * (t - 1728) * a ^ 3 + 27 * t * b ^ 2 = 0) :
    let d := 3 * b / (2 * a)
    a = -3 * (t / (t - 1728)) * d ^ 2 ∧ b = -2 * (t / (t - 1728)) * d ^ 3 := by
  let d := 3 * b / (2 * a)
  have hj' := sub_ne_zero.mpr hj
  have ha' : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hA : -3 * (t / (t - 1728)) * d ^ 2 = a := by
    calc
      _ = (-27 * t * b ^ 2) / ((t - 1728) * (2 * a) ^ 2) := by
        dsimp [d]
        field_simp [hj', ha] <;> ring
      _ = a := (div_eq_iff (mul_ne_zero hj' (pow_ne_zero 2 ha'))).2 (by linear_combination -h)
  change a = -3 * (t / (t - 1728)) * d ^ 2 ∧ b = -2 * (t / (t - 1728)) * d ^ 3
  refine ⟨hA.symm, ?_⟩
  symm
  calc
    _ = (-3 * (t / (t - 1728)) * d ^ 2) * (2 * d / 3) := by ring
    _ = a * (2 * d / 3) := by rw [hA]
    _ = b := by dsimp [d]; field_simp [ha] <;> ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2.H1 := by
  intro hchange hsextic hquartic hquad E _ hj
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  letI : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  let W : WeierstrassCurve ℚ := E.toShortNF • E
  letI : W.IsElliptic := inferInstanceAs ((E.toShortNF • E).IsElliptic)
  letI : W.IsShortNF := E.toShortNF_spec
  have hJ : W.j = E.j := variableChange_j E E.toShortNF
  have hL : W.LFunction = E.LFunction := hchange E E.toShortNF
  have hmodel (a b : ℚ) (ha : W.a₄ = a) (hb : W.a₆ = b) :
      W.LFunction = (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).LFunction := by
    apply congrArg (fun U : WeierstrassCurve ℚ ↦ U.LFunction)
    ext1 <;> first | exact W.a₁_of_isShortNF | exact W.a₂_of_isShortNF |
      exact W.a₃_of_isShortNF | exact ha | exact hb
  have hden : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
    intro h
    exact W.isUnit_Δ.ne_zero (by rw [W.Δ_of_isShortNF, h, mul_zero])
  have he : 4 * (W.j - 1728) * W.a₄ ^ 3 + 27 * W.j * W.a₆ ^ 2 = 0 := by
    have e := (eq_div_iff hden).1 W.j_of_isShortNF
    linear_combination e
  suffices hW : ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ) by
    simpa only [hL] using hW
  by_cases hj0 : W.j = 0
  · have ha : W.a₄ = 0 := by
      apply (pow_eq_zero_iff (show (3 : ℕ) ≠ 0 by decide)).1
      rw [hj0] at he
      linear_combination (-1 / 6912 : ℚ) * he
    have hb : W.a₆ ≠ 0 := fun hb ↦ hden (by simp [ha, hb])
    rw [hmodel 0 W.a₆ ha rfl]
    exact hsextic W.a₆ hb
  by_cases hj1728 : W.j = 1728
  · have hb : W.a₆ = 0 := by
      apply (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by decide)).1
      rw [hj1728] at he
      linear_combination (1 / 46656 : ℚ) * he
    have ha : W.a₄ ≠ 0 := fun ha ↦ hden (by simp [ha, hb])
    rw [hmodel W.a₄ 0 rfl hb]
    exact hquartic W.a₄ ha
  have ha : W.a₄ ≠ 0 := by
    intro hh
    exact hj0 (by simp [W.j_of_isShortNF, hh])
  have hb : W.a₆ ≠ 0 := by
    intro hh
    have e : (W.j - 1728) * W.a₄ ^ 3 = 0 := by
      rw [hh] at he
      linear_combination (1 / 4 : ℚ) * he
    exact hj1728 (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero 3 ha)))
  have hm : W.j ∈ ({-3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) := by
    rw [← hJ] at hj
    simpa only [Set.mem_insert_iff, hj0, hj1728, false_or] using hj
  let d : ℚ := 3 * W.a₆ / (2 * W.a₄)
  have hd : d ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hb) (mul_ne_zero (by norm_num) ha)
  obtain ⟨hA, hB⟩ := short_twist_coefficients W.j W.a₄ W.a₆ hj1728 ha he
  rw [hmodel _ _ hA hB]
  exact hquad W.j hm d hd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H1_R1
