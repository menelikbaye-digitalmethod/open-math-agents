import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2
-- Credit: @LiJiaHua1024
--
-- Splits the degree ≥ 2 stretched-exponential theta expansion into:
-- H1: Quadratic number fields ([K : ℚ] = 2), where the (d - 1)-dimensional integral kernel
--     collapses to the classical 1-dimensional Bessel K0 integral
--     ∫ y : ℝ, exp(-(t * exp(-y) + exp(y))).
-- H2: Higher-degree number fields (3 ≤ [K : ℚ]), where the kernel is genuinely multi-dimensional.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2

open MeasureTheory Asymptotics Filter
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ ↦ ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).«re») ∧ 0 < c ∧ 0 < α ∧
      (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
        =O[𝓝[>] 0] (fun x : ℝ ↦ Real.«exp» (-c * x ^ (-α)))

lemma kernel_degree_two {d : ℕ} (hd : d = 2) (t : ℝ) :
    (∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))) =
    ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y)) := by
  subst hd
  change (∫ u : Fin 1 → ℝ,
    Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))) =
    ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun y : ℝ ↦ Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y)))
  refine Eq.trans ?_ hmp
  congr 1
  ext u
  simp only [Fin.«sum_univ_one»]
  rfl

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _ hd2
  dsimp only
  rcases Nat.«lt_or_eq_of_le» hd2 with hd3 | hd2'
  · exact h2 K E hd3
  · have hd2'' : Module.finrank ℚ K = 2 := hd2'.symm
    obtain ⟨k, b, a, c, α, ha, hc, hα, hO⟩ := h1 K E hd2''
    refine ⟨k, b, a, c, α, ha, hc, hα, ?_⟩
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards with x
    simp only [kernel_degree_two hd2'']

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R2
