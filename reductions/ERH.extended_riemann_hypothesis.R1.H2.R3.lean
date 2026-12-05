import OMAReductions.R_ERH_extended_riemann_hypothesis_R1
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A real-axis derivative criterion for the inverse Dedekind zeta germ.

Write Aₘ = 2 + 2ᵐ and W(z) = (z − 1)ζ_K(z). At each precision j, a bound
on all normalized derivatives of 1/W at one Aₘ with m ≥ j suffices. The
radii Aₘ − 1/2 − 1/(j+1) then cover every strict subdisc of the parent
target. Identity on the Euler half-plane and uniqueness of Taylor series
identify the local inverses from different centers.
-/

-- Credit: @csjune
namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3

open Complex Filter Metric NumberField
open scoped Topology NNReal ENNReal

/-- Absolute-convergence input and eventual nonvanishing at the real centers. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let W := fun z : ℂ => (z - 1) * dedekindZeta K z
    AnalyticOnNhd ℂ W {z | 1 < z.re} ∧
      ∀ᶠ m : ℕ in atTop, W ((2 + (2 : ℝ) ^ m : ℝ) : ℂ) ≠ 0

/-- For each precision, the weighted Taylor coefficients at one real
center are bounded uniformly over all derivative orders. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), ∃ m ≥ j, ∃ C : ℝ, ∀ k : ℕ,
    let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
    let F := fun z : ℂ => ((z - 1) * dedekindZeta K z)⁻¹
    ‖iteratedDeriv k F A / k.factorial‖ * ((2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)) ^ k ≤ C

/-- Every sufficiently distant real center captures a fixed closed subdisc around 2 + it. -/
theorem cover_tail (t r : ℝ) (hr : r < 3 / 2) :
    ∃ L : ℕ, ∀ m ≥ L, dist (⟨2, t⟩ : ℂ) ((2 + (2 : ℝ) ^ m : ℝ) : ℂ) + r < (2 : ℝ) ^ m + 3 / 2 := by
  let delta := 3 / 2 - r
  have pos : 0 < delta := sub_pos.mpr hr
  obtain ⟨L, large⟩ := pow_unbounded_of_one_lt (t ^ 2 / delta) (by norm_num : (1 : ℝ) < 2)
  refine ⟨L, fun m hm => ?_⟩
  have large_m := large.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)
  have strip := (div_lt_iff₀ pos).mp large_m
  let X := (2 : ℝ) ^ m
  let z := (⟨2, t⟩ : ℂ) - ((2 + X : ℝ) : ℂ)
  have hsq : ‖z‖ ^ 2 = X ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z]
    ring
  have nonneg : 0 ≤ X := by positivity
  have distance : ‖z‖ < X + delta := by
    have rhs : 0 ≤ X + delta := add_nonneg nonneg pos.le
    have h : ‖z‖ ^ 2 < (X + delta) ^ 2 := by
      rw [hsq]
      change t ^ 2 < X * delta at strip
      nlinarith [mul_nonneg nonneg pos.le, sq_nonneg delta]
    exact lt_of_not_ge fun h' => (not_le_of_gt h) (pow_le_pow_left₀ rhs h' 2)
  rw [dist_eq_norm]
  change ‖z‖ + r < X + 3 / 2
  dsimp [delta] at distance
  linarith

/-- The germ is unique even if a different holomorphic inverse supplies
each closed subdisc. It suffices to approach radius 3 / 2 from below. -/
theorem assemble (W : ℂ → ℂ) (c : ℂ)
    (patch : ∀ r : ℝ≥0, 0 < r → (r : ℝ) < 3 / 2 →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (closedBall c r) ∧
        ∀ᶠ z in 𝓝 c, W z * G z = 1) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, ENNReal.ofReal (3 / 2) ≤ p.radius ∧
      ∀ᶠ z in 𝓝 c, W z * p.sum (z - c) = 1 := by
  obtain ⟨G, dG, invG⟩ := patch 1 (by norm_num) (by norm_num)
  have base := dG.hasFPowerSeriesOnBall (by norm_num : (0 : ℝ≥0) < 1)
  refine ⟨cauchyPowerSeries G c ((1 : ℝ≥0) : ℝ), ?_, ?_⟩
  · apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r pos ltR
    have rsmall : (r : ℝ) < 3 / 2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.2).mp
      ((ENNReal.ofReal_coe_nnreal (p := r)).le.trans_lt ltR)
    obtain ⟨H, dH, invH⟩ := patch r pos rsmall
    have here := dH.hasFPowerSeriesOnBall pos
    have agree : G =ᶠ[𝓝 c] H := by
      filter_upwards [invG, invH] with z g h
      have nz : W z ≠ 0 := by
        intro zero
        simp [zero] at g
      exact mul_left_cancel₀ nz (g.trans h.symm)
    rw [(base.hasFPowerSeriesAt.congr agree).eq_formalMultilinearSeries here.hasFPowerSeriesAt]
    exact here.r_le
  · filter_upwards [base.hasFPowerSeriesAt.eventually_hasSum_sub, invG] with z sum eq
    change W z * (∑' n, _) = 1
    rw [sum.tsum_eq]
    exact eq

/-- At arbitrarily late real dyadic centers the radius need only come within
each fixed positive error of the distance to the critical line. -/
theorem intermittent_real_centers (W : ℂ → ℂ) (euler : AnalyticOnNhd ℂ W {z | 1 < z.re})
    (sparse : ∀ eps : ℝ, 0 < eps → ∀ L : ℕ, ∃ m ≥ L, let A := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
      ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, ENNReal.ofReal ((2 : ℝ) ^ m + 3 / 2 - eps) ≤ p.radius ∧
        ∀ᶠ z in 𝓝 A, W z * p.sum (z - A) = 1) (t : ℝ) :
    let c : ℂ := ⟨2, t⟩
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, ENNReal.ofReal (3 / 2) ≤ p.radius ∧
      ∀ᶠ z in 𝓝 c, W z * p.sum (z - c) = 1 := by
  intro c
  apply assemble W c
  intro r _pos rsmall
  let s := max (r : ℝ) 1
  have near : s < 3 / 2 := max_lt rsmall (by norm_num)
  let eps := (3 / 2 - s) / 2
  have eps_pos : 0 < eps := by dsimp [eps]; linarith
  have one : 1 ≤ s := le_max_right _ _
  have eps_small : eps < 1 / 2 := by dsimp [eps]; linarith
  obtain ⟨L, all_large⟩ := cover_tail t (s + eps) (by dsimp [eps]; linarith)
  obtain ⟨m, late, p, rad, seed⟩ := sparse eps eps_pos L
  have zoom := all_large m late
  let X := (2 : ℝ) ^ m
  let A : ℂ := ((2 + X : ℝ) : ℂ)
  let D := ball A (X + 3 / 2 - eps)
  let E := ball A (X + 1)
  have xpos : 0 < X := by positivity
  change dist c A + (s + eps) < X + 3 / 2 at zoom
  have rle : (r : ℝ) ≤ s := le_max_left _ _
  let G := fun z : ℂ => p.sum (z - A)
  have to_series : D ⊆ eball A p.radius := by
    change ball A (X + 3 / 2 - eps) ⊆ _
    rw [← Metric.eball_ofReal]
    exact eball_subset_eball rad
  have analytic : AnalyticOnNhd ℂ G D :=
    (show AnalyticOnNhd ℂ G (eball A p.radius) by simpa [G] using p.analyticOnNhd.comp_sub A).mono to_series
  have sub : closedBall c (r : ℝ) ⊆ D := by
    intro z hz
    exact (dist_triangle z c A).trans_lt (by linarith [mem_closedBall.mp hz])
  refine ⟨G, (analytic.mono sub).differentiableOn, ?_⟩
  have e_to_d : E ⊆ D := ball_subset_ball (show X + 1 ≤ X + 3 / 2 - eps by linarith)
  have whole : E ⊆ {z : ℂ | 1 < z.re} := by
    intro z hz
    have bound : ‖A - z‖ < X + 1 := by simpa only [← dist_eq_norm, dist_comm] using mem_ball.mp hz
    have real := Complex.re_le_norm (A - z)
    change 1 < z.re
    rw [sub_re] at real
    change (2 + X) - z.re ≤ _ at real
    linarith
  have prod : AnalyticOnNhd ℂ (fun z => W z * G z) E := (euler.mono whole).mul (analytic.mono e_to_d)
  have start : A ∈ E := mem_ball_self (by linarith)
  have agree := prod.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (1 : ℂ))
    analyticOnNhd_const isPreconnected_ball start seed
  have inside : c ∈ E := show dist c A < X + 1 by linarith
  filter_upwards [isOpen_ball.mem_nhds inside] with z hz
  exact agree hz

/-- The open input can use one integer precision index and the ordinary
derivatives of the reciprocal at positive real arguments. The bound is
uniform in the derivative order. -/
theorem diagonal_transfer (W : ℂ → ℂ) (euler : AnalyticOnNhd ℂ W {z | 1 < z.re})
    (nonzero : ∀ᶠ m : ℕ in atTop, W ((2 + (2 : ℝ) ^ m : ℝ) : ℂ) ≠ 0)
    (moments : ∀ j : ℕ, ∃ m ≥ j, ∃ C : ℝ, ∀ k : ℕ,
      let A := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
      ‖iteratedDeriv k (fun z => (W z)⁻¹) A / k.factorial‖ *
        ((2 : ℝ) ^ m + 3 / 2 - 1 / (j + 1 : ℝ)) ^ k ≤ C) (t : ℝ) :
    let c : ℂ := ⟨2, t⟩
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, ENNReal.ofReal (3 / 2) ≤ p.radius ∧
      ∀ᶠ z in 𝓝 c, W z * p.sum (z - c) = 1 := by
  apply intermittent_real_centers W euler _ t
  intro eps pos L
  obtain ⟨cut, hcut⟩ := eventually_atTop.1 nonzero
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / eps)
  let j := max i (max L cut)
  have ij : i ≤ j := le_max_left _ _
  have Lj : L ≤ j := (le_max_left L cut).trans (le_max_right i _)
  have cj : cut ≤ j := (le_max_right L cut).trans (le_max_right i _)
  obtain ⟨m, jm, C, bound⟩ := moments j
  let A : ℂ := ((2 + (2 : ℝ) ^ m : ℝ) : ℂ)
  let coeff (k : ℕ) := iteratedDeriv k (fun z => (W z)⁻¹) A / k.factorial
  let p := FormalMultilinearSeries.ofScalars ℂ coeff
  have xm : 0 < (2 : ℝ) ^ m := by positivity
  refine ⟨m, Lj.trans jm, p, ?_, ?_⟩
  · have jp : (0 : ℝ) < j + 1 := by positivity
    have large : 1 / eps < (j : ℝ) + 1 := lt_of_lt_of_le hi (by exact_mod_cast Nat.le_succ_of_le ij)
    have gap : 1 / ((j : ℝ) + 1) ≤ eps :=
      (div_le_iff₀ jp).mpr (by nlinarith [(div_lt_iff₀ pos).mp large])
    have small : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_iff₀ jp).mpr (by norm_num)
    let R : ℝ≥0 := ⟨(2 : ℝ) ^ m + 3 / 2 - 1 / ((j : ℝ) + 1), by linarith⟩
    have radius : (R : ℝ≥0∞) ≤ p.radius := by
      apply p.le_radius_of_bound C
      intro k
      change ‖(FormalMultilinearSeries.ofScalars ℂ coeff) k‖ * (R : ℝ) ^ k ≤ C
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact bound k
    refine le_trans ?_ radius
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change (2 : ℝ) ^ m + 3 / 2 - eps ≤ (2 : ℝ) ^ m + 3 / 2 - 1 / ((j : ℝ) + 1)
    linarith
  · have eA : A ∈ {z : ℂ | 1 < z.re} := by
      change (1 : ℝ) < 2 + (2 : ℝ) ^ m
      linarith
    have nz : W A ≠ 0 := hcut m (cj.trans jm)
    have analytic := euler A eA
    have germ : HasFPowerSeriesAt (fun z => (W z)⁻¹) p A := (analytic.inv nz).hasFPowerSeriesAt
    filter_upwards [germ.eventually_hasSum_sub, analytic.continuousAt.eventually_ne nz] with z hz hn
    change W z * (∑' n, _) = 1
    rw [hz.tsum_eq, mul_inv_cancel₀ hn]

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1.H2 := by
  intro h₁ h₂ K _ _ t
  obtain ⟨euler, nonzero⟩ := h₁ K
  exact diagonal_transfer _ euler nonzero (h₂ K) t

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R3
