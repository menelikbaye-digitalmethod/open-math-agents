import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2
import Mathlib

/-! A single absolute convergence input gives decay to all orders at infinity
for the registered weight. The inverse Mellin form of the functional equation
then transports that decay to zero, so no counterterms are needed. -/

-- Credit: @theopavlove
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1

open MeasureTheory Set Filter Asymptotics
open scoped Topology

private lemma g_integrable {p : ℕ} (hp : 0 < p) :
    Integrable (fun u : ℝ ↦ Real.exp u * (Real.exp (-Real.exp u) * Real.exp u ^ (p-1))) := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp
  have hp' : (p : ℝ) - 1 = (↑(p-1) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
  have he : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  have hi : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ (p-1)) (Real.exp '' Set.univ) := by
    rw [he]
    simpa only [hp', Real.rpow_natCast] using Real.GammaIntegral_convergent hr
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun y : ℝ ↦ Real.exp (-y) * y ^ (p-1))).mp hi
  simpa only [integrableOn_univ, abs_of_pos (Real.exp_pos _), smul_eq_mul] using h

private lemma g_gamma {p : ℕ} (hp : 0 < p) :
    (∫ u : ℝ, Real.exp u * (Real.exp (-Real.exp u) * Real.exp u ^ (p-1))) = Real.Gamma p := by
  have hr : (0 : ℝ) < p := by exact_mod_cast hp
  have hp' : (p : ℝ) - 1 = (↑(p-1) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
  have he : Real.exp '' (Set.univ : Set ℝ) = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
  calc
    _ = ∫ y in Real.exp '' (Set.univ : Set ℝ), Real.exp (-y) * y ^ (p-1) := by
      rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
      simp [abs_of_pos (Real.exp_pos _)]
    _ = _ := by rw [he, Real.Gamma_eq_integral hr, hp']; simp only [Real.rpow_natCast]

private lemma kernel_bound {p : ℕ} (hp : 0 < p) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let W := ∫ u : Fin m → ℝ, Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    0 ≤ W ∧ W ≤ ((p.factorial : ℝ) * (Real.Gamma p)^m) / t^p := by
  let g (u : ℝ) : ℝ := Real.exp u * (Real.exp (-Real.exp u) * Real.exp u ^ (p-1))
  let F (u : Fin m → ℝ) : ℝ := Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  change 0 ≤ (∫ u, F u) ∧ (∫ u, F u) ≤ _
  constructor
  · exact integral_nonneg (fun u ↦ (Real.exp_pos _).le)
  · have product_g (u : Fin m → ℝ) :
        ∏ i, g (u i) = Real.exp (-(∑ i, Real.exp (u i))) * (Real.exp (∑ i, u i)) ^ p := by
      have hg (i : Fin m) : g (u i) = Real.exp (-Real.exp (u i)) * (Real.exp (u i)) ^ p := by
        have h : (Real.exp (u i)) ^ p = (Real.exp (u i)) ^ (p - 1) * Real.exp (u i) := by
          conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ]
        dsimp only [g]
        rw [h]
        ring
      simp_rw [hg]
      rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, ← Real.exp_sum,
        Finset.sum_neg_distrib]
    let B (u : Fin m → ℝ) : ℝ := ((p.factorial : ℝ) / t^p) * ∏ i, g (u i)
    have hB : Integrable B := (Integrable.fin_nat_prod (μ := fun _ : Fin m ↦ volume)
      (f := fun _ ↦ g) (fun _ ↦ g_integrable hp)).const_mul _
    have hdom (u : Fin m → ℝ) : ‖F u‖ ≤ B u := by
      let v := t * Real.exp (-(∑ i, u i))
      have hv : 0 < v := by dsimp [v]; positivity
      have he : Real.exp (-v) ≤ (p.factorial : ℝ) / v^p := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hv _), one_mul]
        have hf : (0 : ℝ) < p.factorial := by positivity
        simpa only [mul_comm] using (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp v hv.le p)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_add, Real.exp_add]
      change Real.exp (-v) * _ ≤ _
      calc
        _ ≤ ((p.factorial : ℝ) / v^p) * Real.exp (-(∑ i, Real.exp (u i))) :=
          mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
        _ = B u := by
          dsimp only [B, v]
          rw [product_g, Real.exp_neg, mul_pow, inv_pow]
          field_simp
    have hi : Integrable F := hB.mono'
      ((show Continuous F by dsimp [F]; fun_prop).aestronglyMeasurable) (.of_forall hdom)
    calc
      _ ≤ ∫ u, B u := integral_mono hi hB fun u ↦ (le_abs_self _).trans (hdom u)
      _ = _ := by
        simp only [B, integral_const_mul, integral_fin_nat_prod_volume_eq_prod]
        have hg : ∫ u, g u = Real.Gamma p := g_gamma hp
        simp only [hg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

private lemma theta_rapid (m : ℕ) (W : ℝ → ℝ)
    (hW : ∀ p : ℕ, 0 < p → ∀ t : ℝ, 0 < t →
      0 ≤ W t ∧ W t ≤ ((p.factorial : ℝ) * (Real.Gamma p)^m) / t^p)
    (a : ℕ → ℂ) (ha : a 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^2)) (r : ℝ) :
    (fun t : ℝ ↦ ∑' n : ℕ, a n * (W (n*t) : ℂ)) =O[atTop] (fun t ↦ t^r) := by
  obtain ⟨q, hq⟩ := exists_nat_ge (-r)
  let p := q + 2
  have hp : 0 < p := by dsimp [p]; omega
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  have hpr : -(p : ℝ) ≤ r := by dsimp [p]; push_cast; linarith
  let A := (p.factorial : ℝ) * (Real.Gamma p)^m
  have hA : 0 ≤ A := by
    unfold A
    have he : (0 : ℝ) < p := by exact_mod_cast hp
    positivity [Real.Gamma_pos_of_pos he]
  refine IsBigO.of_bound (A * ∑' n : ℕ, ‖a n‖ / (n : ℝ)^2) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let b (n : ℕ) : ℝ := (A * t^r) * (‖a n‖ / (n : ℝ)^2)
  let z (n : ℕ) : ℂ := a n * (W (n*t) : ℂ)
  have hb : Summable b := hs.mul_left _
  have hz (n : ℕ) : ‖z n‖ ≤ b n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [b, z, ha]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnp : ((n : ℝ)^p)⁻¹ ≤ ((n : ℝ)^2)⁻¹ := by gcongr
    have htp : (t^p)⁻¹ ≤ t^r := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht0.le]
      exact Real.rpow_le_rpow_of_exponent_le ht hpr
    have ht' : 0 < (n : ℝ)*t := mul_pos hn0 ht0
    obtain ⟨hnn, hTop⟩ := hW p hp _ ht'
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      _ ≤ ‖a n‖ * (A / ((n : ℝ)*t)^p) := mul_le_mul_of_nonneg_left hTop (norm_nonneg _)
      _ = (‖a n‖ * A) * (((n : ℝ)^p)⁻¹ * (t^p)⁻¹) := by rw [mul_pow, div_eq_mul_inv, mul_inv]; ring
      _ ≤ (‖a n‖ * A) * (((n : ℝ)^2)⁻¹ * t^r) := by gcongr
      _ = b n := by dsimp [b]; rw [div_eq_mul_inv]; ring
  have hzSum : Summable (fun n ↦ ‖z n‖) := hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hz
  calc
    _ ≤ ∑' n, ‖z n‖ := norm_tsum_le_tsum_norm hzSum
    _ ≤ ∑' n, b n := hzSum.tsum_le_tsum hz hb
    _ = _ := by rw [show (∑' n, b n) = (A * t^r) * _ from tsum_mul_left,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]; ring

-- The rescaling estimate is the checked argument in note 626195.
private lemma rapid_at_zero {θ : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (w : ℂ)
    (hrefl : ∀ x : ℝ, 0 < x → θ (c / x) = w * ((x : ℂ) ^ 2) * θ x)
    (hTop : ∀ r : ℝ, θ =O[atTop] (fun x : ℝ ↦ x ^ r)) (r : ℝ) :
    θ =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ r) := by
  have hT : Tendsto (fun x : ℝ ↦ c / x) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_inv_nhdsGT_zero
  obtain ⟨C, hC⟩ := (hTop (-r - 2)).bound
  refine IsBigO.of_bound (‖w‖ * C * c ^ (-r)) ?_
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioi 0 := self_mem_nhdsWithin
  filter_upwards [hT.eventually hC, hp] with x hx hpos
  change 0 < x at hpos
  change ‖θ (c / x)‖ ≤ C * ‖(c / x) ^ (-r - 2)‖ at hx
  have hcp : 0 < c / x := div_pos hc hpos
  have hcx : c / (c / x) = x := by rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have he := hrefl (c / x) hcp
  rw [hcx] at he
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hcp.le _)] at hx
  have hpow : ‖((↑(c / x) : ℂ) ^ 2)‖ = (c / x) ^ (2 : ℝ) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcp]
    exact (Real.rpow_natCast _ 2).symm
  calc
    ‖θ x‖ = ‖w‖ * (c / x) ^ (2 : ℝ) * ‖θ (c / x)‖ := by rw [he, norm_mul, norm_mul, hpow]
    _ ≤ ‖w‖ * (c / x) ^ (2 : ℝ) * (C * (c / x) ^ (-r - 2)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ‖w‖ * C * ((c / x) ^ (2 : ℝ) * (c / x) ^ (-r - 2)) := by ring
    _ = ‖w‖ * C * c ^ (-r) * ‖x ^ r‖ := by
      rw [← Real.rpow_add hcp, show (2 : ℝ) + (-r - 2) = -r by ring,
        Real.div_rpow hc.le hpos.le, Real.rpow_neg hpos.le, div_inv_eq_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      ring

/-- The coefficient series need only be absolutely summable at one point. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- Weight-two reciprocity for the unscaled kernel. Here c is the square of
its scale in the rescaled theta formulation (hence the factor ε/c). -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ x : ℝ, 0 < x → θ (c/x) = (ε / (c : ℂ)) * (x : ℂ)^2 * θ x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2.H2 := by
  intro hS hF K _ _ _ E _
  let m := Module.finrank ℚ K - 1
  let W (t : ℝ) : ℝ := ∫ u : Fin m → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let a (n : ℕ) : ℂ := E.LFunction n
  let θ (x : ℝ) : ℂ := ∑' n : ℕ, a n * (W (n*x) : ℂ)
  have hs : LSeriesSummable a 2 := hS K E
  rw [LSeriesSummable, ← summable_norm_iff] at hs
  have hsum : Summable (fun n ↦ ‖a n‖ / (n : ℝ)^2) := hs.congr (fun n ↦ by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · simp [hn.ne'])
  have htop : ∀ r : ℝ, θ =O[atTop] (fun x : ℝ ↦ x^r) :=
    theta_rapid m W (fun p hp t ht ↦ kernel_bound hp m ht) a (by simp [a]) hsum
  obtain ⟨c, hc, ε, _, hfe⟩ := hF K E
  have hzero : ∀ r : ℝ, θ =O[𝓝[>] 0] (fun x : ℝ ↦ x^r) :=
    rapid_at_zero hc (ε/(c : ℂ)) hfe htop
  refine ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, fun r ↦ ?_⟩
  simpa [θ, a, W, m] using hzero r

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1
