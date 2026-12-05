import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1

/-! A second split of the Mellin step, correcting the decay clause of `.R1`.

In `.R1` the kernel hypothesis asked for `|W_d t| ≤ C t^(-R)` for every `R ≥ 0` and every `t > 0`. At
`R = 0` this says that `W_d` is bounded, which fails for `d ≥ 2`: `W_2 t = 2 K_0 (2 √t)` grows like
`-log t` as `t → 0⁺` (on `[log t, 0]` the integrand is at least `e^{-2}`). So `.R1.H1` is false and
`.R1` cannot be completed. The glue only ever uses the decay with `R ≥ 2`, so here the decay is asked
for `R > 0` only, which is true (near `0`, `W_d` is of size `log (1/t) ^ (d-1)`). The kernel lemma is
also split into its three parts.

* `H1`: the kernel `W_d(t) = ∫_{ℝ^{d-1}} exp(-(t e^{-Σuᵢ} + Σ e^{uᵢ})) du` is continuous on `(0, ∞)`.
* `H2`: for every `R > 0`, `|W_d t| ≤ C t^(-R)` on `t > 0`.
* `H3`: the Mellin transform of `W_d` is `Γ(s)^d` on `Re s > 0` (substitute `vᵢ = e^{uᵢ}`: it is the
  `d`-fold multiplicative convolution of `e^{-t}`).
* `H4`: the Dirichlet series of `E.LFunction` converges absolutely on `Re s > 3/2` (Hasse's bound
  `|a_𝔭| ≤ 2 √N𝔭` plus convergence of `ζ_K(s - 1/2)²`); this is `.R1.H2` unchanged.

The glue (Weierstrass M-test for continuity, the power decay of the smoothed series, and the termwise
Mellin transform via `integral_tsum` and `mellin_comp_mul_left`) is the proof of `.R1` by @jwiedeman,
with only the decay hypothesis weakened to `R > 0`. -/

-- Credit: @lettucrisp (glue from .R1 by @jwiedeman)
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology

private lemma summable_norm_rpow (a : ℕ → ℂ)
    (ha : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) (R : ℝ) (hR : 2 ≤ R) :
    Summable (fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-R)) := by
  have h := ha (R : ℂ) (by simp; linarith)
  rw [LSeriesSummable, ← summable_norm_iff] at h
  refine h.congr (fun n ↦ ?_)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn
    simp [Real.zero_rpow (show -R ≠ 0 by linarith)]
  · simp only [ofReal_re]
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

private lemma term_bound (W : ℝ → ℝ) (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c) (ha0 : a 0 = 0)
    (R : ℝ) (C : ℝ) (hC : ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R)) (x : ℝ) (hx : 0 < x)
    (n : ℕ) :
    ‖a n * (W (c * n * x) : ℂ)‖ ≤ (C * (c * x) ^ (-R)) * (‖a n‖ * (n : ℝ) ^ (-R)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha0]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : 0 < c * n * x := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hC _ ht
    have h2 : (c * n * x) ^ (-R) = (c * x) ^ (-R) * (n : ℝ) ^ (-R) := by
      rw [show c * n * x = (c * x) * n by ring, Real.mul_rpow (by positivity) hn'.le]
    rw [h2] at h1
    calc ‖a n‖ * |W (c * n * x)| ≤ ‖a n‖ * (C * ((c * x) ^ (-R) * (n : ℝ) ^ (-R))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := by ring

private lemma abs_bound (W : ℝ → ℝ)
    (hWd : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R)) (R : ℝ)
    (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R) := by
  obtain ⟨C, hC⟩ := hWd R hR
  refine ⟨|C|, abs_nonneg _, fun t ht ↦ (hC t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ht.le _)

private lemma contOn_Ioi (W : ℝ → ℝ) (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (hWc : ContinuousOn W (Ioi 0))
    (hWd : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R))
    (ha0 : a 0 = 0)
    (ha : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) (δ : ℝ) (hδ : 0 < δ) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (W (c * n * x) : ℂ)) (Ioi δ) := by
  obtain ⟨C, hC0, hC⟩ := abs_bound W hWd 2 (by norm_num)
  have hS := summable_norm_rpow a ha 2 le_rfl
  refine continuousOn_tsum (u := fun n ↦ (C * (c * δ) ^ (-(2:ℝ))) * (‖a n‖ * (n : ℝ) ^ (-(2:ℝ))))
    (fun n ↦ ?_) (hS.mul_left _) (fun n x hx ↦ ?_)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ha0, zero_mul]
      exact continuousOn_const
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine continuousOn_const.mul (continuous_ofReal.comp_continuousOn ?_)
      refine hWc.comp (by fun_prop) (fun x hx ↦ ?_)
      have : δ < x := hx
      show 0 < c * n * x
      have : 0 < x := by linarith
      positivity
  · have hx' : δ < x := hx
    have hx0 : 0 < x := by linarith
    refine (term_bound W a c hc ha0 2 C hC x hx0 n).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hC0
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_left hx'.le hc.le) (by norm_num)

private theorem G1_continuousOn (W : ℝ → ℝ) (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (hWc : ContinuousOn W (Ioi 0))
    (hWd : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R))
    (ha0 : a 0 = 0)
    (ha : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (W (c * n * x) : ℂ)) (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  have hlt : x / 2 < x := by linarith
  have h := (contOn_Ioi W a c hc hWc hWd ha0 ha (x / 2) (by linarith)).continuousAt
    (Ioi_mem_nhds hlt)
  exact h.continuousWithinAt

private theorem G2_decay (W : ℝ → ℝ) (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (hWd : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R))
    (ha0 : a 0 = 0)
    (ha : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable a s) (r : ℝ) :
    (fun x : ℝ ↦ ∑' n : ℕ, a n * (W (c * n * x) : ℂ)) =O[atTop] (fun x : ℝ ↦ x ^ r) := by
  set R : ℝ := max 2 (-r) with hRdef
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRr : -r ≤ R := le_max_right _ _
  obtain ⟨C, hC0, hC⟩ := abs_bound W hWd R (by linarith)
  have hS := summable_norm_rpow a ha R hR2
  set S := ∑' n : ℕ, ‖a n‖ * (n : ℝ) ^ (-R) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg (fun n ↦ by positivity)
  refine IsBigO.of_bound (C * c ^ (-R) * S) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hb := term_bound W a c hc ha0 R C hC x hx0
  have hsn : Summable (fun n : ℕ ↦ ‖a n * (W (c * n * x) : ℂ)‖) :=
    (hS.mul_left (C * (c * x) ^ (-R))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖∑' n : ℕ, a n * (W (c * n * x) : ℂ)‖
      ≤ ∑' n : ℕ, ‖a n * (W (c * n * x) : ℂ)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (C * (c * x) ^ (-R)) * (‖a n‖ * (n : ℝ) ^ (-R)) :=
        hsn.tsum_le_tsum hb (hS.mul_left _)
    _ = C * c ^ (-R) * S * x ^ (-R) := by
        rw [tsum_mul_left, Real.mul_rpow hc.le hx0.le]; ring
    _ ≤ C * c ^ (-R) * S * x ^ r := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = C * c ^ (-R) * S * ‖x ^ r‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]

private lemma integrable_tsum_of_summable_integral_norm' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℂ}
    (hF : ∀ i, Integrable (F i) μ) (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hfin : ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    have (i : ℕ) : ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
    rw [funext this, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i => integral_nonneg (fun a => norm_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  have hmeas : ∀ i, AEMeasurable (fun a => ‖F i a‖ₑ) μ := fun i => (hF i).1.enorm
  have hl : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ := lintegral_tsum hmeas
  have hae : ∀ᵐ a ∂μ, ∑' i, ‖F i a‖ₑ < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hmeas) (hl ▸ hfin)
  have hsum : ∀ᵐ a ∂μ, Summable (fun i => F i a) := by
    filter_upwards [hae] with a ha
    exact Summable.of_norm (tsum_enorm_ne_top_iff_summable_norm.1 ha.ne)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a => ∑ i ∈ Finset.range n, F i a) (fun n => ?_) ?_, ?_⟩
  · exact (integrable_finsetSum _ (fun i _ => hF i)).1
  · filter_upwards [hsum] with a ha
    exact ha.hasSum.tendsto_sum_nat
  · rw [hasFiniteIntegral_iff_enorm]
    calc _ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ := lintegral_mono fun a => enorm_tsum_le_tsum_enorm
      _ < ⊤ := by rw [hl]; exact lt_top_iff_ne_top.2 hfin

private theorem G3_mellin (W : ℝ → ℝ) (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c) (s : ℂ) (M : ℂ)
    (hWm : HasMellin (fun t : ℝ ↦ (W t : ℂ)) s M)
    (ha0 : a 0 = 0)
    (ha : LSeriesSummable a s) :
    HasMellin (fun x : ℝ ↦ ∑' n : ℕ, a n * (W (c * n * x) : ℂ)) s
      ((c : ℂ) ^ (-s) * M * LSeries a s) := by
  let G : ℝ → ℝ := fun u => ‖(u : ℂ) ^ (s - 1) • (W u : ℂ)‖
  let I : ℝ := ∫ u in Ioi 0, G u
  let F : ℕ → ℝ → ℂ := fun n t => (t : ℂ) ^ (s - 1) • (a n * (W (c * n * t) : ℂ))
  have key : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) ∧
      ∫ t in Ioi 0, ‖F n t‖ = ‖LSeries.term a s n‖ * c ^ (-s.re) * I ∧
      ∫ t in Ioi 0, F n t = (c : ℂ) ^ (-s) * M * LSeries.term a s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = 0 := by funext t; simp [F, ha0]
      simp [this, LSeries.term_zero]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hb : 0 < c * n := mul_pos hc hn'
    have h1 : MellinConvergent (fun t : ℝ => (W (c * n * t) : ℂ)) s :=
      (MellinConvergent.comp_mul_left (f := fun t : ℝ => (W t : ℂ)) hb).2 hWm.1
    have hFeq : F n = fun t : ℝ => a n * ((t : ℂ) ^ (s - 1) • (W (c * n * t) : ℂ)) := by
      funext t; simp only [F, smul_eq_mul]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hFeq]; exact h1.const_mul (a n)
    · have hpt : ∀ t ∈ Ioi (0 : ℝ),
          ‖F n t‖ = ‖a n‖ * ((c * n) ^ (1 - s.re) * G (c * n * t)) := by
        intro t ht
        have ht : 0 < t := ht
        show ‖(t : ℂ) ^ (s - 1) • (a n * (W (c * n * t) : ℂ))‖ =
          ‖a n‖ * ((c * n) ^ (1 - s.re) *
            ‖((c * n * t : ℝ) : ℂ) ^ (s - 1) • (W (c * n * t) : ℂ)‖)
        rw [norm_smul, norm_mul, norm_smul, norm_cpow_eq_rpow_re_of_pos ht,
          norm_cpow_eq_rpow_re_of_pos (mul_pos hb ht), Real.mul_rpow hb.le ht.le]
        have hX : (c * n) ^ (1 - s.re) * (c * n) ^ (s - 1).re = 1 := by
          rw [← Real.rpow_add hb]; simp
        linear_combination (-(t ^ (s - 1).re * ‖a n‖ * ‖(W (c * n * t) : ℂ)‖)) * hX
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, integral_const_mul,
        integral_comp_mul_left_Ioi G 0 hb, mul_zero, smul_eq_mul,
        LSeries.norm_term_eq, if_neg hn]
      have e1 : (c * n) ^ (-s.re) = (c * n) ^ (1 - s.re) * (c * n)⁻¹ := by
        rw [show -s.re = (1 - s.re) - 1 by ring, Real.rpow_sub_one hb.ne', div_eq_mul_inv]
      have e2 : (c * n) ^ (-s.re) = c ^ (-s.re) * ((n : ℝ) ^ s.re)⁻¹ := by
        rw [Real.mul_rpow hc.le hn'.le, Real.rpow_neg hn'.le]
      calc ‖a n‖ * ((c * n) ^ (1 - s.re) * ((c * n)⁻¹ * I))
          = ‖a n‖ * (((c * n) ^ (1 - s.re) * (c * n)⁻¹) * I) := by ring
        _ = _ := by rw [← e1, e2]; ring
    · have hm : mellin (fun t : ℝ => (W (c * n * t) : ℂ)) s = ((c * n : ℝ) : ℂ) ^ (-s) • M := by
        rw [mellin_comp_mul_left (fun t : ℝ => (W t : ℂ)) s hb, hWm.2]
      rw [hFeq, integral_const_mul]
      change a n * mellin (fun t : ℝ => (W (c * n * t) : ℂ)) s = _
      rw [hm, LSeries.term_of_ne_zero hn, smul_eq_mul, ofReal_mul,
        mul_cpow_ofReal_nonneg hc.le hn'.le, ofReal_natCast, cpow_neg (n : ℂ) s]
      ring
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (key n).1
  have hsum : Summable fun n => ∫ t in Ioi 0, ‖F n t‖ := by
    have : (fun n => ∫ t in Ioi 0, ‖F n t‖) =
        fun n => ‖LSeries.term a s n‖ * c ^ (-s.re) * I := funext fun n => (key n).2.1
    rw [this]
    exact (ha.norm.mul_right _).mul_right _
  have hfun : (fun t : ℝ => (t : ℂ) ^ (s - 1) • ∑' n, a n * (W (c * n * t) : ℂ)) =
      fun t => ∑' n, F n t := by
    funext t; simp only [F, smul_eq_mul]; exact tsum_mul_left.symm
  refine ⟨?_, ?_⟩
  · show Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • ∑' n, a n * (W (c * n * t) : ℂ))
      (volume.restrict (Ioi 0))
    rw [hfun]; exact integrable_tsum_of_summable_integral_norm' hint hsum
  · show ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • ∑' n, a n * (W (c * n * t) : ℂ) = _
    rw [hfun, ← integral_tsum_of_summable_integral_norm hint hsum]
    have : (fun n => ∫ t in Ioi 0, F n t) =
        fun n => (c : ℂ) ^ (-s) * M * LSeries.term a s n := funext fun n => (key n).2.2
    rw [this, tsum_mul_left]
    rfl

/-- The kernel `W_d` is continuous on `(0, ∞)`. -/
def H1 : Prop := ∀ d : ℕ, 1 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ContinuousOn W (Ioi 0)

/-- The kernel `W_d` is `O(t^(-R))` on `(0, ∞)` for every `R > 0`. -/
def H2 : Prop := ∀ d : ℕ, 1 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R)

/-- The Mellin transform of the kernel `W_d` is `Γ(s)^d` on the right half-plane. -/
def H3 : Prop := ∀ d : ℕ, 1 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ∀ s : ℂ, 0 < s.re → HasMellin (fun t : ℝ ↦ (W t : ℂ)) s (Gamma s ^ d)

/-- The L-series of an elliptic curve over a number field converges absolutely on `Re s > 3/2`. -/
def H4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K)
    [E.IsElliptic], ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s

/-- Hypotheses shared by all glue lemmas. -/
-- W : ℝ → ℝ a kernel, a : ℕ → ℂ Dirichlet coefficients, d : ℕ, c > 0.
-- θ x := ∑' n : ℕ, a n * (W (c * n * x) : ℂ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1.H1 := by
  intro hA hD hM hB K _ _ _ E _
  intro d W θ c hc
  have hd : 1 ≤ d := Module.finrank_pos
  have hWc := hA d hd
  have hWd := hD d hd
  have hWm := hM d hd
  have ha := hB K E
  have ha0 : ((E.LFunction 0 : ℤ) : ℂ) = 0 := by simp
  refine ⟨(G1_continuousOn W _ c hc hWc hWd ha0 ha).locallyIntegrableOn measurableSet_Ioi,
    fun r ↦ G2_decay W _ c hc hWd ha0 ha r, fun s hs ↦ ?_⟩
  exact G3_mellin W _ c hc s _ (hWm s (by linarith)) ha0 (ha s hs)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2
