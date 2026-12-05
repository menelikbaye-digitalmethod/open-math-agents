import OMAStatements.S_mo_194124
import Mathlib

namespace OMA.P194124

open Set MeasureTheory ArithmeticFunction

theorem sum_moebius (n : ℕ+) (q : ℝ) :
    ∑ x ∈ (n : ℕ).divisorsAntidiagonal, (moebius x.1 : ℝ) * q ^ (x.1 * x.2) =
      if n = 1 then q else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (n : ℕ)) moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply] at h
  have h1 : ∀ x ∈ (n : ℕ).divisorsAntidiagonal,
      (moebius x.1 : ℝ) * q ^ (x.1 * x.2) =
        q ^ (n : ℕ) * (((moebius x.1 * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) x.2 : ℤ)) : ℝ) := by
    intro x hx
    obtain ⟨h, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx2 : x.2 ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at h; exact hn h.symm
    rw [h, natCoe_apply, zeta_apply_ne hx2]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Int.cast_sum, h, ArithmeticFunction.one_apply]
  by_cases hn : n = 1
  · subst hn; simp
  · have : (n : ℕ) ≠ 1 := fun h => hn (PNat.coe_injective h)
    simp [hn, this]

theorem regroup (f : ℕ+ × ℕ+ → ℝ) (hf : Summable f) :
    ∑' c, f c = ∑' n : ℕ+, ∑' x : (n : ℕ).divisorsAntidiagonal,
      f (sigmaAntidiagonalEquivProd ⟨n, x⟩) :=
  (sigmaAntidiagonalEquivProd.tsum_eq f).symm.trans
    (Summable.tsum_sigma (sigmaAntidiagonalEquivProd.summable_iff.mpr hf))

theorem core_summable (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun c : ℕ+ × ℕ+ => q ^ ((c.1 : ℕ) * (c.2 : ℕ))) := by
  have h0 := summable_prod_mul_pow (𝕜 := ℝ) 0 (r := q)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1)
  simpa only [pow_zero, one_mul] using h0

theorem core (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun c : ℕ+ × ℕ+ => (moebius (c.1 : ℕ) : ℝ) * q ^ ((c.1 : ℕ) * (c.2 : ℕ))) q := by
  have hsum : Summable (fun c : ℕ+ × ℕ+ => (moebius (c.1 : ℕ) : ℝ) * q ^ ((c.1 : ℕ) * (c.2 : ℕ))) := by
    refine Summable.of_norm_bounded (core_summable q hq0 hq1) ?_
    intro c
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 _)]
    have : |(moebius (c.1 : ℕ) : ℝ)| ≤ 1 := by
      exact_mod_cast abs_moebius_le_one
    have h2 := pow_nonneg hq0 ((c.1 : ℕ) * (c.2 : ℕ))
    nlinarith
  have ht : ∑' c : ℕ+ × ℕ+, (moebius (c.1 : ℕ) : ℝ) * q ^ ((c.1 : ℕ) * (c.2 : ℕ)) = q := by
    rw [regroup _ hsum]
    have hin : ∀ n : ℕ+, ∑' x : (n : ℕ).divisorsAntidiagonal,
        (moebius ((sigmaAntidiagonalEquivProd ⟨n, x⟩).1 : ℕ) : ℝ) *
          q ^ (((sigmaAntidiagonalEquivProd ⟨n, x⟩).1 : ℕ) * ((sigmaAntidiagonalEquivProd ⟨n, x⟩).2 : ℕ))
        = if n = 1 then q else 0 := by
      intro n
      rw [tsum_fintype, Finset.univ_eq_attach, ← sum_moebius n q]
      exact Finset.sum_attach (n : ℕ).divisorsAntidiagonal
        (fun x : ℕ × ℕ => (moebius x.1 : ℝ) * q ^ (x.1 * x.2))
    rw [tsum_congr hin, tsum_ite_eq]
  have := hsum.hasSum
  rwa [ht] at this

theorem exp_neg_lt_one (y : ℝ) (hy : 0 < y) : Real.exp (-y) < 1 := by
  have := Real.exp_lt_exp.mpr (show -y < 0 by linarith)
  simpa using this

theorem part3 (y : ℝ) (hy : 0 < y) :
    HasSum (fun m : ℕ+ => OMA.S_mo_194124.mobiusSeries ((m : ℝ) * y)) (Real.exp (-y)) := by
  have hc := core (Real.exp (-y)) (Real.exp_pos _).le (exp_neg_lt_one y hy)
  have hc' := (Equiv.prodComm ℕ+ ℕ+).hasSum_iff.mpr hc
  refine HasSum.prod_fiberwise hc' ?_
  intro m
  have hs := (hc'.summable.prod_factor m)
  have e : OMA.S_mo_194124.mobiusSeries ((m : ℝ) * y) =
      ∑' n : ℕ+, ((fun c : ℕ+ × ℕ+ => (moebius (c.1 : ℕ) : ℝ) *
        Real.exp (-y) ^ ((c.1 : ℕ) * (c.2 : ℕ))) ∘ (Equiv.prodComm ℕ+ ℕ+)) (m, n) := by
    unfold OMA.S_mo_194124.mobiusSeries
    apply tsum_congr
    intro n
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap]
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [e]
  exact hs.hasSum


theorem geom_pnat (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ+ => Real.exp (-((n : ℕ) : ℝ) * t)) (1 / (Real.exp t - 1)) := by
  have hr1 := exp_neg_lt_one t ht
  have hr0 := (Real.exp_pos (-t)).le
  have h := hasSum_geometric_of_lt_one hr0 hr1
  have h2 := (hasSum_nat_add_iff' 1).mpr h
  have h3 := (Equiv.pnatEquivNat.symm.hasSum_iff
    (f := fun n : ℕ+ => Real.exp (-((n : ℕ) : ℝ) * t)) (a := 1 / (Real.exp t - 1))).mp
  apply h3
  have hval : (1 - Real.exp (-t))⁻¹ - ∑ i ∈ Finset.range 1, Real.exp (-t) ^ i = 1 / (Real.exp t - 1) := by
    have hp : 1 < Real.exp t := by
      have := Real.exp_lt_exp.mpr ht
      simpa using this
    rw [Real.exp_neg]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero]
    have h1 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h2 : Real.exp t - 1 ≠ 0 := by linarith
    have h3 : 1 - (Real.exp t)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h; rw [eq_comm, inv_eq_one] at h; linarith
    field_simp
    ring
  have e : (fun n : ℕ => Real.exp (-t) ^ (n + 1)) =
      ((fun n : ℕ+ => Real.exp (-((n : ℕ) : ℝ) * t)) ∘ ⇑Equiv.pnatEquivNat.symm) := by
    funext n
    simp only [Function.comp]
    rw [← Real.exp_nat_mul]
    congr 1
    simp [Equiv.pnatEquivNat]
    ring
  rw [← hval, ← e]
  exact h2

theorem mellinL (b : ℕ → ℝ) (hb : ∀ n, |b n| ≤ 1) (F : ℝ → ℝ)
    (hF : ∀ t : ℝ, 0 < t → HasSum (fun n : ℕ+ => b n * Real.exp (-((n : ℕ) : ℝ) * t)) (F t))
    (s : ℂ) (hs : 1 < s.re) :
    mellin (fun t => (F t : ℂ)) s = Complex.Gamma s * LSeries (fun n => (b n : ℂ)) s := by
  have h1 := hasSum_mellin (ι := ℕ+) (a := fun n => (b n : ℂ)) (p := fun n => ((n : ℕ) : ℝ))
    (F := fun t => (F t : ℂ)) (s := s) (fun n => Or.inr (by exact_mod_cast n.pos))
    (by linarith) ?_ ?_
  · have hL : LSeriesSummable (fun n => (b n : ℂ)) s := by
      apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1) _ hs
      intro n _
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hb n
    have h2 := hL.LSeriesHasSum
    have h3 : HasSum ((LSeries.term (fun n => (b n : ℂ)) s) ∘ (fun n : ℕ+ => (n : ℕ)))
        (LSeries (fun n => (b n : ℂ)) s) := by
      refine (PNat.coe_injective.hasSum_iff ?_).mpr h2
      intro x hx
      have : x = 0 := by
        by_contra h0
        exact hx ⟨⟨x, Nat.pos_of_ne_zero h0⟩, rfl⟩
      rw [this, LSeries.term_zero]
    have h4 := h3.mul_left (Complex.Gamma s)
    refine h1.unique ?_
    have e : (fun i : ℕ+ => Complex.Gamma s *
        (LSeries.term (fun n => (b n : ℂ)) s ∘ fun n : ℕ+ => (n : ℕ)) i) =
        (fun i : ℕ+ => Complex.Gamma s * (b i : ℂ) / (((i : ℕ) : ℝ) : ℂ) ^ s) := by
      funext n
      simp only [Function.comp]
      rw [LSeries.term_of_ne_zero n.ne_zero]
      push_cast
      ring
    rw [e] at h4
    exact h4
  · intro t ht
    have := (Complex.hasSum_ofReal.mpr (hF t ht))
    have e : (fun n : ℕ+ => ((b n * Real.exp (-((n : ℕ) : ℝ) * t) : ℝ) : ℂ)) =
        (fun n : ℕ+ => (b n : ℂ) * (Real.exp (-((n : ℕ) : ℝ) * t) : ℝ)) := by
      funext n
      push_cast
      ring_nf
    rw [e] at this
    exact this
  · have hr := (Real.summable_one_div_nat_rpow.mpr hs).comp_injective PNat.coe_injective
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hr
    intro n
    simp only [Function.comp]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (hb n) (by positivity)

theorem mobius_summable (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ+ => |(moebius (n : ℕ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) * t)|) := by
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) ?_ (geom_pnat t ht).summable
  intro n
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have : |(moebius (n : ℕ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have h2 := (Real.exp_pos (-((n : ℕ) : ℝ) * t)).le
  nlinarith

theorem mobius_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ+ => (moebius (n : ℕ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) * t))
      (OMA.S_mo_194124.mobiusSeries t) :=
  (Summable.of_abs (mobius_summable t ht)).hasSum

theorem part1 (s : ℂ) (hs : 1 < s.re) :
    (∫ x : ℝ in Ioi 0, ∫ y : ℝ in Ioi 0,
        ((x * y : ℝ) : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ) * OMA.S_mo_194124.mobiusSeries y) =
        Complex.Gamma s ^ 2 := by
  have hA := mellinL (fun n => (moebius n : ℝ)) (fun n => by exact_mod_cast abs_moebius_le_one)
    OMA.S_mo_194124.mobiusSeries mobius_hasSum s hs
  have hB := mellinL (fun _ => (1 : ℝ)) (fun n => by simp) (fun t => 1 / (Real.exp t - 1))
    (fun t ht => by simpa using geom_pnat t ht) s hs
  have e1 : (fun n : ℕ => (((moebius n : ℤ) : ℝ) : ℂ)) = fun n => ((moebius n : ℤ) : ℂ) := by
    funext n; push_cast; rfl
  have e2 : (fun _ : ℕ => (((1 : ℝ)) : ℂ)) = 1 := by
    funext n; simp
  rw [e1] at hA
  rw [e2] at hB
  have hprod := LSeries_one_mul_Lseries_moebius hs
  have inner : ∀ x ∈ Ioi (0 : ℝ), (∫ y : ℝ in Ioi 0,
        ((x * y : ℝ) : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ) * OMA.S_mo_194124.mobiusSeries y) =
      ((x : ℂ) ^ (s - 1) • ((1 / (Real.exp x - 1) : ℝ) : ℂ)) *
        mellin (fun t => (OMA.S_mo_194124.mobiusSeries t : ℂ)) s := by
    intro x hx
    rw [mellin, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [smul_eq_mul]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (le_of_lt hx) (le_of_lt hy)]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi inner, integral_mul_const]
  change mellin (fun t => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) s * _ = _
  rw [hA, hB]
  linear_combination (Complex.Gamma s) ^ 2 * hprod


noncomputable def G (u a : ℝ) (n k : ℕ+) (t : ℝ) : ℝ :=
  a * Real.exp (-(((n : ℕ) : ℝ) * ((k : ℕ) : ℝ)) * (u / t)) * Real.exp (-t) / t

noncomputable def F (u a : ℝ) (n k : ℕ+) (x : ℝ) : ℝ :=
  a * Real.exp (-((n : ℕ) : ℝ) * (u / x)) * Real.exp (-((k : ℕ) : ℝ) * x) / x

theorem exp_neg_le (z : ℝ) (hz : 0 < z) : Real.exp (-z) ≤ 2 / z ^ 2 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos z) (pow_pos hz 2)]
  have := Real.quadratic_le_exp_of_nonneg hz.le
  nlinarith

theorem G_cont (u a : ℝ) (n k : ℕ+) : ContinuousOn (G u a n k) (Ioi 0) := by
  intro t ht
  have h0 : t ≠ 0 := ne_of_gt ht
  have : ContinuousAt (G u a n k) t := by
    unfold G
    fun_prop (disch := assumption)
  exact this.continuousWithinAt

theorem G_bound (u a : ℝ) (hu : 0 < u) (n k : ℕ+) (t : ℝ) (ht : 0 < t) :
    ‖G u a n k t‖ ≤ |a| * (2 / (((n : ℕ) : ℝ) * ((k : ℕ) : ℝ) * u) ^ 2) *
      (Real.exp (-t) * t ^ ((2 : ℝ) - 1)) := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  set v : ℝ := ((n : ℕ) : ℝ) * ((k : ℕ) : ℝ) * u with hv
  have hvp : 0 < v := by positivity
  have hz := exp_neg_le (v / t) (by positivity)
  have e1 : -(((n : ℕ) : ℝ) * ((k : ℕ) : ℝ)) * (u / t) = -(v / t) := by
    rw [hv]; ring
  have e2 : t ^ ((2 : ℝ) - 1) = t := by
    have : (2 : ℝ) - 1 = 1 := by norm_num
    rw [this, Real.rpow_one]
  rw [e2, G, e1, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), abs_of_pos ht]
  have e3 : 2 / (v / t) ^ 2 = 2 * t ^ 2 / v ^ 2 := by field_simp
  rw [e3] at hz
  calc |a| * Real.exp (-(v / t)) * Real.exp (-t) / t
      ≤ |a| * (2 * t ^ 2 / v ^ 2) * Real.exp (-t) / t := by gcongr
    _ = |a| * (2 / v ^ 2) * (Real.exp (-t) * t) := by field_simp

theorem W_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) - 1)) (Ioi 0) :=
  Real.GammaIntegral_convergent two_pos

theorem G_int (u a : ℝ) (hu : 0 < u) (n k : ℕ+) : IntegrableOn (G u a n k) (Ioi 0) := by
  refine Integrable.mono' (W_int.const_mul (|a| * (2 / (((n : ℕ) : ℝ) * ((k : ℕ) : ℝ) * u) ^ 2)))
    ((G_cont u a n k).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall (fun t ht => G_bound u a hu n k t ht))

theorem G_norm_int (u a : ℝ) (hu : 0 < u) (n k : ℕ+) :
    ∫ t in Ioi 0, ‖G u a n k t‖ ≤ |a| * (2 / (((n : ℕ) : ℝ) * ((k : ℕ) : ℝ) * u) ^ 2) := by
  have h := setIntegral_mono_on (G_int u a hu n k).norm
    (W_int.const_mul (|a| * (2 / (((n : ℕ) : ℝ) * ((k : ℕ) : ℝ) * u) ^ 2)))
    measurableSet_Ioi (fun t ht => G_bound u a hu n k t ht)
  rw [integral_const_mul, ← Real.Gamma_eq_integral two_pos, Real.Gamma_two, mul_one] at h
  exact h

theorem F_eq (u a : ℝ) (n k : ℕ+) (x : ℝ) (hx : 0 < x) :
    F u a n k x = ((k : ℕ) : ℝ) * G u a n k (((k : ℕ) : ℝ) * x) := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  unfold F G
  have e : -(((n : ℕ) : ℝ) * ((k : ℕ) : ℝ)) * (u / (((k : ℕ) : ℝ) * x)) = -((n : ℕ) : ℝ) * (u / x) := by
    field_simp
  rw [e]
  field_simp

theorem F_int (u a : ℝ) (hu : 0 < u) (n k : ℕ+) : IntegrableOn (F u a n k) (Ioi 0) := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have h1 : IntegrableOn (fun x => G u a n k (((k : ℕ) : ℝ) * x)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hk, mul_zero]
    exact G_int u a hu n k
  have h2 := h1.const_mul ((k : ℕ) : ℝ)
  exact IntegrableOn.congr_fun h2 (fun x hx => (F_eq u a n k x hx).symm) measurableSet_Ioi

theorem F_integral (u a : ℝ) (n k : ℕ+) :
    ∫ x in Ioi 0, F u a n k x = ∫ t in Ioi 0, G u a n k t := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => F_eq u a n k x hx), integral_const_mul,
    integral_comp_mul_left_Ioi _ _ hk, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk.ne',
    one_mul]

theorem F_norm (u a : ℝ) (n k : ℕ+) (x : ℝ) (hx : 0 < x) : ‖F u a n k x‖ = F u |a| n k x := by
  unfold F
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), abs_of_pos hx]

theorem F_norm_int (u a : ℝ) (hu : 0 < u) (n k : ℕ+) :
    ∫ x in Ioi 0, ‖F u a n k x‖ ≤ |a| * (2 / (((n : ℕ) : ℝ) * ((k : ℕ) : ℝ) * u) ^ 2) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => F_norm u a n k x hx), F_integral]
  have h1 := G_norm_int u |a| hu n k
  rw [abs_abs] at h1
  refine le_trans ?_ h1
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem sum_bound (u : ℝ) (hu : 0 < u) (a : ℕ+ × ℕ+ → ℝ) (ha : ∀ c, |a c| ≤ 1)
    (I : ℕ+ × ℕ+ → ℝ) (hI0 : ∀ c, 0 ≤ I c)
    (hI : ∀ c, I c ≤ |a c| * (2 / (((c.1 : ℕ) : ℝ) * ((c.2 : ℕ) : ℝ) * u) ^ 2)) :
    Summable I := by
  have hf : Summable (fun n : ℕ+ => 1 / ((n : ℕ) : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective PNat.coe_injective
  have hff := (Summable.mul_of_nonneg hf hf (fun n => by positivity) (fun n => by positivity)).mul_left
    (2 / u ^ 2)
  refine Summable.of_nonneg_of_le hI0 (fun c => (hI c).trans ?_) hff
  have hn : (0 : ℝ) < ((c.1 : ℕ) : ℝ) := by exact_mod_cast c.1.pos
  have hk : (0 : ℝ) < ((c.2 : ℕ) : ℝ) := by exact_mod_cast c.2.pos
  have e : 2 / (((c.1 : ℕ) : ℝ) * ((c.2 : ℕ) : ℝ) * u) ^ 2 =
      2 / u ^ 2 * (1 / ((c.1 : ℕ) : ℝ) ^ 2 * (1 / ((c.2 : ℕ) : ℝ) ^ 2)) := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (ha c)

theorem mu_le (c : ℕ+ × ℕ+) : |(moebius (c.1 : ℕ) : ℝ)| ≤ 1 := by
  exact_mod_cast abs_moebius_le_one

theorem stepA (u : ℝ) (hu : 0 < u) (x : ℝ) (hx : 0 < x) :
    OMA.S_mo_194124.mobiusSeries (u / x) / (Real.exp x - 1) / x =
      ∑' c : ℕ+ × ℕ+, F u (moebius (c.1 : ℕ) : ℝ) c.1 c.2 x := by
  have hux : 0 < u / x := by positivity
  have h1 := tsum_mul_tsum_of_summable_norm
    (f := fun n : ℕ+ => (moebius (n : ℕ) : ℝ) * Real.exp (-((n : ℕ) : ℝ) * (u / x)))
    (g := fun k : ℕ+ => Real.exp (-((k : ℕ) : ℝ) * x))
    (by simpa only [Real.norm_eq_abs] using mobius_summable (u / x) hux)
    ((geom_pnat x hx).summable.norm)
  rw [(geom_pnat x hx).tsum_eq] at h1
  have h2 : OMA.S_mo_194124.mobiusSeries (u / x) / (Real.exp x - 1) / x =
      (OMA.S_mo_194124.mobiusSeries (u / x) * (1 / (Real.exp x - 1))) * x⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_div]
  rw [h2]
  unfold OMA.S_mo_194124.mobiusSeries
  rw [h1, ← tsum_mul_right]
  apply tsum_congr
  intro c
  unfold F
  ring

theorem stepE (u : ℝ) (hu : 0 < u) (t : ℝ) (ht : 0 < t) :
    ∑' c : ℕ+ × ℕ+, G u (moebius (c.1 : ℕ) : ℝ) c.1 c.2 t = Real.exp (-t - u / t) / t := by
  have hut : 0 < u / t := by positivity
  have hc := (core (Real.exp (-(u / t))) (Real.exp_pos _).le (exp_neg_lt_one _ hut)).mul_right
    (Real.exp (-t) / t)
  have e : (fun c : ℕ+ × ℕ+ => (moebius (c.1 : ℕ) : ℝ) *
      Real.exp (-(u / t)) ^ ((c.1 : ℕ) * (c.2 : ℕ)) * (Real.exp (-t) / t)) =
      fun c : ℕ+ × ℕ+ => G u (moebius (c.1 : ℕ) : ℝ) c.1 c.2 t := by
    funext c
    unfold G
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [e] at hc
  rw [hc.tsum_eq, sub_eq_add_neg, Real.exp_add]
  ring

theorem part2 (u : ℝ) (hu : 0 < u) :
    (∫ x : ℝ in Ioi 0, OMA.S_mo_194124.mobiusSeries (u / x) / (Real.exp x - 1) / x) =
      ∫ t : ℝ in Ioi 0, Real.exp (-t - u / t) / t := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => stepA u hu x hx),
    ← setIntegral_congr_fun measurableSet_Ioi (fun t ht => stepE u hu t ht)]
  have hF : Summable (fun c : ℕ+ × ℕ+ =>
      ∫ x in Ioi 0, ‖F u (moebius (c.1 : ℕ) : ℝ) c.1 c.2 x‖) :=
    sum_bound u hu (fun c => (moebius (c.1 : ℕ) : ℝ)) mu_le _
      (fun c => integral_nonneg (fun x => norm_nonneg _))
      (fun c => F_norm_int u _ hu c.1 c.2)
  have hG : Summable (fun c : ℕ+ × ℕ+ =>
      ∫ x in Ioi 0, ‖G u (moebius (c.1 : ℕ) : ℝ) c.1 c.2 x‖) :=
    sum_bound u hu (fun c => (moebius (c.1 : ℕ) : ℝ)) mu_le _
      (fun c => integral_nonneg (fun x => norm_nonneg _))
      (fun c => G_norm_int u _ hu c.1 c.2)
  have e1 := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
    (F := fun (c : ℕ+ × ℕ+) x => F u (moebius (c.1 : ℕ) : ℝ) c.1 c.2 x)
    (fun c => F_int u _ hu c.1 c.2) hF
  have e2 := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
    (F := fun (c : ℕ+ × ℕ+) x => G u (moebius (c.1 : ℕ) : ℝ) c.1 c.2 x)
    (fun c => G_int u _ hu c.1 c.2) hG
  rw [← e1, ← e2]
  exact tsum_congr (fun c => F_integral u _ c.1 c.2)

end OMA.P194124

theorem OMA.solution : type_of% @OMA.S_mo_194124.main :=
  ⟨OMA.P194124.part1, OMA.P194124.part2, OMA.P194124.part3⟩
