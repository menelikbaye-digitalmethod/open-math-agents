import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
Between close endpoints on the critical line (`0 ≤ l < r ≤ 8192`, `r - l ≤ 1 / 16`),
a negative real part of `P(1/2 + i l) * conj(P(1/2 + i r))` implies a zero of
`P(s) = ζ(s) * L(s, χ₄)` on `(l, r)`.

We form the completed product `F(t) = Λ(1/2 + i t) * 4^(i t / 2) * Λ(1/2 + i t, χ₄)`,
which is continuous and real-valued on `ℝ` by the functional equations and Schwarz reflection.
Legendre's duplication formula collapses the Gamma factor to a positive real scalar times
`π^(-i t) * Γ(1/2 + i t)`, whose phase shift over `[l, r]` lies strictly inside `(-π/2, π/2)`
by shifting `Γ` up by `N = 10^13` via `Gamma_add_one` and bounding the integral remainder.
Thus `F(l)` and `F(r)` have opposite signs, giving a zero in `(l, r)` by IVT.
-/

namespace OMA.A263979Phase

open Complex Real Finset MeasureTheory Filter Topology

noncomputable abbrev chi : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi_apply_eq (x : ZMod 4) : chi x = ((ZMod.χ₄ x : ℤ) : ℂ) := rfl

private lemma chi_odd : chi.Odd := by
  change chi (-1 : ZMod 4) = -1
  have h : (-1 : ZMod 4) = (3 : ZMod 4) := by decide
  rw [h, chi_apply_eq]
  norm_num [ZMod.χ₄]

private lemma chi_inv : chi⁻¹ = chi := by
  symm
  refine eq_inv_of_mul_eq_one_left ?_
  ext x
  rw [MulChar.mul_apply, MulChar.one_apply x.isUnit]
  fin_cases x
  · change chi (1 : ZMod 4) * chi (1 : ZMod 4) = 1
    rw [chi_apply_eq]; norm_num [ZMod.χ₄]
  · change chi (3 : ZMod 4) * chi (3 : ZMod 4) = 1
    rw [chi_apply_eq]; norm_num [ZMod.χ₄]

private lemma chi_conj (x : ZMod 4) : starRingEnd ℂ (chi x) = chi x := by
  rw [chi_apply_eq, map_intCast]

private lemma chi_isPrimitive : chi.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chi.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level chi
  have hne0 : chi.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero chi
  have hle : chi.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : chi.conductor ≠ 1 := by
    intro h1
    have htriv : chi = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    have hval : chi (-1 : ZMod 4) = 1 := by
      rw [htriv]
      exact MulChar.one_apply (isUnit_one.neg)
    have hodd : chi (-1 : ZMod 4) = -1 := chi_odd
    rw [hval] at hodd
    norm_num at hodd
  have hne2 : chi.conductor ≠ 2 := by
    intro h2
    have hft : chi.FactorsThrough 2 := h2 ▸ DirichletCharacter.factorsThrough_conductor chi
    obtain ⟨hd2, ψ, hψ⟩ := hft
    have hψ1 : ψ = 1 := by
      ext x
      have hx : x = 1 := Subsingleton.elim x 1
      subst hx
      simp
    rw [hψ1, map_one] at hψ
    have hval : chi (-1 : ZMod 4) = 1 := by
      rw [hψ]
      exact MulChar.one_apply isUnit_one.neg
    have hodd : chi (-1 : ZMod 4) = -1 := chi_odd
    rw [hval] at hodd
    norm_num at hodd
  interval_cases h : chi.conductor <;> simp_all

private lemma rootNumber_chi : DirichletCharacter.rootNumber chi = 1 := by
  rw [DirichletCharacter.rootNumber, if_neg chi_odd.not_even, pow_one]
  have hgauss : gaussSum chi ZMod.stdAddChar = 2 * I := by
    rw [gaussSum, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    have h0 : chi (0 : ZMod 4) = 0 := by simp [chi_apply_eq, ZMod.χ₄]
    have h1 : chi (1 : ZMod 4) = 1 := by simp [chi_apply_eq, ZMod.χ₄]
    have h2 : chi (2 : ZMod 4) = 0 := by simp [chi_apply_eq, ZMod.χ₄]
    have h3 : chi (3 : ZMod 4) = -1 := by simp [chi_apply_eq, ZMod.χ₄]
    have hs1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
      have := ZMod.stdAddChar_coe (N := 4) 1
      simpa [show (1 : ℤ) = 1 from rfl] using
        this.trans (by
          rw [show (2 : ℂ) * π * I * (1 : ℤ) / (4 : ℕ) = (π / 2 : ℂ) * I by push_cast; ring]
          exact Complex.exp_pi_div_two_mul_I)
    have hs3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
      have := ZMod.stdAddChar_coe (N := 4) 3
      simpa [show ((3 : ℤ) : ZMod 4) = (3 : ZMod 4) by decide] using
        this.trans (by
          rw [show (2 : ℂ) * π * I * (3 : ℤ) / (4 : ℕ) = (π : ℂ) * I + (π / 2 : ℂ) * I by
            push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
          ring)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [h0, h1, h2, h3, hs1, hs3]
    ring
  have h4 : ((4 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [show ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.sqrt_eq_rpow]
    norm_num
  rw [hgauss, h4]
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]

private lemma differentiableAt_conj_comp {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ s)) :
    DifferentiableAt ℂ (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) s := by
  have hc := hf.hasDerivAt
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ s))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero] at hc ⊢
  have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have hmap : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (hcont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
      simp [Set.mem_compl_singleton_iff, hne]
  have hcomp := (hcont.continuousAt.tendsto.comp (hc.comp hmap))
  refine hcomp.congr (fun t => ?_)
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  have h2c : starRingEnd ℂ (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · have hpi : (π : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_pos.ne
    have hcp := Complex.cpow_conj (π : ℂ) (-s / 2) hpi
    rw [Complex.conj_ofReal] at hcp
    simpa [map_div₀, map_neg, h2c] using hcp
  · rw [show (starRingEnd ℂ s) / 2 = starRingEnd ℂ (s / 2) by simp [map_div₀, h2c],
      Complex.Gamma_conj]

private lemma riemannZeta_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hs' : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs', zeta_eq_tsum_one_div_nat_cpow hs]
  change (∑' n : ℕ, 1 / (n : ℂ) ^ (starRingEnd ℂ s)) = Complex.conjCLE (∑' n : ℕ, 1 / (n : ℂ) ^ s)
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr (fun n => ?_)
  change 1 / (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ (1 / (n : ℂ) ^ s)
  rw [map_div₀, map_one]
  congr 1
  by_cases hn : n = 0
  · subst hn
    have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
    have hs0' : starRingEnd ℂ s ≠ 0 := by intro h0; apply hs0; exact (map_eq_zero _).mp h0
    simp [Complex.zero_cpow hs0, Complex.zero_cpow hs0']
  · have harg : ((n : ℂ)).arg ≠ π := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    simpa [map_natCast] using Complex.cpow_conj (n : ℂ) s harg

private lemma LFunction_chi_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction chi (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction chi s) := by
  have hs' : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [DirichletCharacter.LFunction_eq_LSeries chi hs', DirichletCharacter.LFunction_eq_LSeries chi hs,
    LSeries, LSeries]
  change (∑' n : ℕ, LSeries.term (fun k => chi k) (starRingEnd ℂ s) n) =
    Complex.conjCLE (∑' n : ℕ, LSeries.term (fun k => chi k) s n)
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr (fun n => ?_)
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, ↓reduceIte]
    change chi n / (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ (chi n / (n : ℂ) ^ s)
    rw [map_div₀, chi_conj]
    congr 1
    have harg : ((n : ℂ)).arg ≠ π := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_pos.ne
    simpa [map_natCast] using Complex.cpow_conj (n : ℂ) s harg

private lemma isPreconnected_rightHalf_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have hbase : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hpc : IsPathConnected U := ⟨(2 : ℂ), hbase, fun x hx => by
    suffices JoinedIn U x 2 from this.symm
    have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
        JoinedIn U a b := by
      intro a b hab
      refine ⟨⟨⟨fun t => (1 - (t : ℝ) : ℂ) * a + ((t : ℝ) : ℂ) * b, by fun_prop⟩,
        by simp, by simp⟩, fun t => hab t.1 t.2⟩
    by_cases him : x.im = 0
    · let y : ℂ := x + I
      have hxy : JoinedIn U x y := hseg x y (fun t ht => by
        refine ⟨?_, ?_⟩
        · show 0 < ((1 - (t : ℂ)) * x + (t : ℂ) * y).re
          have : ((1 - (t : ℂ)) * x + (t : ℂ) * y).re = x.re := by simp [y]; ring
          rw [this]; exact hx.1
        · intro h1
          have hre : ((1 - (t : ℂ)) * x + (t : ℂ) * y).re = 1 := by rw [h1]; simp
          have him' : ((1 - (t : ℂ)) * x + (t : ℂ) * y).im = 0 := by rw [h1]; simp
          have hxre : x.re = 1 := by
            have : ((1 - (t : ℂ)) * x + (t : ℂ) * y).re = x.re := by simp [y]; ring
            linarith
          exact hx.2 (Complex.ext hxre him))
      have hy2 : JoinedIn U y 2 := hseg y 2 (fun t ht => by
        refine ⟨?_, ?_⟩
        · show 0 < ((1 - (t : ℂ)) * y + (t : ℂ) * 2).re
          have hre : ((1 - (t : ℂ)) * y + (t : ℂ) * 2).re = (1 - t) * x.re + 2 * t := by
            simp [y]; ring
          rw [hre]
          have hxpos : 0 < x.re := hx.1
          have h1 : 0 ≤ (1 - t) * x.re := mul_nonneg (by linarith [ht.2]) hxpos.le
          by_cases ht0 : t = 0
          · subst ht0; linarith
          · have : 0 < 2 * t := by
              have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              linarith
            linarith
        · intro h1
          have him' : ((1 - (t : ℂ)) * y + (t : ℂ) * 2).im = 0 := by rw [h1]; simp
          have ht1 : t = 1 := by
            have : ((1 - (t : ℂ)) * y + (t : ℂ) * 2).im = 1 - t := by simp [y, him]
            linarith
          subst ht1
          simp at h1)
      exact hxy.trans hy2
    · exact hseg x 2 (fun t ht => by
        refine ⟨?_, ?_⟩
        · show 0 < ((1 - (t : ℂ)) * x + (t : ℂ) * 2).re
          have hre : ((1 - (t : ℂ)) * x + (t : ℂ) * 2).re = (1 - t) * x.re + 2 * t := by
            simp; ring
          rw [hre]
          have hxpos : 0 < x.re := hx.1
          have h1 : 0 ≤ (1 - t) * x.re := mul_nonneg (by linarith [ht.2]) hxpos.le
          by_cases ht0 : t = 0
          · subst ht0; linarith
          · have : 0 < 2 * t := by
              have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              linarith
            linarith
        · intro h1
          have him' : ((1 - (t : ℂ)) * x + (t : ℂ) * 2).im = 0 := by rw [h1]; simp
          have hprod : (1 - t) * x.im = 0 := by
            have : ((1 - (t : ℂ)) * x + (t : ℂ) * 2).im = (1 - t) * x.im := by simp
            linarith
          rcases mul_eq_zero.mp hprod with ht1 | hxim
          · have : t = 1 := by linarith
            subst this
            simp at h1
          · exact him hxim)⟩
  exact hpc.isConnected.isPreconnected

private lemma completedRiemannZeta_conj {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf : AnalyticOnNhd ℂ completedRiemannZeta U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
    have hzre : 0 < z.re := hz.1
    have hz0 : z ≠ 0 := by intro h0; rw [h0] at hzre; norm_num at hzre
    exact (differentiableAt_completedZeta hz0 hz.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (completedRiemannZeta (starRingEnd ℂ z))) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUopen
    have hzre : 0 < z.re := hz.1
    have hz0 : starRingEnd ℂ z ≠ 0 := by
      intro h0
      have : z.re = 0 := by simpa using congrArg Complex.re h0
      linarith
    have hz1 : starRingEnd ℂ z ≠ 1 := by
      intro h1
      apply hz.2
      have := congrArg (starRingEnd ℂ) h1
      simpa using this
    exact (differentiableAt_conj_comp (differentiableAt_completedZeta hz0 hz1)).differentiableWithinAt
  have hev : (fun z => starRingEnd ℂ (completedRiemannZeta (starRingEnd ℂ z))) =ᶠ[𝓝 (2 : ℂ)]
      completedRiemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; norm_num at hz
    have hzc0 : starRingEnd ℂ z ≠ 0 := by
      intro h0
      have : z.re = 0 := by simpa using congrArg Complex.re h0
      linarith
    have hgr : Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hgrc : Gammaℝ (starRingEnd ℂ z) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using (by linarith : (0 : ℝ) < z.re))
    have h1 := riemannZeta_def_of_ne_zero hz0
    have h2 := riemannZeta_def_of_ne_zero hzc0
    have h3 := riemannZeta_conj_of_one_lt_re hz
    have hc1 : completedRiemannZeta z = riemannZeta z * Gammaℝ z := by
      rw [h1, div_mul_cancel₀ _ hgr]
    have hc2 : completedRiemannZeta (starRingEnd ℂ z) =
        riemannZeta (starRingEnd ℂ z) * Gammaℝ (starRingEnd ℂ z) := by
      rw [h2, div_mul_cancel₀ _ hgrc]
    rw [hc2, h3, Gammaℝ_conj, ← map_mul, ← hc1, Complex.conj_conj]
  have heq := hg.eqOn_of_preconnected_of_eventuallyEq hf isPreconnected_rightHalf_diff_one
    ⟨by norm_num, by norm_num⟩ hev
  have hmem : s ∈ U := ⟨hs, hs1⟩
  have hres := congrArg (starRingEnd ℂ) (heq hmem)
  simpa using hres

private lemma completedLFunction_chi_conj (s : ℂ) :
    DirichletCharacter.completedLFunction chi (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.completedLFunction chi s) := by
  have hchi_ne1 : chi ≠ 1 := by
    intro h1
    have hval : chi (-1 : ZMod 4) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
    have hodd : chi (-1 : ZMod 4) = -1 := chi_odd
    rw [hval] at hodd
    norm_num at hodd
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction chi) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (DirichletCharacter.differentiableAt_completedLFunction chi z
        (Or.inr (by decide)) (Or.inr hchi_ne1)).differentiableWithinAt) isOpen_univ
  have hg : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction chi (starRingEnd ℂ z)))
      Set.univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ => (differentiableAt_conj_comp
        (DirichletCharacter.differentiableAt_completedLFunction chi (starRingEnd ℂ z)
          (Or.inr (by decide)) (Or.inr hchi_ne1))).differentiableWithinAt) isOpen_univ
  have hev : (fun z => starRingEnd ℂ (DirichletCharacter.completedLFunction chi (starRingEnd ℂ z))) =ᶠ[𝓝 (2 : ℂ)]
      DirichletCharacter.completedLFunction chi := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hgf : DirichletCharacter.gammaFactor chi z = Gammaℝ (z + 1) := chi_odd.gammaFactor_def z
    have hgfc : DirichletCharacter.gammaFactor chi (starRingEnd ℂ z) =
        Gammaℝ (starRingEnd ℂ z + 1) := chi_odd.gammaFactor_def (starRingEnd ℂ z)
    have hgr : Gammaℝ (z + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hgrc : Gammaℝ (starRingEnd ℂ z + 1) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi z (Or.inr (by decide))
    have h2 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi (starRingEnd ℂ z)
      (Or.inr (by decide))
    rw [hgf] at h1
    rw [hgfc] at h2
    have hc1 : DirichletCharacter.completedLFunction chi z =
        DirichletCharacter.LFunction chi z * Gammaℝ (z + 1) := by
      rw [h1, div_mul_cancel₀ _ hgr]
    have hc2 : DirichletCharacter.completedLFunction chi (starRingEnd ℂ z) =
        DirichletCharacter.LFunction chi (starRingEnd ℂ z) * Gammaℝ (starRingEnd ℂ z + 1) := by
      rw [h2, div_mul_cancel₀ _ hgrc]
    have hgr_eq : Gammaℝ (starRingEnd ℂ z + 1) = starRingEnd ℂ (Gammaℝ (z + 1)) := by
      have : starRingEnd ℂ z + 1 = starRingEnd ℂ (z + 1) := by simp
      rw [this, Gammaℝ_conj]
    rw [hc2, LFunction_chi_conj_of_one_lt_re hz, hgr_eq, ← map_mul, ← hc1, Complex.conj_conj]
  have heq := hg.eqOn_of_preconnected_of_eventuallyEq hf isPreconnected_univ (Set.mem_univ 2) hev
  have hres := congrArg (starRingEnd ℂ) (heq (Set.mem_univ s))
  simpa using hres

private noncomputable def F (t : ℝ) : ℂ :=
  completedRiemannZeta ⟨1 / 2, t⟩ *
    ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction chi ⟨1 / 2, t⟩)

private lemma F_im_eq_zero (t : ℝ) : (F t).im = 0 := by
  let s : ℂ := ⟨1 / 2, t⟩
  have h1s : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext <;> simp [s]; norm_num
  have hsre : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [s] at this
  have hzeta_conj : starRingEnd ℂ (completedRiemannZeta s) = completedRiemannZeta s := by
    rw [← completedRiemannZeta_conj hsre hs1, ← h1s, completedRiemannZeta_one_sub]
  have h4arg : (4 : ℂ).arg ≠ π := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.pi_pos.ne
  have h4conj : starRingEnd ℂ ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2)) =
      (4 : ℂ) ^ (-(⟨0, t⟩ : ℂ) / 2) := by
    have hc := Complex.cpow_conj (4 : ℂ) ((⟨0, t⟩ : ℂ) / 2) h4arg
    have h4c : starRingEnd ℂ (4 : ℂ) = (4 : ℂ) := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have h2c : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [h4c] at hc
    rw [← hc]
    congr 1
    rw [map_div₀, h2c]
    congr 1
    apply Complex.ext <;> simp
  have hs_sub : s - 1 / 2 = (⟨0, t⟩ : ℂ) := by
    apply Complex.ext <;> simp [s]
  have hL_conj :
      starRingEnd ℂ ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction chi s) =
        (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction chi s := by
    rw [map_mul, h4conj, ← completedLFunction_chi_conj s, ← h1s,
      chi_isPrimitive.completedLFunction_one_sub s, rootNumber_chi, chi_inv, mul_one, hs_sub,
      show ((4 : ℕ) : ℂ) = (4 : ℂ) by norm_num, ← mul_assoc,
      ← Complex.cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0)]
    congr 2
    ring
  have hF_conj : starRingEnd ℂ (F t) = F t := by
    unfold F
    change starRingEnd ℂ (completedRiemannZeta s *
      ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction chi s)) = _
    rw [map_mul, hzeta_conj, hL_conj]
  exact Complex.conj_eq_iff_im.mp hF_conj

private lemma continuous_F : Continuous F := by
  have hchi_ne1 : chi ≠ 1 := by
    intro h1
    have hval : chi (-1 : ZMod 4) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
    have hodd : chi (-1 : ZMod 4) = -1 := chi_odd
    rw [hval] at hodd
    norm_num at hodd
  have hline : Continuous (fun t : ℝ => (⟨1 / 2, t⟩ : ℂ)) := by
    have heq : (fun t : ℝ => (⟨1 / 2, t⟩ : ℂ)) = fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I := by
      ext t; apply Complex.ext <;> simp
    rw [heq]; fun_prop
  have hline0 : Continuous (fun t : ℝ => (⟨0, t⟩ : ℂ)) := by
    have heq : (fun t : ℝ => (⟨0, t⟩ : ℂ)) = fun t : ℝ => (t : ℂ) * I := by
      ext t; apply Complex.ext <;> simp
    rw [heq]; fun_prop
  have h1 : Continuous (fun t : ℝ => completedRiemannZeta ⟨1 / 2, t⟩) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hs0 : (⟨1 / 2, t⟩ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hs1 : (⟨1 / 2, t⟩ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    exact (differentiableAt_completedZeta hs0 hs1).continuousAt.comp hline.continuousAt
  have h2 : Continuous (fun t : ℝ => (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2)) :=
    Continuous.cpow continuous_const (hline0.div_const 2) (fun _ => Or.inl (by norm_num))
  have h3 : Continuous (fun t : ℝ => DirichletCharacter.completedLFunction chi ⟨1 / 2, t⟩) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (DirichletCharacter.differentiableAt_completedLFunction chi ⟨1 / 2, t⟩
      (Or.inr (by decide)) (Or.inr hchi_ne1)).continuousAt.comp hline.continuousAt
  exact h1.mul (h2.mul h3)

private noncomputable def G (t : ℝ) : ℂ :=
  (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨1 / 2, t⟩

private lemma P_eq_F_div_G (t : ℝ) :
    riemannZeta ⟨1 / 2, t⟩ * DirichletCharacter.LFunction chi ⟨1 / 2, t⟩ =
      F t / (((Real.sqrt 2 / Real.sqrt π : ℝ) : ℂ) * G t) := by
  let s : ℂ := ⟨1 / 2, t⟩
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [s] at this
  rw [riemannZeta_def_of_ne_zero hs0,
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi s (Or.inr (by decide)),
    chi_odd.gammaFactor_def s]
  have h4pow : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) = (2 : ℂ) ^ (⟨0, t⟩ : ℂ) := by
    rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) ^ (2 : ℕ) by norm_num,
      Complex.cpow_def_of_ne_zero (by norm_num : ((2 : ℝ) : ℂ) ^ (2 : ℕ) ≠ 0),
      Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    have hlog : Complex.log (((2 : ℝ) : ℂ) ^ (2 : ℕ)) = 2 * Complex.log (2 : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)),
        Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hlog]
    ring
  have h4ne : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hden : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (Gammaℝ s * Gammaℝ (s + 1)) =
      ((Real.sqrt 2 / Real.sqrt π : ℝ) : ℂ) * G t := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def,
      show (s + 1) / 2 = s / 2 + 1 / 2 by ring,
      show -(s + 1) / 2 = -(s / 2 + 1 / 2) by ring]
    have hdup := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show 2 * (s / 2) = s by ring] at hdup
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    have hpi_comb : (π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2)) * (Real.sqrt π : ℂ) =
        ((Real.sqrt π)⁻¹ : ℝ) * (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) := by
      have hsqrt_pi : (Real.sqrt π : ℂ) = (π : ℂ) ^ (1 / 2 : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
        norm_num
      have hinv_sqrt : (((Real.sqrt π)⁻¹ : ℝ) : ℂ) = (π : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le,
          Complex.ofReal_cpow Real.pi_pos.le]
        norm_num
      rw [hsqrt_pi, hinv_sqrt, ← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne,
        ← Complex.cpow_add _ _ hpi_ne]
      congr 1
      apply Complex.ext <;> simp [s] <;> ring
    have h2_comb : (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (2 : ℂ) ^ (1 - s) = (Real.sqrt 2 : ℂ) := by
      rw [h4pow, ← Complex.cpow_add _ _ h2_ne]
      have hexp : (⟨0, t⟩ : ℂ) + (1 - s) = (1 / 2 : ℂ) := by
        apply Complex.ext <;> simp [s] <;> ring
      rw [hexp, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) *
          ((π : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
            ((π : ℂ) ^ (-(s / 2 + 1 / 2)) * Complex.Gamma (s / 2 + 1 / 2)))
        = ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (2 : ℂ) ^ (1 - s)) *
          ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2)) * (Real.sqrt π : ℂ)) *
          Complex.Gamma s := by
            have : Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2) =
                Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt π : ℂ) := hdup
            calc _ = (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) *
                ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2))) *
                (Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) := by ring
              _ = (4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) *
                ((π : ℂ) ^ (-s / 2) * (π : ℂ) ^ (-(s / 2 + 1 / 2))) *
                (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt π : ℂ)) := by rw [this]
              _ = _ := by ring
      _ = (Real.sqrt 2 : ℂ) * ((((Real.sqrt π)⁻¹ : ℝ) : ℂ) * (π : ℂ) ^ (-(⟨0, t⟩ : ℂ))) *
          Complex.Gamma s := by rw [h2_comb, hpi_comb]
      _ = ((Real.sqrt 2 / Real.sqrt π : ℝ) : ℂ) * G t := by
          unfold G
          dsimp [s]
          push_cast [div_eq_mul_inv]
          ring
  rw [← hden, F]
  change completedRiemannZeta s / Gammaℝ s * (DirichletCharacter.completedLFunction chi s / Gammaℝ (s + 1)) =
    completedRiemannZeta s * ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * DirichletCharacter.completedLFunction chi s) /
      ((4 : ℂ) ^ ((⟨0, t⟩ : ℂ) / 2) * (Gammaℝ s * Gammaℝ (s + 1)))
  have hgr1 : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have hgr2 : Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s]; norm_num)
  field_simp [h4ne, hgr1, hgr2]

private lemma Gamma_add_nat_eq (s : ℂ) (hs : 0 < s.re) :
    ∀ n : ℕ, Complex.Gamma (s + n) = (∏ k ∈ Finset.range n, (s + k)) * Complex.Gamma s
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Complex.Gamma_add_one _ (by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith),
      Gamma_add_nat_eq s hs n, Finset.prod_range_succ]
    ring

private lemma factor_polar {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (⟨a, t⟩ : ℂ) = (Real.sqrt (a ^ 2 + t ^ 2) : ℂ) *
      Complex.exp (I * (Real.arctan (t / a) : ℂ)) := by
  have hcos := Real.cos_arctan (t / a)
  have hsin := Real.sin_arctan (t / a)
  have hpos : 0 < a ^ 2 + t ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (t / a) ^ 2) = Real.sqrt (a ^ 2 + t ^ 2) / a := by
    rw [show 1 + (t / a) ^ 2 = (a ^ 2 + t ^ 2) / a ^ 2 by field_simp,
      Real.sqrt_div hpos.le, Real.sqrt_sq ha.le]
  rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hcos, hsin, hsq]
  have hsqrt_ne : Real.sqrt (a ^ 2 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1r : 1 / (Real.sqrt (a ^ 2 + t ^ 2) / a) = a / Real.sqrt (a ^ 2 + t ^ 2) := by
    field_simp [ha.ne', hsqrt_ne]
  have h2r : t / a / (Real.sqrt (a ^ 2 + t ^ 2) / a) = t / Real.sqrt (a ^ 2 + t ^ 2) := by
    field_simp [ha.ne', hsqrt_ne]
  rw [h1r, h2r]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hsqrt_ne]
  · simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [hsqrt_ne]

private lemma norm_exp_I_sub_one_le (y : ℝ) :
    ‖Complex.exp (I * (y : ℂ)) - 1‖ ≤ |y| := by
  have h1 : Complex.exp (I * (y : ℂ)) - 1 =
      Complex.exp (I * ((y / 2 : ℝ) : ℂ)) * (2 * I * (Real.sin (y / 2) : ℂ)) := by
    have he1 : Complex.exp (I * (y : ℂ)) =
        Complex.exp (I * ((y / 2 : ℝ) : ℂ)) * Complex.exp (I * ((y / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have he2 : (1 : ℂ) =
        Complex.exp (I * ((y / 2 : ℝ) : ℂ)) * Complex.exp (-(I * ((y / 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [he1]
    nth_rw 1 [he2]
    rw [← mul_sub]
    congr 1
    rw [mul_comm I, Complex.exp_mul_I, show -(↑(y / 2) * I) = (-(y / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [h1, norm_mul, norm_mul, norm_mul,
    show I * ((y / 2 : ℝ) : ℂ) = ((y / 2 : ℝ) : ℂ) * I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hsin := Real.abs_sin_le_abs (x := y / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma abs_log_le_sub_add_inv {u : ℝ} (hu : 0 < u) :
    |Real.log u| ≤ |u - 1| + |u⁻¹ - 1| := by
  by_cases h1 : 1 ≤ u
  · have hlog : 0 ≤ Real.log u := Real.log_nonneg h1
    rw [abs_of_nonneg hlog, abs_of_nonneg (by linarith)]
    linarith [Real.log_le_sub_one_of_pos hu, abs_nonneg (u⁻¹ - 1)]
  · push_neg at h1
    have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.le h1.le
    rw [abs_of_nonpos hlog, ← Real.log_inv]
    have hinv : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr h1.le
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [abs_of_nonneg (by linarith : 0 ≤ u⁻¹ - 1)]
    linarith [abs_nonneg (u - 1)]

private lemma abs_le_eps_add_sq {y ε : ℝ} (hε : 0 < ε) :
    |y| ≤ ε / 2 + y ^ 2 / (2 * ε) := by
  have hsq : 0 ≤ (|y| - ε) ^ 2 := sq_nonneg _
  have habs : |y| ^ 2 = y ^ 2 := sq_abs y
  have h2ε : 0 < 2 * ε := by linarith
  have hmain : 2 * ε * |y| ≤ ε ^ 2 + y ^ 2 := by nlinarith
  have := (div_le_div_iff_of_pos_right h2ε).mpr hmain
  have hl : 2 * ε * |y| / (2 * ε) = |y| := by field_simp [hε.ne']
  have hr : (ε ^ 2 + y ^ 2) / (2 * ε) = ε / 2 + y ^ 2 / (2 * ε) := by field_simp [hε.ne']
  linarith

private lemma real_gamma_integral_eq (s : ℝ) (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (s - 1) = Real.Gamma s := by
  rw [Real.Gamma_eq_integral hs]

private lemma integrable_gamma_weight (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
  Real.GammaIntegral_convergent hs

private lemma gN_coeff_id {N_r ε : ℝ} (hN : 10 ^ 13 ≤ N_r) (hε : 0 < ε) :
    ε + 1 / (2 * ε * N_r ^ 2) * ((N_r + 1 / 2 + 1) * (N_r + 1 / 2)) -
        1 / (ε * N_r) * (N_r + 1 / 2) + 1 / (2 * ε) +
        N_r ^ 2 / (2 * ε) / ((N_r - 1 / 2) * (N_r - 3 / 2)) -
        N_r / ε / (N_r - 1 / 2) + 1 / (2 * ε) =
    ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) := by
  have h1 : 1 / (2 * ε * N_r ^ 2) * ((N_r + 1 / 2 + 1) * (N_r + 1 / 2)) -
      1 / (ε * N_r) * (N_r + 1 / 2) + 1 / (2 * ε) =
      (N_r + 3 / 4) / (2 * ε * N_r ^ 2) := by
    have hN0 : N_r ≠ 0 := by linarith
    field_simp [hN0, hε.ne']
    ring
  have h2 : N_r ^ 2 / (2 * ε) / ((N_r - 1 / 2) * (N_r - 3 / 2)) -
      N_r / ε / (N_r - 1 / 2) + 1 / (2 * ε) =
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) := by
    have ha : N_r - 1 / 2 ≠ 0 := by linarith
    have hb : N_r - 3 / 2 ≠ 0 := by linarith
    have hD : 2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) ≠ 0 := by
      have : 0 < N_r - 1 / 2 := by linarith
      have : 0 < N_r - 3 / 2 := by linarith
      positivity
    apply mul_right_cancel₀ hD
    have hL1 : N_r ^ 2 / (2 * ε) / ((N_r - 1 / 2) * (N_r - 3 / 2)) *
        (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) = N_r ^ 2 := by
      rw [div_div, show 2 * ε * ((N_r - 1 / 2) * (N_r - 3 / 2)) =
          2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) by ring, div_mul_cancel₀ _ hD]
    have hL2 : N_r / ε / (N_r - 1 / 2) *
        (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) = 2 * N_r * (N_r - 3 / 2) := by
      rw [div_div, show 2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) =
          (ε * (N_r - 1 / 2)) * (2 * (N_r - 3 / 2)) by ring, ← mul_assoc,
          div_mul_cancel₀ _ (mul_ne_zero hε.ne' ha)]
      ring
    have hL3 : 1 / (2 * ε) * (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) =
        (N_r - 1 / 2) * (N_r - 3 / 2) := by
      rw [show 2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2) =
          (2 * ε) * ((N_r - 1 / 2) * (N_r - 3 / 2)) by ring, ← mul_assoc,
          one_div_mul_cancel (mul_ne_zero (by norm_num) hε.ne'), one_mul]
    rw [add_mul, sub_mul, hL1, hL2, hL3, div_mul_cancel₀ _ hD]
    ring
  linarith

private lemma gN_final_bound {N_r t : ℝ} (hN : 10 ^ 13 ≤ N_r) (ht0 : 0 ≤ t) (ht1 : t ≤ 8192) :
    let ε : ℝ := 1 / 200000
    t * (ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2))) ≤ 1 / 10 := by
  intro ε
  have hε : 0 < ε := by norm_num [ε]
  have hNpos : 0 < N_r := by linarith
  have ht_term1 : (N_r + 3 / 4) / (2 * ε * N_r ^ 2) ≤ 2 / (2 * ε * N_r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have ht_term2 : (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) ≤
      2 / (2 * ε * N_r) := by
    have : 0 < N_r - 1 / 2 := by linarith
    have : 0 < N_r - 3 / 2 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_le : ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) ≤ ε + 2 / (ε * N_r) := by
    have : 2 / (2 * ε * N_r) + 2 / (2 * ε * N_r) = 2 / (ε * N_r) := by
      field_simp [hε.ne', hNpos.ne']; ring
    linarith
  have h2eN : 2 / (ε * N_r) ≤ 2 / (ε * (10 ^ 13 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hnn_rhs : 0 ≤ ε + (N_r + 3 / 4) / (2 * ε * N_r ^ 2) +
      (N_r + 3 / 4) / (2 * ε * (N_r - 1 / 2) * (N_r - 3 / 2)) := by
    have : 0 < N_r - 1 / 2 := by linarith
    have : 0 < N_r - 3 / 2 := by linarith
    positivity
  calc t * _ ≤ 8192 * _ := mul_le_mul_of_nonneg_right ht1 hnn_rhs
    _ ≤ 8192 * (ε + 2 / (ε * (10 ^ 13 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hsum_le.trans (by linarith)) (by norm_num)
    _ ≤ 1 / 10 := by dsimp [ε]; norm_num

private noncomputable def gN (N : ℕ) (t : ℝ) : ℂ :=
  ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ /
    (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ)

private lemma norm_gN_sub_one_le {N : ℕ} (hN : (10 ^ 13 : ℕ) ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 8192) :
    ‖gN N t - 1‖ ≤ 1 / 10 := by
  have hNr : (10 ^ 13 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hGamPos : 0 < Real.Gamma ((N : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGamNe : (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hGamPos.ne'
  have hre_pos : (0 : ℝ) < (⟨(N : ℝ) + 1 / 2, t⟩ : ℂ).re := by simp; linarith
  have hGeq : Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ =
      ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) *
        ((x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)) := by
    rw [Complex.Gamma_eq_integral hre_pos, Complex.GammaIntegral]
  have hRint : (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) := by
    rw [← real_gamma_integral_eq ((N : ℝ) + 1 / 2) (by linarith)]
    exact (integral_ofReal (f := fun x : ℝ => Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1))).symm
  have hnum : ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ -
      (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ),
        ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
          (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1) := by
    rw [hGeq, ← integral_const_mul, hRint]
    have hint1 : IntegrableOn
        (fun x : ℝ => ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) *
          (((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)))
        (Set.Ioi 0) :=
      (Complex.GammaIntegral_convergent hre_pos).const_mul _
    have hint2 : IntegrableOn
        (fun x : ℝ => ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ)) (Set.Ioi 0) :=
      (integrable_gamma_weight ((N : ℝ) + 1 / 2) (by linarith)).ofReal
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hxpos : 0 < x := hx
    have hpow : ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1) =
        ((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
          Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) := by
      have hsplit : (⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1 =
          (((N : ℝ) + 1 / 2 - 1 : ℝ) : ℂ) + (⟨0, t⟩ : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsplit, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hxpos.ne'),
        ← Complex.ofReal_cpow hxpos.le,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNpos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos.ne'),
        ← Complex.ofReal_log hNpos.le, ← Complex.ofReal_log hxpos.le]
      have hexp_eq : Complex.exp ((Real.log N : ℂ) * -(⟨0, t⟩ : ℂ)) *
          Complex.exp ((Real.log x : ℂ) * (⟨0, t⟩ : ℂ)) =
          Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, Real.log_div hxpos.ne' hNpos.ne']
        congr 1
        apply Complex.ext <;> simp <;> ring
      calc Complex.exp ((Real.log N : ℂ) * -(⟨0, t⟩ : ℂ)) *
            (((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) * Complex.exp ((Real.log x : ℂ) * (⟨0, t⟩ : ℂ)))
          = ((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
              (Complex.exp ((Real.log N : ℂ) * -(⟨0, t⟩ : ℂ)) *
                Complex.exp ((Real.log x : ℂ) * (⟨0, t⟩ : ℂ))) := by ring
        _ = _ := by rw [hexp_eq]
    calc ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) *
          (((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)) -
          ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ)
        = ((Real.exp (-x) : ℝ) : ℂ) *
            (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (x : ℂ) ^ ((⟨(N : ℝ) + 1 / 2, t⟩ : ℂ) - 1)) -
          ((Real.exp (-x) : ℝ) : ℂ) * ((x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((Real.exp (-x) * x ^ ((N : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) *
            (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1) := by
            rw [hpow]; push_cast; ring
  have hg_eq : gN N t - 1 =
      (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ -
        (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ)) / (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) := by
    unfold gN
    rw [sub_div, div_self hGamNe]
  rw [hg_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hGamPos, hnum]
  rw [div_le_iff₀ hGamPos]
  -- Pointwise upper bound using ε = 1 / 200000
  let ε : ℝ := 1 / 200000
  have hε : 0 < ε := by positivity
  let a0 : ℝ := (N : ℝ) + 1 / 2
  let boundFn : ℝ → ℝ := fun x =>
    t * (ε * (Real.exp (-x) * x ^ (a0 - 1)) +
      (1 / (2 * ε * (N : ℝ) ^ 2)) * (Real.exp (-x) * x ^ (a0 + 2 - 1)) -
      (1 / (ε * (N : ℝ))) * (Real.exp (-x) * x ^ (a0 + 1 - 1)) +
      (1 / (2 * ε)) * (Real.exp (-x) * x ^ (a0 - 1)) +
      ((N : ℝ) ^ 2 / (2 * ε)) * (Real.exp (-x) * x ^ (a0 - 2 - 1)) -
      ((N : ℝ) / ε) * (Real.exp (-x) * x ^ (a0 - 1 - 1)) +
      (1 / (2 * ε)) * (Real.exp (-x) * x ^ (a0 - 1)))
  have h_w0 := integrable_gamma_weight a0 (by dsimp [a0]; linarith)
  have h_wp1 := integrable_gamma_weight (a0 + 1) (by dsimp [a0]; linarith)
  have h_wp2 := integrable_gamma_weight (a0 + 2) (by dsimp [a0]; linarith)
  have h_wm1 := integrable_gamma_weight (a0 - 1) (by dsimp [a0]; linarith)
  have h_wm2 := integrable_gamma_weight (a0 - 2) (by dsimp [a0]; linarith)
  have hbound_int : IntegrableOn boundFn (Set.Ioi 0) := by
    dsimp [boundFn]
    exact ((((((h_w0.const_mul _).add (h_wp2.const_mul _)).sub
      (h_wp1.const_mul _)).add (h_w0.const_mul _)).add
      (h_wm2.const_mul _)).sub (h_wm1.const_mul _)).add (h_w0.const_mul _) |>.const_mul t
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖((Real.exp (-x) * x ^ (a0 - 1) : ℝ) : ℂ) *
        (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1)‖ ≤ boundFn x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hw_nonneg : 0 ≤ Real.exp (-x) * x ^ (a0 - 1) := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
    have h1 := norm_exp_I_sub_one_le (t * Real.log (x / N))
    rw [abs_mul, abs_of_nonneg ht0] at h1
    have h2 := abs_log_le_sub_add_inv (div_pos hxpos hNpos)
    have h3 := abs_le_eps_add_sq (y := x / N - 1) hε
    have h4 := abs_le_eps_add_sq (y := (x / N)⁻¹ - 1) hε
    have hcomb : |Real.log (x / N)| ≤
        ε + (x / N - 1) ^ 2 / (2 * ε) + ((N : ℝ) / x - 1) ^ 2 / (2 * ε) := by
      rw [inv_div] at h2 h4
      linarith
    have hxp1 : x ^ (a0 + 1 - 1) = x ^ (a0 - 1) * x := by
      rw [show a0 + 1 - 1 = (a0 - 1) + 1 by ring, Real.rpow_add hxpos, Real.rpow_one]
    have hxp2 : x ^ (a0 + 2 - 1) = x ^ (a0 - 1) * x ^ 2 := by
      rw [show a0 + 2 - 1 = (a0 - 1) + 2 by ring, Real.rpow_add hxpos, Real.rpow_two]
    have hxm1 : x ^ (a0 - 1 - 1) = x ^ (a0 - 1) / x := by
      rw [show a0 - 1 - 1 = (a0 - 1) - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
    have hxm2 : x ^ (a0 - 2 - 1) = x ^ (a0 - 1) / x ^ 2 := by
      rw [show a0 - 2 - 1 = (a0 - 1) - 2 by ring, Real.rpow_sub hxpos, Real.rpow_two]
    have hbf : boundFn x = Real.exp (-x) * x ^ (a0 - 1) *
        (t * (ε + (x / N - 1) ^ 2 / (2 * ε) + ((N : ℝ) / x - 1) ^ 2 / (2 * ε))) := by
      dsimp [boundFn]
      rw [hxp1, hxp2, hxm1, hxm2]
      field_simp [hNpos.ne', hxpos.ne', hε.ne']
      ring
    rw [hbf]
    exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcomb ht0)) hw_nonneg
  have hnorm_le : ‖∫ x in Set.Ioi (0 : ℝ),
      ((Real.exp (-x) * x ^ (a0 - 1) : ℝ) : ℂ) *
        (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1)‖ ≤
      ∫ x in Set.Ioi (0 : ℝ), boundFn x := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ hbound_int measurableSet_Ioi hpt
    have hint_sub : IntegrableOn
        (fun x : ℝ => ((Real.exp (-x) * x ^ (a0 - 1) : ℝ) : ℂ) *
          (Complex.exp (I * ((t * Real.log (x / N) : ℝ) : ℂ)) - 1)) (Set.Ioi 0) := by
      refine hbound_int.mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_exp.measurable.comp measurable_neg).mul
            ((continuous_id.rpow_const fun _ => Or.inr (by dsimp [a0]; linarith)).measurable))).mul
          ((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul (Real.measurable_log.comp (measurable_id.div_const _)))))).sub
            measurable_const)).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hpt x hx
    exact hint_sub.norm
  have hint_val : ∫ x in Set.Ioi (0 : ℝ), boundFn x =
      t * (ε * Real.Gamma a0 +
        (1 / (2 * ε * (N : ℝ) ^ 2)) * Real.Gamma (a0 + 2) -
        (1 / (ε * (N : ℝ))) * Real.Gamma (a0 + 1) +
        (1 / (2 * ε)) * Real.Gamma a0 +
        ((N : ℝ) ^ 2 / (2 * ε)) * Real.Gamma (a0 - 2) -
        ((N : ℝ) / ε) * Real.Gamma (a0 - 1) +
        (1 / (2 * ε)) * Real.Gamma a0) := by
    dsimp [boundFn]
    rw [integral_const_mul]
    congr 1
    have i1 := h_w0.const_mul ε
    have i2 := h_wp2.const_mul (1 / (2 * ε * (N : ℝ) ^ 2))
    have i3 := h_wp1.const_mul (1 / (ε * (N : ℝ)))
    have i4 := h_w0.const_mul (1 / (2 * ε))
    have i5 := h_wm2.const_mul ((N : ℝ) ^ 2 / (2 * ε))
    have i6 := h_wm1.const_mul ((N : ℝ) / ε)
    have i7 := h_w0.const_mul (1 / (2 * ε))
    have j12 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)))
        (volume.restrict (Set.Ioi 0)) := i1.add i2
    have j13 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)))
        (volume.restrict (Set.Ioi 0)) := j12.sub i3
    have j14 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)) +
        1 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 1)))
        (volume.restrict (Set.Ioi 0)) := j13.add i4
    have j15 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)) +
        1 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 1)) +
        (N : ℝ) ^ 2 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 2 - 1)))
        (volume.restrict (Set.Ioi 0)) := j14.add i5
    have j16 : Integrable (fun a => ε * (Real.exp (-a) * a ^ (a0 - 1)) +
        1 / (2 * ε * (N : ℝ) ^ 2) * (Real.exp (-a) * a ^ (a0 + 2 - 1)) -
        1 / (ε * (N : ℝ)) * (Real.exp (-a) * a ^ (a0 + 1 - 1)) +
        1 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 1)) +
        (N : ℝ) ^ 2 / (2 * ε) * (Real.exp (-a) * a ^ (a0 - 2 - 1)) -
        (N : ℝ) / ε * (Real.exp (-a) * a ^ (a0 - 1 - 1)))
        (volume.restrict (Set.Ioi 0)) := j15.sub i6
    rw [integral_add j16 i7, integral_sub j15 i6, integral_add j14 i5,
      integral_add j13 i4, integral_sub j12 i3, integral_add i1 i2]
    simp only [integral_const_mul,
      real_gamma_integral_eq a0 (by dsimp [a0]; linarith),
      real_gamma_integral_eq (a0 + 1) (by dsimp [a0]; linarith),
      real_gamma_integral_eq (a0 + 2) (by dsimp [a0]; linarith),
      real_gamma_integral_eq (a0 - 1) (by dsimp [a0]; linarith),
      real_gamma_integral_eq (a0 - 2) (by dsimp [a0]; linarith)]
  have hgp1 : Real.Gamma (a0 + 1) = a0 * Real.Gamma a0 :=
    Real.Gamma_add_one (by dsimp [a0]; linarith)
  have hgp2 : Real.Gamma (a0 + 2) = (a0 + 1) * a0 * Real.Gamma a0 := by
    rw [show a0 + 2 = (a0 + 1) + 1 by ring, Real.Gamma_add_one (by dsimp [a0]; linarith),
      hgp1]; ring
  have hgm1 : Real.Gamma (a0 - 1) = Real.Gamma a0 / (a0 - 1) := by
    have h := Real.Gamma_add_one (s := a0 - 1) (by dsimp [a0]; linarith)
    rw [sub_add_cancel] at h
    rw [h, mul_div_cancel_left₀ _ (by dsimp [a0]; linarith)]
  have hgm2 : Real.Gamma (a0 - 2) = Real.Gamma a0 / ((a0 - 1) * (a0 - 2)) := by
    have h := Real.Gamma_add_one (s := a0 - 2) (by dsimp [a0]; linarith)
    rw [show a0 - 2 + 1 = a0 - 1 by ring, hgm1] at h
    have ha1 : a0 - 1 ≠ 0 := by dsimp [a0]; linarith
    have ha2 : a0 - 2 ≠ 0 := by dsimp [a0]; linarith
    field_simp [ha1, ha2] at h ⊢
    linarith
  have h_alg : ∫ x in Set.Ioi (0 : ℝ), boundFn x =
      t * (ε + ((N : ℝ) + 3 / 4) / (2 * ε * (N : ℝ) ^ 2) +
        ((N : ℝ) + 3 / 4) / (2 * ε * ((N : ℝ) - 1 / 2) * ((N : ℝ) - 3 / 2))) *
      Real.Gamma a0 := by
    rw [hint_val, hgp1, hgp2, hgm1, hgm2]
    have ha0 : a0 = (N : ℝ) + 1 / 2 := rfl
    rw [ha0, show (N : ℝ) + 1 / 2 - 1 = (N : ℝ) - 1 / 2 by ring,
      show (N : ℝ) + 1 / 2 - 2 = (N : ℝ) - 3 / 2 by ring]
    have hcoeff := gN_coeff_id hNr hε
    calc t * (ε * Real.Gamma ((N : ℝ) + 1 / 2) +
            1 / (2 * ε * (N : ℝ) ^ 2) * (((N : ℝ) + 1 / 2 + 1) * ((N : ℝ) + 1 / 2) * Real.Gamma ((N : ℝ) + 1 / 2)) -
            1 / (ε * (N : ℝ)) * (((N : ℝ) + 1 / 2) * Real.Gamma ((N : ℝ) + 1 / 2)) +
            1 / (2 * ε) * Real.Gamma ((N : ℝ) + 1 / 2) +
            (N : ℝ) ^ 2 / (2 * ε) * (Real.Gamma ((N : ℝ) + 1 / 2) / (((N : ℝ) - 1 / 2) * ((N : ℝ) - 3 / 2))) -
            (N : ℝ) / ε * (Real.Gamma ((N : ℝ) + 1 / 2) / ((N : ℝ) - 1 / 2)) +
            1 / (2 * ε) * Real.Gamma ((N : ℝ) + 1 / 2))
        = t * (ε + 1 / (2 * ε * (N : ℝ) ^ 2) * (((N : ℝ) + 1 / 2 + 1) * ((N : ℝ) + 1 / 2)) -
            1 / (ε * (N : ℝ)) * ((N : ℝ) + 1 / 2) + 1 / (2 * ε) +
            (N : ℝ) ^ 2 / (2 * ε) / (((N : ℝ) - 1 / 2) * ((N : ℝ) - 3 / 2)) -
            (N : ℝ) / ε / ((N : ℝ) - 1 / 2) + 1 / (2 * ε)) *
          Real.Gamma ((N : ℝ) + 1 / 2) := by ring
      _ = _ := by rw [hcoeff]
  refine hnorm_le.trans ?_
  rw [h_alg]
  exact mul_le_mul_of_nonneg_right (gN_final_bound hNr ht0 ht1) hGamPos.le

private lemma arctan_diff_bounds {a l r : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hlr : l ≤ r) :
    (r - l) / (a * (1 + (r / a) ^ 2)) ≤ Real.arctan (r / a) - Real.arctan (l / a) ∧
    Real.arctan (r / a) - Real.arctan (l / a) ≤ (r - l) / a := by
  by_cases heq : l = r
  · subst heq; simp
  · have hlt : l / a < r / a := div_lt_div_of_pos_right (lt_of_le_of_ne hlr heq) ha
    have hmvt := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) hlt
      (Real.continuous_arctan.continuousOn) (fun x _ => Real.hasDerivAt_arctan x)
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := hmvt
    have hdiff : Real.arctan (r / a) - Real.arctan (l / a) =
        (r - l) / a * (1 / (1 + c ^ 2)) := by
      have hne : r / a - l / a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h1 : (Real.arctan (r / a) - Real.arctan (l / a)) =
          (r / a - l / a) * (1 / (1 + c ^ 2)) := by
        rw [hslope]; field_simp [hne]
      rw [h1, ← sub_div]
    rw [hdiff]
    constructor
    · have hc_nonneg : 0 ≤ c := le_trans (div_nonneg hl ha.le) hc1.le
      have hcsq : c ^ 2 ≤ (r / a) ^ 2 := sq_le_sq' (by linarith) hc2.le
      have hinv : 1 / (1 + (r / a) ^ 2) ≤ 1 / (1 + c ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hinv (div_nonneg (sub_nonneg.mpr hlr) ha.le)
      calc (r - l) / (a * (1 + (r / a) ^ 2)) = (r - l) / a * (1 / (1 + (r / a) ^ 2)) := by
            field_simp [ha.ne']
        _ ≤ _ := this
    · have hinv : 1 / (1 + c ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [sq_nonneg c]
      calc (r - l) / a * (1 / (1 + c ^ 2)) ≤ (r - l) / a * 1 :=
            mul_le_mul_of_nonneg_left hinv (div_nonneg (by linarith) ha.le)
        _ = (r - l) / a := mul_one _

private lemma log_step_bounds {x : ℝ} (hx : 1 < x) :
    Real.log ((x + 1) / x) ≤ 1 / x ∧ 1 / x ≤ Real.log (x / (x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx0)
    have : (x + 1) / x - 1 = 1 / x := by field_simp [hx0.ne']; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
    have hlog : Real.log ((x - 1) / x) = -Real.log (x / (x - 1)) := by
      rw [← Real.log_inv, inv_div]
    have : (x - 1) / x - 1 = -(1 / x) := by field_simp [hx0.ne']; ring
    linarith

private lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma G_mul_conj_re_pos {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 8192)
    (hw : r - l ≤ 1 / 16) :
    0 < (G l * starRingEnd ℂ (G r)).re := by
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 10 ^ 13 := ⟨10 ^ 13, rfl⟩
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = 10 ^ 5 := ⟨10 ^ 5, rfl⟩
  have hN_ge : (10 ^ 13 : ℕ) ≤ N := by omega
  have hMN : M ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (N : ℝ) = (10 : ℝ) ^ (13 : ℕ) := by rw [hN_eq]; norm_num
  have hMr : (M : ℝ) = (10 : ℝ) ^ (5 : ℕ) := by rw [hM_eq]; norm_num
  have hNpos : (0 : ℝ) < N := by rw [hNr]; positivity
  have hG_rep : ∀ t : ℝ,
      G t = ((Real.Gamma ((N : ℝ) + 1 / 2) /
          ∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) *
        Complex.exp (I * ((t * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
        gN N t := by
    intro t
    let s : ℂ := ⟨1 / 2, t⟩
    have hsre : 0 < s.re := by simp [s]
    have hshift := Gamma_add_nat_eq s hsre N
    have hsn : s + (N : ℂ) = ⟨(N : ℝ) + 1 / 2, t⟩ := by
      apply Complex.ext <;> simp [s] <;> ring
    rw [hsn] at hshift
    have hprod_ne : (∏ k ∈ Finset.range N, (s + (k : ℂ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k _ h0
      have := congrArg Complex.re h0
      simp [s] at this
      linarith
    have hGamma_eq : Complex.Gamma s =
        Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ / ∏ k ∈ Finset.range N, (s + (k : ℂ)) := by
      rw [hshift, mul_div_cancel_left₀ _ hprod_ne]
    have hprod_pol : ∏ k ∈ Finset.range N, (s + (k : ℂ)) =
        ((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) *
          Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
      have h1 : ∀ k ∈ Finset.range N,
          s + (k : ℂ) = (Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℂ) *
            Complex.exp (I * (Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℂ)) := by
        intro k _
        have hsk : s + (k : ℂ) = ⟨(k : ℝ) + 1 / 2, t⟩ := by
          apply Complex.ext <;> simp [s] <;> ring
        rw [hsk]
        exact factor_polar (by positivity) t
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · push_cast; rfl
      · push_cast; rw [Finset.mul_sum]
    have hGamPos : 0 < Real.Gamma ((N : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hGamNe : (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hGamPos.ne'
    have hNpow_ne : ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNpos.ne')]
      exact Complex.exp_ne_zero _
    have hpi_N : (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹ =
        Complex.exp (I * ((t * Real.log ((N : ℝ) / π) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hNpos.ne'),
        ← Complex.exp_neg, ← Complex.exp_add, ← Complex.ofReal_log Real.pi_pos.le,
        ← Complex.ofReal_log hNpos.le, Real.log_div hNpos.ne' Real.pi_pos.ne']
      congr 1
      apply Complex.ext <;> simp <;> ring
    have hgN_mul : Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩ =
        (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹ * gN N t := by
      unfold gN
      set a : ℂ := (Real.Gamma ((N : ℝ) + 1 / 2) : ℂ)
      set b : ℂ := ((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ))
      set g : ℂ := Complex.Gamma ⟨(N : ℝ) + 1 / 2, t⟩
      field_simp [hGamNe, hNpow_ne]
    unfold G
    change (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * Complex.Gamma s = _
    rw [hGamma_eq, hgN_mul, hprod_pol]
    have hRne : ((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
      intro k _
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_sub : Complex.exp (I * ((t * Real.log ((N : ℝ) / π) : ℝ) : ℂ)) /
        Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) =
        Complex.exp (I * ((t * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
      rw [← Complex.exp_sub]
      congr 1
      rw [Complex.ofReal_sub]
      ring
    calc (π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) *
          ((Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹ * gN N t /
            (((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) *
              Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))))
        = ((Real.Gamma ((N : ℝ) + 1 / 2) : ℂ) /
            ((∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ)) *
          (((π : ℂ) ^ (-(⟨0, t⟩ : ℂ)) * (((N : ℝ) : ℂ) ^ (-(⟨0, t⟩ : ℂ)))⁻¹) /
            Complex.exp (I * ((∑ k ∈ Finset.range N, Real.arctan (t / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))) *
          gN N t := by ring
      _ = _ := by
          rw [hpi_N, hexp_sub]
          push_cast
          rfl
  let Rl : ℝ := Real.Gamma ((N : ℝ) + 1 / 2) /
    ∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + l ^ 2)
  let Rr : ℝ := Real.Gamma ((N : ℝ) + 1 / 2) /
    ∏ k ∈ Finset.range N, Real.sqrt (((k : ℝ) + 1 / 2) ^ 2 + r ^ 2)
  have hRl_pos : 0 < Rl := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (by positivity))
  have hRr_pos : 0 < Rr := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (by positivity))
  let θ : ℝ := -(r - l) * Real.log ((N : ℝ) / π) +
    ∑ k ∈ Finset.range N, (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2)))
  have hprod : G l * starRingEnd ℂ (G r) =
      ((Rl * Rr : ℝ) : ℂ) * (Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r))) := by
    rw [hG_rep l, hG_rep r, map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj_exp : starRingEnd ℂ (I * ((r * Real.log ((N : ℝ) / π) -
        ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) =
        -(I * ((r * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj_exp]
    have hexp_mul :
        Complex.exp (I * ((l * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (l / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
        Complex.exp (-(I * ((r * Real.log ((N : ℝ) / π) -
          ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))) =
        Complex.exp (I * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [θ]
      rw [Finset.sum_sub_distrib]
      push_cast; ring
    calc (Rl : ℂ) * Complex.exp (I * ((l * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (l / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) * gN N l *
          ((Rr : ℂ) * Complex.exp (-(I * ((r * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ))) *
            starRingEnd ℂ (gN N r))
        = ((Rl * Rr : ℝ) : ℂ) *
          ((Complex.exp (I * ((l * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (l / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
            Complex.exp (-(I * ((r * Real.log ((N : ℝ) / π) -
            ∑ k ∈ Finset.range N, Real.arctan (r / ((k : ℝ) + 1 / 2)) : ℝ) : ℂ)))) *
            (gN N l * starRingEnd ℂ (gN N r))) := by push_cast; ring
      _ = _ := by rw [hexp_mul]
  rw [hprod, Complex.re_ofReal_mul]
  refine mul_pos (mul_pos hRl_pos hRr_pos) ?_
  -- Bound θ ∈ [-4/5, 4/5]
  have hsum_ub : ∑ k ∈ Finset.range N,
      (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) ≤
      (r - l) * (2 + Real.log (2 * (N : ℝ))) := by
    have h1 : ∑ k ∈ Finset.range N,
        (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) ≤
        ∑ k ∈ Finset.range N, (r - l) / ((k : ℝ) + 1 / 2) :=
      Finset.sum_le_sum fun k _ => (arctan_diff_bounds (by positivity) hl hlr.le).2
    have h2 : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤ 2 + Real.log (2 * (N : ℝ)) := by
      have hsplit : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) =
          2 + ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
        have : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext k; simp; omega
        rw [this, Finset.sum_insert (by simp)]
        norm_num
      have htel : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤
          Real.log (2 * (N : ℝ) - 1) := by
        have hstep : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤
            ∑ k ∈ Finset.Ico 1 N,
              (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
          have hlb := (log_step_bounds (x := (k : ℝ) + 1 / 2) (by linarith)).2
          rw [show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 by ring,
            Real.log_div (by linarith) (by linarith)] at hlb
          exact hlb
        have htele : ∑ k ∈ Finset.Ico 1 N,
            (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
            Real.log ((N : ℝ) - 1 / 2) - Real.log (1 / 2) := by
          have := sum_Ico_telescope (fun k : ℕ => Real.log ((k : ℝ) - 1 / 2)) hN1
          have hcongr : ∑ k ∈ Finset.Ico 1 N,
              (Real.log (((k + 1 : ℕ) : ℝ) - 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
              ∑ k ∈ Finset.Ico 1 N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring_nf
          rw [← hcongr, this]
          norm_num
        rw [htele, ← Real.log_div (by linarith) (by norm_num)] at hstep
        have : ((N : ℝ) - 1 / 2) / (1 / 2) = 2 * (N : ℝ) - 1 := by ring
        rw [this] at hstep
        exact hstep
      have hlogle : Real.log (2 * (N : ℝ) - 1) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hfactor : ∑ k ∈ Finset.range N, (r - l) / ((k : ℝ) + 1 / 2) =
        (r - l) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    exact h1.trans (by rw [hfactor]; exact mul_le_mul_of_nonneg_left h2 (by linarith))
  have hsum_lb : (100 / 101 : ℝ) * (r - l) * Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) ≤
      ∑ k ∈ Finset.range N,
        (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) := by
    have hsub : Finset.Ico M N ⊆ Finset.range N := fun k hk =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have h1 : ∑ k ∈ Finset.Ico M N,
        (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) ≤
        ∑ k ∈ Finset.range N,
          (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by
        have := (arctan_diff_bounds (a := (k : ℝ) + 1 / 2) (by positivity) hl hlr.le).1
        exact le_trans (by positivity) this)
    have h2 : ∑ k ∈ Finset.Ico M N,
        (100 / 101 : ℝ) * (r - l) * (Real.log ((k : ℝ) + 3 / 2) - Real.log ((k : ℝ) + 1 / 2)) ≤
        ∑ k ∈ Finset.Ico M N,
          (Real.arctan (r / ((k : ℝ) + 1 / 2)) - Real.arctan (l / ((k : ℝ) + 1 / 2))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkM : (10 ^ 5 : ℝ) ≤ (k : ℝ) := by
        rw [← hMr]; exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hka : (10 ^ 5 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
      have hlb := (arctan_diff_bounds (a := (k : ℝ) + 1 / 2) (by positivity) hl hlr.le).1
      have hsq : (r / ((k : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 100 := by
        have hdiv : r / ((k : ℝ) + 1 / 2) ≤ 8192 / 10 ^ 5 := by
          have : r / ((k : ℝ) + 1 / 2) ≤ 8192 / ((k : ℝ) + 1 / 2) :=
            div_le_div_of_nonneg_right hr (by positivity)
          exact this.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hka.le)
        have hnn : 0 ≤ r / ((k : ℝ) + 1 / 2) := div_nonneg (by linarith) (by positivity)
        have hsq1 : (r / ((k : ℝ) + 1 / 2)) ^ 2 ≤ (8192 / (10 ^ 5 : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hdiv
        linarith [show (8192 / (10 ^ 5 : ℝ)) ^ 2 ≤ 1 / 100 by norm_num]
      have hden : 1 + (r / ((k : ℝ) + 1 / 2)) ^ 2 ≤ 101 / 100 := by linarith
      have hlog := (log_step_bounds (x := (k : ℝ) + 1 / 2) (by linarith)).1
      rw [show (k : ℝ) + 1 / 2 + 1 = (k : ℝ) + 3 / 2 by ring,
        Real.log_div (by positivity) (by positivity)] at hlog
      have hfrac : (100 / 101 : ℝ) * (r - l) * (1 / ((k : ℝ) + 1 / 2)) ≤
          (r - l) / (((k : ℝ) + 1 / 2) * (1 + (r / ((k : ℝ) + 1 / 2)) ^ 2)) := by
        rw [show (100 / 101 : ℝ) * (r - l) * (1 / ((k : ℝ) + 1 / 2)) =
            (r - l) / (((k : ℝ) + 1 / 2) * (101 / 100)) by field_simp]
        exact div_le_div_of_nonneg_left (by linarith) (by positivity)
          (mul_le_mul_of_nonneg_left hden (by positivity))
      exact (mul_le_mul_of_nonneg_left hlog (by linarith)).trans (hfrac.trans hlb)
    have htele : ∑ k ∈ Finset.Ico M N,
        (Real.log ((k : ℝ) + 3 / 2) - Real.log ((k : ℝ) + 1 / 2)) =
        Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) := by
      have := sum_Ico_telescope (fun k : ℕ => Real.log ((k : ℝ) + 1 / 2)) hMN
      have hcongr : ∑ k ∈ Finset.Ico M N,
          (Real.log (((k + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((k : ℝ) + 1 / 2)) =
          ∑ k ∈ Finset.Ico M N, (Real.log ((k : ℝ) + 3 / 2) - Real.log ((k : ℝ) + 1 / 2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring_nf
      rw [← hcongr, this, Real.log_div (by positivity) (by positivity)]
    rw [← Finset.mul_sum, htele] at h2
    exact h2.trans h1
  -- Numeric bounds on log(2), log(π), log(N), log(M + 1/2)
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlogpi_pos : 1 < Real.log π := by
    rw [Real.lt_log_iff_exp_lt Real.pi_pos]
    linarith [Real.exp_one_lt_d9, Real.pi_gt_d2]
  have hlogpi_ub : Real.log π < 2 := by
    rw [Real.log_lt_iff_lt_exp Real.pi_pos]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (2.71 : ℝ) ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
      nlinarith
    linarith [Real.pi_lt_d2]
  have hlog10_ub : Real.log 10 < 5 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (10 : ℝ) ^ 2 < Real.exp 5 := by
      have : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h1 : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
      norm_num at h1 ⊢
      linarith
    have hsq2 : (Real.exp (5 / 2)) ^ 2 = Real.exp 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (5 / 2)]
  have hlogN_ub : Real.log (N : ℝ) < 33 := by
    rw [hNr, Real.log_pow]
    push_cast
    linarith
  have hlogM_ub : Real.log ((M : ℝ) + 1 / 2) < 27 / 2 := by
    have h1 : (M : ℝ) + 1 / 2 < (10 : ℝ) ^ (5 : ℕ) * 2 := by rw [hMr]; norm_num
    have h2 : Real.log ((M : ℝ) + 1 / 2) < Real.log ((10 : ℝ) ^ (5 : ℕ) * 2) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hθ_ub : θ ≤ 4 / 5 := by
    dsimp [θ]
    rw [Real.log_div hNpos.ne' Real.pi_pos.ne']
    have hlog2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hNpos.ne'
    rw [hlog2N] at hsum_ub
    have h1 : -(r - l) * (Real.log (N : ℝ) - Real.log π) +
        (r - l) * (2 + (Real.log 2 + Real.log (N : ℝ))) =
        (r - l) * (2 + Real.log 2 + Real.log π) := by ring
    have h2 : (r - l) * (2 + Real.log 2 + Real.log π) ≤ (1 / 16) * 5 := by
      have : 2 + Real.log 2 + Real.log π ≤ 5 := by linarith
      have : (r - l) * (2 + Real.log 2 + Real.log π) ≤ (r - l) * 5 :=
        mul_le_mul_of_nonneg_left this (by linarith)
      linarith
    linarith
  have hθ_lb : -(4 / 5 : ℝ) ≤ θ := by
    dsimp [θ]
    rw [Real.log_div hNpos.ne' Real.pi_pos.ne']
    have hlog_ge : Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2) ≤
        Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) := by
      rw [Real.log_div (by positivity) (by positivity)]
      linarith [Real.log_le_log hNpos (by linarith : (N : ℝ) ≤ (N : ℝ) + 1 / 2)]
    have hlb2 : (100 / 101 : ℝ) * (r - l) * (Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2)) ≤
        (100 / 101 : ℝ) * (r - l) * Real.log (((N : ℝ) + 1 / 2) / ((M : ℝ) + 1 / 2)) :=
      mul_le_mul_of_nonneg_left hlog_ge (by linarith)
    have hcomb : -(r - l) * (Real.log (N : ℝ) - Real.log π) +
        (100 / 101 : ℝ) * (r - l) * (Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2)) =
        -(r - l) * ((1 / 101 : ℝ) * Real.log (N : ℝ) +
          (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π) := by ring
    have hpos_br : (1 / 101 : ℝ) * Real.log (N : ℝ) +
        (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π ≤ 12.8 := by
      linarith
    have hmul : (r - l) * ((1 / 101 : ℝ) * Real.log (N : ℝ) +
        (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π) ≤ (1 / 16) * 12.8 := by
      have h1 : (r - l) * ((1 / 101 : ℝ) * Real.log (N : ℝ) +
          (100 / 101 : ℝ) * Real.log ((M : ℝ) + 1 / 2) - Real.log π) ≤ (r - l) * 12.8 :=
        mul_le_mul_of_nonneg_left hpos_br (by linarith)
      linarith
    linarith
  have hcos : 17 / 25 ≤ Real.cos θ := by
    have hsq : θ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  -- Bound ‖gN N l * conj(gN N r) - 1‖ ≤ 21 / 100
  have hgl := norm_gN_sub_one_le hN_ge hl (by linarith)
  have hgr := norm_gN_sub_one_le hN_ge (by linarith) hr
  have hgr_norm : ‖gN N r‖ ≤ 11 / 10 := by
    have := norm_sub_norm_le (gN N r) 1
    simp only [norm_one] at this
    linarith
  have hprod_err : ‖gN N l * starRingEnd ℂ (gN N r) - 1‖ ≤ 21 / 100 := by
    have hdecomp : gN N l * starRingEnd ℂ (gN N r) - 1 =
        (gN N l - 1) * starRingEnd ℂ (gN N r) + starRingEnd ℂ (gN N r - 1) := by
      simp [map_sub, map_one]; ring
    rw [hdecomp]
    calc ‖(gN N l - 1) * starRingEnd ℂ (gN N r) + starRingEnd ℂ (gN N r - 1)‖
        ≤ ‖(gN N l - 1) * starRingEnd ℂ (gN N r)‖ + ‖starRingEnd ℂ (gN N r - 1)‖ :=
          norm_add_le _ _
      _ = ‖gN N l - 1‖ * ‖gN N r‖ + ‖gN N r - 1‖ := by
          rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ ≤ (1 / 10) * (11 / 10) + 1 / 10 := by nlinarith [norm_nonneg (gN N r)]
      _ = 21 / 100 := by norm_num
  have hsplit : Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r)) =
      Complex.exp (I * (θ : ℂ)) +
      Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r) - 1) := by ring
  rw [hsplit, Complex.add_re]
  have hre1 : (Complex.exp (I * (θ : ℂ))).re = Real.cos θ := by
    rw [mul_comm I, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre2 : -(21 / 100 : ℝ) ≤
      (Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r) - 1)).re := by
    have habs := Complex.abs_re_le_norm
      (Complex.exp (I * (θ : ℂ)) * (gN N l * starRingEnd ℂ (gN N r) - 1))
    have hnorm : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm, one_mul] at habs
    linarith [(abs_le.mp (habs.trans hprod_err)).1]
  linarith

theorem h2_proof : OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1.H2 := by
  intro l r hl hlr hr hw hneg
  dsimp only at hneg ⊢
  rw [P_eq_F_div_G l, P_eq_F_div_G r] at hneg
  let c : ℝ := Real.sqrt 2 / Real.sqrt π
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr Real.pi_pos)
  have hGl_ne : G l ≠ 0 := by
    unfold G
    apply mul_ne_zero
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hGr_ne : G r ≠ 0 := by
    unfold G
    apply mul_ne_zero
    · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hGl_norm : 0 < ‖G l‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hGl_ne)
  have hGr_norm : 0 < ‖G r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hGr_ne)
  have hFl_eq : F l = ((F l).re : ℂ) := by apply Complex.ext <;> simp [F_im_eq_zero]
  have hFr_eq : F r = ((F r).re : ℂ) := by apply Complex.ext <;> simp [F_im_eq_zero]
  have hre_formula :
      (F l / ((c : ℂ) * G l) * starRingEnd ℂ (F r / ((c : ℂ) * G r))).re =
        ((F l).re * (F r).re / (c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2)) *
          (G l * starRingEnd ℂ (G r)).re := by
    have h1 : F l / ((c : ℂ) * G l) * starRingEnd ℂ (F r / ((c : ℂ) * G r)) =
        (((F l).re * (F r).re / (c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2) : ℝ) : ℂ) *
          (starRingEnd ℂ (G l) * G r) := by
      have hGmul1 : (‖G l‖ : ℂ) ^ 2 = G l * starRingEnd ℂ (G l) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hGmul2 : (‖G r‖ : ℂ) ^ 2 = G r * starRingEnd ℂ (G r) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [map_div₀, map_mul, Complex.conj_ofReal]
      conv_lhs => rw [hFl_eq, hFr_eq, Complex.conj_ofReal]
      have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hGrc_ne : starRingEnd ℂ (G r) ≠ 0 := by
        intro h0; exact hGr_ne ((map_eq_zero _).mp h0)
      have hGlc_ne : starRingEnd ℂ (G l) ≠ 0 := by
        intro h0; exact hGl_ne ((map_eq_zero _).mp h0)
      push_cast
      rw [hGmul1, hGmul2]
      field_simp [hcne, hGl_ne, hGrc_ne, hGr_ne, hGlc_ne]
    have hconj_re : (starRingEnd ℂ (G l) * G r).re = (G l * starRingEnd ℂ (G r)).re := by
      have : starRingEnd ℂ (G l * starRingEnd ℂ (G r)) = starRingEnd ℂ (G l) * G r := by
        simp [map_mul]
      rw [← this, Complex.conj_re]
    rw [h1, Complex.re_ofReal_mul, hconj_re]
  have hGpos := G_mul_conj_re_pos hl hlr hr hw
  rw [hre_formula] at hneg
  have hden_pos : 0 < c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2 := by positivity
  have hprod_neg : (F l).re * (F r).re < 0 := by
    have h1 : (F l).re * (F r).re / (c ^ 2 * ‖G l‖ ^ 2 * ‖G r‖ ^ 2) < 0 := by
      by_contra! hge
      have := mul_nonneg hge hGpos.le
      linarith
    exact ((div_neg_iff.mp h1).resolve_left (fun h => by linarith [h.2])).1
  have hcont_re : ContinuousOn (fun t : ℝ => (F t).re) (Set.Icc l r) :=
    (Complex.continuous_re.comp continuous_F).continuousOn
  have hex : ∃ t ∈ Set.Ioo l r, (F t).re = 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_neg.ne) with hlt | hgt
    · have hFr_pos : 0 < (F r).re := by nlinarith
      exact intermediate_value_Ioo hlr.le hcont_re ⟨hlt, hFr_pos⟩
    · have hFr_neg : (F r).re < 0 := by nlinarith
      exact intermediate_value_Ioo' hlr.le hcont_re ⟨hFr_neg, hgt⟩
  obtain ⟨t, ht, hFt_re⟩ := hex
  refine ⟨t, ht, ?_⟩
  rw [P_eq_F_div_G t]
  have hFt : F t = 0 := by apply Complex.ext <;> simp [hFt_re, F_im_eq_zero]
  simp [hFt]

end OMA.A263979Phase

theorem OMA.solution : OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1.H2 :=
  OMA.A263979Phase.h2_proof
