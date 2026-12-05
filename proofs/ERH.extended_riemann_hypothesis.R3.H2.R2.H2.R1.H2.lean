import OMAReductions.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Topology

/-!
# Proof of Step H2 of `ERH.extended_riemann_hypothesis.R3.H2.R2.H2.R1`

Both the entire extension `F` and the completed Dedekind zeta expression are
complex-analytic on the open convex half-plane `{z : ℂ | 1 < z.re}` and agree on
a neighborhood of `2`, so they coincide throughout `{z : ℂ | 1 < z.re}` by
identity of analytic functions. On `1 < z.re`, the polynomial, exponential, and
archimedean Gamma factors are nonzero, and prime-ideal sifting (adapted from
`OMA.ReciprocalRadius` in `ERH.extended_riemann_hypothesis.R3.H1`) shows
`dedekindZeta K z ≠ 0`.
-/

namespace OMA.ProofERHR3H2R2H2R1H2

section ReciprocalSift

open Complex Filter Set NumberField Asymptotics
open scoped NumberField Topology NNReal ENNReal Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable abbrev ideals := Ideal (𝓞 K)
noncomputable abbrev fiber (n : ℕ) := {I : ideals K // Ideal.absNorm I = n}
noncomputable abbrev a (n : ℕ) := Nat.card (fiber K n)

theorem coeff_mean :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (a K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, a, fiber]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem series_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (a K n : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (a K n : ℝ))
    (r := 1) (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using coeff_mean K))
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  simpa only [ofReal_natCast] using h

theorem analytic_right {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ (dedekindZeta K) s := by
  have ha : LSeries.abscissaOfAbsConv (fun n => (a K n : ℂ)) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => series_summable K (s := x) hx
  exact LSeries_analyticOnNhd _ s (ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

noncomputable def weight (s : ℂ) (I : ideals K) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

theorem weight_mul (s : ℂ) (I J : ideals K) :
    weight K s (I * J) = weight K s I * weight K s J := by
  simp only [weight, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]

theorem term_eq {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    LSeries.term (fun k => (a K k : ℂ)) s n = (a K n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero' hs, cpow_neg, div_eq_mul_inv]

private noncomputable abbrev fiberFintype (n : ℕ) : Fintype (fiber K n) :=
  (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).fintype

theorem fiber_sum {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    (∑' I : fiber K n, weight K s I.val) = LSeries.term (fun k => (a K k : ℂ)) s n := by
  let _ := fiberFintype K n
  rw [term_eq K hs, tsum_fintype]
  simp [weight, fun I : fiber K n => I.property, a, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem fiber_norm {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    (∑' I : fiber K n, ‖weight K s I.val‖) = ‖LSeries.term (fun k => (a K k : ℂ)) s n‖ := by
  let _ := fiberFintype K n
  rw [term_eq K hs, tsum_fintype, norm_mul]
  simp [weight, fun I : fiber K n => I.property, a, Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem norm_summable {s : ℂ} (hs : 1 < s.re) : Summable fun I => ‖weight K s I‖ := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  let F (n : ℕ) : Set (ideals K) := {I | Ideal.absNorm I = n}
  apply (summable_partition (s := F) (fun I => norm_nonneg _) ?_).2
  · refine ⟨fun n => ?_, ?_⟩
    · let _ := fiberFintype K n
      change Summable fun I : fiber K n => ‖weight K s I.val‖
      exact Summable.of_finite
    · change Summable fun n => ∑' I : fiber K n, ‖weight K s I.val‖
      simp_rw [fiber_norm K hs0]
      exact (series_summable K hs).norm
  · exact fun I => ⟨Ideal.absNorm I, rfl, fun _ h => h.symm⟩

theorem sum_eq_zeta {s : ℂ} (hs : 1 < s.re) : (∑' I, weight K s I) = dedekindZeta K s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h := ((norm_summable K hs).of_norm.hasSum.tsum_fiberwise (fun I : ideals K => Ideal.absNorm I)).tsum_eq
  exact h.symm.trans (tsum_congr fun n => fiber_sum K hs0 n)

noncomputable abbrev primeIdeals := {P : ideals K // Prime P}

noncomputable def sift (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) : ℂ := by
  classical
  exact if ∀ p ∈ S, ¬p.val ∣ I then weight K s I else 0

theorem norm_sift_le (s : ℂ) (S : Finset (primeIdeals K)) (I : ideals K) :
    ‖sift K s S I‖ ≤ ‖weight K s I‖ := by
  classical
  unfold sift
  split <;> simp

theorem sift_mul (s : ℂ) {S : Finset (primeIdeals K)} {p : primeIdeals K} (hp : p ∉ S)
    (I : ideals K) : sift K s S (p.val * I) = weight K s p.val * sift K s S I := by
  classical
  have he : (∀ q ∈ S, ¬q.val ∣ p.val * I) ↔ (∀ q ∈ S, ¬q.val ∣ I) := by
    constructor
    · intro h q hq hI
      exact h q hq (dvd_mul_of_dvd_right hI _)
    · intro h q hq hmul
      rcases q.property.dvd_or_dvd hmul with hqp | hqI
      · have heq : q = p := Subtype.ext (associated_iff_eq.mp (q.property.associated_of_dvd p.property hqp))
        exact hp (heq ▸ hq)
      · exact h q hq hqI
  simp only [sift, he, weight_mul]
  split <;> simp

theorem sift_insert {s : ℂ} (hs : 1 < s.re) (S : Finset (primeIdeals K)) (p : primeIdeals K)
    (hp : p ∉ S) :
    (∑' I, sift K s (insert p S) I) = (1 - weight K s p.val) * (∑' I, sift K s S I) := by
  classical
  let omitted (I : ideals K) := if p.val ∣ I then sift K s S I else 0
  have hS := (norm_summable K hs).of_norm_bounded (norm_sift_le K s S)
  have hO : Summable omitted := (norm_summable K hs).of_norm_bounded fun I => by
    dsimp [omitted]; split
    · exact norm_sift_le K s S I
    · simp
  have hdiff (I : ideals K) : sift K s (insert p S) I = sift K s S I - omitted I := by
    by_cases h : p.val ∣ I <;> simp [sift, omitted, h]
  have hi : Function.Injective (fun I : ideals K => p.val * I) := mul_right_injective₀ p.property.ne_zero
  have hsupp : Function.support omitted ⊆ Set.range (fun I : ideals K => p.val * I) := by
    intro I hI
    by_contra h
    have hn : ¬p.val ∣ I := fun ⟨d, hd⟩ => h ⟨d, hd.symm⟩
    exact hI (if_neg hn)
  have hsum : (∑' I, omitted I) = weight K s p.val * (∑' I, sift K s S I) := by
    rw [← hi.tsum_eq hsupp, ← tsum_mul_left]
    apply tsum_congr
    intro I
    simpa [omitted] using sift_mul K s hp I
  simp_rw [hdiff]
  rw [hS.tsum_sub hO, hsum, sub_mul, one_mul]

theorem sift_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S : Finset (primeIdeals K) => ∑' I, sift K s S I) atTop (𝓝 1) := by
  classical
  let g (I : ideals K) : ℂ := if I = 1 then 1 else 0
  have hg : (∑' I, g I) = 1 := by simp [g]
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence (norm_summable K hs)
  · intro I
    refine (tendsto_congr' ?_).2 (tendsto_const_nhds (x := g I))
    by_cases h1 : I = 1
    · subst I
      exact Filter.Eventually.of_forall fun S => by
        have h : ∀ q ∈ S, ¬(q : primeIdeals K).val ∣ (1 : ideals K) := fun q _ => q.property.not_dvd_one
        change (if ∀ q ∈ S, ¬q.val ∣ (1 : ideals K) then weight K s 1 else 0) = g 1
        rw [if_pos h]
        simp [weight, g]
    · by_cases h0 : I = 0
      · subst I
        have hs' : -s ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hs)
        exact Filter.Eventually.of_forall fun S => by simp [sift, weight, g, zero_cpow hs']
      · have hu : ¬IsUnit I := fun h => h1 (by simpa only [Ideal.one_eq_top] using Ideal.isUnit_iff.mp h)
        obtain ⟨P, hirr, hd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
        let p : primeIdeals K := ⟨P, hirr.prime⟩
        filter_upwards [eventually_finset_mem_atTop p] with S hS
        have hbad : ¬∀ q ∈ S, ¬q.val ∣ I := fun h => (h p hS) hd
        change (if ∀ q ∈ S, ¬q.val ∣ I then weight K s I else 0) = if I = 1 then 1 else 0
        rw [if_neg hbad, if_neg h1]
  · exact Filter.Eventually.of_forall fun S I => norm_sift_le K s S I

theorem dedekindZeta_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  classical
  intro h0
  have hall (S : Finset (primeIdeals K)) : (∑' I, sift K s S I) = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      have hempty : (∑' I, sift K s ∅ I) = dedekindZeta K s := by
        simpa [sift] using sum_eq_zeta K hs
      exact hempty.trans h0
    | @insert p S hp ih =>
      rw [sift_insert K hs S p hp, ih, mul_zero]
  have hlim1 := sift_limit K hs
  have hlim0 : Tendsto (fun S : Finset (primeIdeals K) => ∑' I, sift K s S I) atTop (𝓝 0) := by
    simp only [hall]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

end ReciprocalSift

section RightHalfPlane

open Complex Filter Set NumberField NumberField.InfinitePlace
open scoped NumberField Topology

noncomputable def archFactor (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log (discr K).natAbs / 2 : ℝ)) *
    Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

noncomputable def completedForm (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  s * (s - 1) * archFactor K s * dedekindZeta K s

theorem archFactor_ne_zero (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    archFactor K s ≠ 0 := by
  have hs' : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hC : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) (Gammaℝ_ne_zero_of_re_pos hs')
  exact mul_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)))
    (pow_ne_zero _ hC)

theorem completedForm_differentiableAt (K : Type) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) : DifferentiableAt ℂ (completedForm K) s := by
  have hR {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Gammaℝ w := by
    have hn (n : ℕ) : w / 2 ≠ -(n : ℂ) := by
      intro he
      have hr := congrArg re he
      simp only [div_ofNat_re, neg_re, natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold Gammaℝ
    apply DifferentiableAt.mul
    · apply DifferentiableAt.const_cpow _ (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
      fun_prop
    · exact (differentiableAt_Gamma _ hn).comp w (f := fun z : ℂ => z / 2) (by fun_prop)
  have hC : DifferentiableAt ℂ Gammaℂ s := by
    have hshift : 0 < (s + 1).re := by simp; linarith
    have h := (hR (zero_lt_one.trans hs)).mul
      ((hR hshift).comp s (f := fun z : ℂ => z + 1) (by fun_prop))
    rw [show Gammaℂ = fun w => Gammaℝ w * Gammaℝ (w + 1) from
      funext fun w => (Gammaℝ_mul_Gammaℝ_add_one w).symm]
    exact h
  have hpoly : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.sub_const (1 : ℂ))
  have hexp : DifferentiableAt ℂ
      (fun z : ℂ => Complex.exp (z * (Real.log (discr K).natAbs / 2 : ℝ))) s := by
    fun_prop
  have harch : DifferentiableAt ℂ (archFactor K) s :=
    (hexp.mul ((hR (zero_lt_one.trans hs)).pow _)).mul (hC.pow _)
  exact (hpoly.mul harch).mul (analytic_right K hs).differentiableAt

theorem completedForm_ne_zero (K : Type) [Field K] [NumberField K] {z : ℂ} (hz : 1 < z.re) :
    completedForm K z ≠ 0 := by
  have hz0 : z ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hz)
  have hz1 : z - 1 ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rintro rfl
    norm_num at hz
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hz0 hz1) (archFactor_ne_zero K (zero_lt_one.trans hz)))
    (dedekindZeta_ne_zero K hz)

theorem prove_h2 : OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1.H2 := by
  intro K _ _ F hF hgerm z hz
  change F =ᶠ[𝓝 (2 : ℂ)] completedForm K at hgerm
  let U : Set ℂ := {w : ℂ | 1 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 1 < x.re at hx
    change 1 < y.re at hy
    change 1 < (a • x + b • y).re
    simp only [add_re, smul_re, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      subst hab
      linarith
    · have h1 : a < a * x.re := lt_mul_of_one_lt_right ha' hx
      have h2 : b ≤ b * y.re := le_mul_of_one_le_right hb hy.le
      linarith
  have hFA : AnalyticOnNhd ℂ F U := hF.differentiableOn.analyticOnNhd hopen
  have hGA : AnalyticOnNhd ℂ (completedForm K) U :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (completedForm_differentiableAt K hw).differentiableWithinAt) hopen
  have h2mem : (2 : ℂ) ∈ U := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have heq : EqOn F (completedForm K) U :=
    hFA.eqOn_of_preconnected_of_eventuallyEq hGA hconv.isPreconnected h2mem hgerm
  rw [heq hz]
  exact completedForm_ne_zero K hz

end RightHalfPlane

end OMA.ProofERHR3H2R2H2R1H2

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R3_H2_R2_H2_R1.H2 :=
  OMA.ProofERHR3H2R2H2R1H2.prove_h2
