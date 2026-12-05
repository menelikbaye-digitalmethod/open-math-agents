import OMAStatements.S_mo_356844
import Mathlib

namespace OMA.S_mo_356844

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}

private lemma positiveIntegral_le_norm (h : X → ℝ) :
    positiveIntegral μ h ≤ eLpNorm h 1 μ := by
  rw [positiveIntegral, eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_mono fun x => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma absIntegral_le_norm (h : X → ℝ) :
    absIntegral μ h ≤ eLpNorm h 1 μ := by
  have hp := positiveIntegral_le_norm (μ := μ) h
  have hn : positiveIntegral μ (-h) ≤ eLpNorm h 1 μ := by
    rw [← eLpNorm_neg h]
    exact positiveIntegral_le_norm (-h)
  unfold absIntegral
  split_ifs with ht
  · rcases ht with ht | ht
    · simpa [ht] using hp
    · simpa [ht] using hn
  · obtain ⟨hp', hn'⟩ := not_or.mp ht
    have hp0 := ENNReal.toReal_nonneg (a := positiveIntegral μ h)
    have hn0 := ENNReal.toReal_nonneg (a := positiveIntegral μ (-h))
    by_cases horder : (positiveIntegral μ (-h)).toReal ≤ (positiveIntegral μ h).toReal
    · rw [abs_of_nonneg (sub_nonneg.mpr horder)]
      exact (ENNReal.ofReal_le_ofReal (sub_le_self _ hn0)).trans (by simpa [hp'] using hp)
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge horder)), neg_sub]
      exact (ENNReal.ofReal_le_ofReal (sub_le_self _ hp0)).trans (by simpa [hn'] using hn)

private lemma nonneg_integral {h : X → ℝ} (hh : ∀ x, 0 ≤ h x) :
    DefinedIntegral μ h ∧ absIntegral μ h = eLpNorm h 1 μ := by
  have hn : positiveIntegral μ (-h) = 0 := by
    simp [positiveIntegral, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hh _))]
  have hp : positiveIntegral μ h = eLpNorm h 1 μ := by
    rw [positiveIntegral, eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_congr fun x => (Real.enorm_eq_ofReal (hh x)).symm
  constructor
  · exact Or.inr (by simp [hn])
  · by_cases ht : positiveIntegral μ h = ∞
    · simp [absIntegral, hn, ht, ← hp]
    · simp [absIntegral, hn, ht, ← hp, abs_of_nonneg ENNReal.toReal_nonneg]

private lemma dual_upper (hg : Measurable g) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] : dualSup μ p g ≤ eLpNorm g q μ := by
  refine iSup_le fun f => iSup_le fun _ => iSup_le fun hf => iSup_le fun _ => ?_
  refine (absIntegral_le_norm _).trans ?_
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) (μ := μ)
    hg.aestronglyMeasurable f.measurable.aestronglyMeasurable
  change eLpNorm (fun x => f x * g x) 1 μ ≤ _ at hh
  simpa [hf] using hh

private lemma enorm_inv_toReal {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞) :
    ‖a.toReal⁻¹‖ₑ = a⁻¹ := by
  have ha : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  rw [Real.enorm_eq_ofReal (inv_nonneg.mpr ha.le), ENNReal.ofReal_inv_of_pos ha,
    ENNReal.ofReal_toReal hat]

private lemma dual_lower_test {p : ℝ≥0∞} (hg : Measurable g) (u : SimpleFunc X ℝ)
    (hu : ∀ x, 0 ≤ u x) (hfin : μ (Function.support u) < ∞)
    (hu0 : eLpNorm u p μ ≠ 0) (hut : eLpNorm u p μ ≠ ∞)
    (a : ℝ≥0∞) (ha : eLpNorm u p μ * a ≤ eLpNorm (fun x => u x * |g x|) 1 μ) :
    a ≤ dualSup μ p g := by
  classical
  let k := (eLpNorm u p μ).toReal⁻¹
  have hk : 0 ≤ k := inv_nonneg.mpr ENNReal.toReal_nonneg
  let v := u.map (k * ·)
  let hs : MeasurableSet {x | 0 ≤ g x} := measurableSet_le measurable_const hg
  let f := SimpleFunc.piecewise _ hs v (v.map Neg.neg)
  have hfv (x : X) : f x = if 0 ≤ g x then k * u x else -(k * u x) := by
    simp [f, v, SimpleFunc.piecewise_apply]
  have hnorm : eLpNorm f p μ = 1 := by
    have hv : eLpNorm f p μ = eLpNorm (k • (u : X → ℝ)) p μ := by
      apply eLpNorm_congr_norm_ae
      exact Filter.Eventually.of_forall fun x => by
        rw [hfv]
        split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
    rw [hv, eLpNorm_const_smul, enorm_inv_toReal hu0 hut, ENNReal.inv_mul_cancel hu0 hut]
  have hsupport : μ (Function.support f) < ∞ := by
    refine (measure_mono ?_).trans_lt hfin
    intro x hx hxu
    exact hx (by simp [hfv, show u x = 0 from hxu])
  have hproduct (x : X) : f x * g x = k * (u x * |g x|) := by
    rw [hfv]
    split_ifs with hx
    · rw [abs_of_nonneg hx]; ring
    · rw [abs_of_neg (lt_of_not_ge hx)]; ring
  have hsign := nonneg_integral (μ := μ) (h := fun x => f x * g x) (fun x => by
    rw [hproduct]
    exact mul_nonneg hk (mul_nonneg (hu x) (abs_nonneg _)))
  have hscale : (fun x => f x * g x) = k • (fun x => u x * |g x|) := funext hproduct
  have hscore : a ≤ absIntegral μ (fun x => f x * g x) := by
    rw [hsign.2, hscale, eLpNorm_const_smul, enorm_inv_toReal hu0 hut]
    exact (ENNReal.inv_mul_cancel_left hu0 hut).symm.le.trans (by gcongr)
  exact hscore.trans (le_iSup_of_le f (le_iSup_of_le hsupport
    (le_iSup_of_le hnorm (le_iSup_of_le hsign.1 le_rfl))))


private lemma simple_norm_finite (s : SimpleFunc X ℝ)
    (hfin : μ (Function.support s) < ∞) (p : ℝ≥0∞) : eLpNorm s p μ < ∞ := by
  classical
  let C : ℝ≥0 := s.range.sup (fun c => ‖c‖₊)
  have hC (x : X) : ‖s x‖ ≤ (C : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := fun c : ℝ => ‖c‖₊) (s.mem_range_self x))
  have hbound : eLpNorm s p μ ≤
      eLpNorm ((Function.support s).indicator fun _ => (C : ℝ)) p μ := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ Function.support s
    · simpa [Set.indicator_of_mem hx] using hC x
    · simp [Function.notMem_support.mp hx, hx]
  refine hbound.trans_lt ((eLpNorm_indicator_const_le (s := Function.support s) (C : ℝ) p).trans_lt ?_)
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne)

private lemma simple_indicator_test (hg : Measurable g) {S : Set X}
    (hS : MeasurableSet S) (hS0 : μ S ≠ 0) (hSf : μ S < ∞)
    {p : ℝ≥0∞} (hp : p ≠ 0) (a : ℝ≥0∞)
    (ha : μ S ^ (1 / p.toReal) * a ≤
      eLpNorm (fun x => (S.indicator (fun _ => (1 : ℝ)) x) * |g x|) 1 μ) :
    a ≤ dualSup μ p g := by
  classical
  let u := (SimpleFunc.const X (1 : ℝ)).restrict S
  have hu (x : X) : u x = S.indicator (fun _ => (1 : ℝ)) x :=
    SimpleFunc.restrict_apply (SimpleFunc.const X (1 : ℝ)) hS x
  have hnorm : eLpNorm u p μ = μ S ^ (1 / p.toReal) := by
    rw [funext hu, eLpNorm_indicator_const' hS hS0 hp]
    simp
  have hfin : μ (Function.support u) < ∞ := by
    refine (measure_mono ?_).trans_lt hSf
    intro x hx
    by_contra hn
    exact hx (by simp [hu, hn])
  apply dual_lower_test hg u (fun x => by rw [hu]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _) hfin
  · rw [hnorm]
    exact fun h => (ENNReal.rpow_eq_zero_iff.mp h).elim (fun h => hS0 h.1) (fun h => hSf.ne h.1)
  · exact (simple_norm_finite u hfin p).ne
  · simpa only [hnorm, hu] using ha

private lemma simple_lower (hg : Measurable g) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] (hqt : q ≠ ∞)
    (s : SimpleFunc X ℝ) (hs : ∀ x, 0 ≤ s x) (hsg : ∀ x, s x ≤ |g x|)
    (hfin : μ (Function.support s) < ∞) : eLpNorm s q μ ≤ dualSup μ p g := by
  classical
  by_cases hs0 : eLpNorm s q μ = 0
  · simp [hs0]
  by_cases hq1 : q = 1
  · subst q
    have hp : p = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one p 1).mpr rfl
    subst p
    have hμ : μ (Function.support s) ≠ 0 := by
      intro hn
      apply hs0
      exact (eLpNorm_eq_zero_iff s.measurable.aestronglyMeasurable one_ne_zero).mpr
        (show (s : X → ℝ) =ᵐ[μ] 0 from hn)
    have hms : MeasurableSet (Function.support s) := by
      exact s.measurableSet_support
    apply simple_indicator_test hg hms hμ hfin ENNReal.top_ne_zero
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, one_mul]
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ Function.support s
    · simpa [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hs x)] using hsg x
    · simp [Function.notMem_support.mp hx, hx]
  have hp0 := ENNReal.HolderConjugate.ne_zero p q
  have hpT : p ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).mpr hq1
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp (lt_top_iff_ne_top.mpr hpT)
  have hqR : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞) hqt).mpr hq
  let r := q.toReal - 1
  have hr : 0 < r := sub_pos.mpr hqR
  let u := s.map (fun c => c ^ r)
  have hu (x : X) : u x = s x ^ r := rfl
  have hun (x : X) : 0 ≤ u x := by rw [hu]; exact Real.rpow_nonneg (hs x) _
  have hus : μ (Function.support u) < ∞ := by
    refine (measure_mono ?_).trans_lt hfin
    intro x hx hxs
    exact hx (by rw [hu, show s x = 0 from hxs, Real.zero_rpow hr.ne'])
  have hmul : p * ENNReal.ofReal r = q := by
    have hr' : ENNReal.ofReal r = q - 1 := by
      dsimp [r]
      rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_toReal hqt, ENNReal.ofReal_one]
    have hconj := ENNReal.HolderConjugate.sub_one_mul_inv q p hqt
    calc
      p * ENNReal.ofReal r = ((q - 1) * q⁻¹) * (q * p) := by
        rw [hr', mul_assoc, ← mul_assoc q⁻¹, ENNReal.inv_mul_cancel
          (ENNReal.HolderConjugate.ne_zero q p) hqt, one_mul, mul_comm]
      _ = q := by
        rw [hconj, mul_comm q p, ENNReal.inv_mul_cancel_left hp0 hpT]
  have hpn : eLpNorm u p μ = eLpNorm s q μ ^ r := by
    have he : (u : X → ℝ) = fun x => ‖s x‖ ^ r := by
      funext x
      rw [hu, Real.norm_eq_abs, abs_of_nonneg (hs x)]
    rw [he, eLpNorm_norm_rpow _ hr, hmul]
  have hpS : eLpNorm (fun x => u x * s x) 1 μ = eLpNorm s q μ ^ q.toReal := by
    have he : (fun x => u x * s x) = fun x => ‖s x‖ ^ q.toReal := by
      funext x
      rw [hu, Real.norm_eq_abs, abs_of_nonneg (hs x), ← Real.rpow_add_one' (hs x) (by dsimp [r]; linarith)]
      congr 1
      dsimp [r]
      ring
    rw [he, eLpNorm_norm_rpow _ (by linarith : 0 < q.toReal), one_mul,
      ENNReal.ofReal_toReal hqt]
  apply dual_lower_test hg u hun hus
  · rw [hpn]
    exact fun he => hs0 ((ENNReal.rpow_eq_zero_iff_of_pos hr).mp he)
  · exact (simple_norm_finite u hus p).ne
  · have hsum : r + 1 = q.toReal := by dsimp [r]; ring
    have hpower : eLpNorm s q μ ^ r * eLpNorm s q μ = eLpNorm s q μ ^ q.toReal := by
      simpa only [hsum, ENNReal.rpow_one] using
        (ENNReal.rpow_add_of_nonneg (x := eLpNorm s q μ) r 1 hr.le zero_le_one).symm
    rw [hpn, hpower, ← hpS]
    apply eLpNorm_mono
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hun x) (hs x)),
      abs_of_nonneg (mul_nonneg (hun x) (abs_nonneg (g x)))] using
      (mul_le_mul_of_nonneg_left (hsg x) (hun x))


private lemma dual_lower_finite (hg : Measurable g) (hgs : SigmaFiniteSupport μ g)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hqt : q ≠ ∞) :
    eLpNorm g q μ ≤ dualSup μ p g := by
  classical
  obtain ⟨E, hE, hEm, hcover⟩ := hgs
  let t := fun n => (SimpleFunc.eapprox (fun x => ‖g x‖ₑ) n).restrict (E n)
  let s := fun n => (t n).map ENNReal.toReal
  have hg' : Measurable (fun x => ‖g x‖ₑ) := measurable_enorm.comp hg
  have ht (n : ℕ) (x : X) :
      t n x = (E n).indicator (SimpleFunc.eapprox (fun y => ‖g y‖ₑ) n) x :=
    SimpleFunc.restrict_apply _ (hEm n).1 x
  have hle (n : ℕ) (x : X) : t n x ≤ ‖g x‖ₑ := by
    rw [ht]
    calc
      _ ≤ SimpleFunc.eapprox (fun y => ‖g y‖ₑ) n x := Set.indicator_le_self _ _ x
      _ ≤ ‖g x‖ₑ := by
        rw [← SimpleFunc.iSup_eapprox_apply hg' x]
        exact le_iSup (fun i => SimpleFunc.eapprox (fun y => ‖g y‖ₑ) i x) n
  have hmono : Monotone (fun n : ℕ => (t n : X → ℝ≥0∞)) := by
    intro i j hij x
    change t i x ≤ t j x
    rw [ht, ht]
    by_cases hx : x ∈ E i
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hE hij hx)]
      exact SimpleFunc.monotone_eapprox _ hij x
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hsup (x : X) : (⨆ n, t n x) = ‖g x‖ₑ := by
    apply le_antisymm (iSup_le fun n => hle n x)
    by_cases hx : x ∈ Function.support g
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
      rw [← SimpleFunc.iSup_eapprox_apply hg' x]
      refine iSup_le fun i => le_iSup_of_le (max i j) ?_
      rw [ht, Set.indicator_of_mem (hE (le_max_right i j) hj)]
      exact SimpleFunc.monotone_eapprox _ (le_max_left i j) x
    · simp [Function.notMem_support.mp hx]
  have hreal (n : ℕ) (x : X) : ‖s n x‖ₑ = t n x := by
    change ‖(t n x).toReal‖ₑ = _
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact ((hle n x).trans_lt (by finiteness)).ne
  have hs (n : ℕ) : eLpNorm (s n) q μ ≤ dualSup μ p g := by
    apply simple_lower hg hqt (s n) (fun _ => ENNReal.toReal_nonneg)
    · intro x
      apply (ENNReal.ofReal_le_ofReal_iff (abs_nonneg (g x))).mp
      rw [← Real.enorm_eq_ofReal (show 0 ≤ s n x from ENNReal.toReal_nonneg), hreal,
        ← Real.enorm_eq_ofReal_abs]
      exact hle n x
    · refine (measure_mono ?_).trans_lt (hEm n).2
      intro x hx
      by_contra hn
      apply hx
      change (t n x).toReal = 0
      rw [ht, Set.indicator_of_notMem hn, ENNReal.toReal_zero]
  have hq0 := ENNReal.HolderConjugate.ne_zero q p
  have hqr := ENNReal.toReal_pos hq0 hqt
  let r := q.toReal
  let iso := (ENNReal.strictMono_rpow_of_pos hqr).orderIsoOfSurjective _
    (ENNReal.rpow_left_bijective hqr.ne').2
  have hpowsup (x : X) : (⨆ n, t n x ^ r) = ‖g x‖ₑ ^ r := by
    change (⨆ n, iso (t n x)) = iso ‖g x‖ₑ
    rw [← map_iSup, hsup]
  have hpow : (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) = ⨆ n, ∫⁻ x, t n x ^ r ∂μ := by
    rw [← lintegral_iSup]
    · exact lintegral_congr fun x => (hpowsup x).symm
    · exact fun n => (t n).measurable.pow_const r
    · exact fun i j hij x => ENNReal.rpow_le_rpow (hmono hij x) hqr.le
  rw [eLpNorm_eq_eLpNorm' hq0 hqt]
  apply (ENNReal.rpow_le_rpow_iff hqr).mp
  rw [← lintegral_rpow_enorm_eq_rpow_eLpNorm' hqr, hpow]
  refine iSup_le fun n => ?_
  calc
    _ = ∫⁻ x, ‖s n x‖ₑ ^ r ∂μ := lintegral_congr fun x => by rw [hreal]
    _ = eLpNorm (s n) q μ ^ r := by
      rw [eLpNorm_eq_eLpNorm' hq0 hqt, lintegral_rpow_enorm_eq_rpow_eLpNorm' hqr]
    _ ≤ _ := ENNReal.rpow_le_rpow (hs n) hqr.le

private lemma dual_lower_top (hg : Measurable g) (hgs : SigmaFiniteSupport μ g) :
    eLpNorm g ∞ μ ≤ dualSup μ 1 g := by
  classical
  by_contra! hbad
  obtain ⟨a, ha, hat⟩ := exists_between hbad
  let W := {x | a < ‖g x‖ₑ}
  have hmW : MeasurableSet W := measurableSet_lt measurable_const (measurable_enorm.comp hg)
  have hW0 : μ W ≠ 0 := by
    intro hn
    have hbound : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ a := ae_iff.mpr (by simpa [W, not_le] using hn)
    rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm] at hat
    exact hat.not_ge (essSup_le_of_ae_le a hbound)
  obtain ⟨E, _, hEm, hcover⟩ := hgs
  have hWE : W ⊆ ⋃ n, W ∩ E n := by
    intro x hx
    have hxs : x ∈ Function.support g := by
      intro hn
      exact (show ¬ a < ‖g x‖ₑ by simp [hn]) hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hxs)
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  obtain ⟨n, hn⟩ : ∃ n, μ (W ∩ E n) ≠ 0 := by
    by_contra! hn
    exact hW0 (measure_mono_null hWE (measure_iUnion_null_iff.mpr hn))
  let S := W ∩ E n
  have hS : MeasurableSet S := hmW.inter (hEm n).1
  have hSf : μ S < ∞ := (measure_mono inter_subset_right).trans_lt (hEm n).2
  apply ha.not_ge
  apply simple_indicator_test hg hS hn hSf one_ne_zero
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
  rw [mul_comm, ← lintegral_indicator_const hS, eLpNorm_one_eq_lintegral_enorm]
  apply lintegral_mono
  intro x
  change S.indicator (fun _ => a) x ≤ ‖(S.indicator (fun _ => (1 : ℝ)) x) * |g x|‖ₑ
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul, Real.enorm_eq_ofReal (abs_nonneg _),
      ← Real.enorm_eq_ofReal_abs]
    exact (show a < ‖g x‖ₑ from hx.1).le
  · simp [hx]

end OMA.S_mo_356844

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_356844.main := by
  classical
  intro X _ μ g hg hgs p q hpq
  have : ENNReal.HolderConjugate p q := hpq
  have hle : eLpNorm g q μ ≤ OMA.S_mo_356844.dualSup μ p g := by
    by_cases ht : q = ∞
    · subst q
      have hp : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
      subst p
      exact OMA.S_mo_356844.dual_lower_top hg hgs
    · exact OMA.S_mo_356844.dual_lower_finite hg hgs ht
  have he := le_antisymm hle (OMA.S_mo_356844.dual_upper hg)
  refine ⟨he, ?_⟩
  intro ht
  by_contra! hn
  have h0 : OMA.S_mo_356844.dualSup μ p g ≤ 0 := by
    refine iSup_le fun f => iSup_le fun hS => iSup_le fun hN => iSup_le fun hD => ?_
    exact (hn f hS hN hD).elim
  rw [← he, ht] at h0
  exact ENNReal.top_ne_zero (le_antisymm h0 bot_le)
