import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! # Moving local reference bound for shifted prime cutoffs -/

-- Credit: @carterleffen
section
open Finset Real
open scoped Classical
namespace PrimeTailWindow
noncomputable def primes (z w : ℝ) := (Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime


noncomputable def ratio (z w : ℝ) := log z/log w
noncomputable def gap (w : ℝ) (Y : ℕ) (s : Finset ℕ) :=
  log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
noncomputable def family (z w : ℝ) (Y : ℕ) : Finset (Finset ℕ) :=
  let e (p : ℕ) := log p/log w
  (primes z w).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
    Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
noncomputable def coefficient (s : Finset ℕ) := |(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))|

end PrimeTailWindow
end
section
open Finset Real
open scoped Classical
namespace SprintAudit
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
noncomputable def logTest (w Y : ℝ) (s : Finset ℕ) := ∀ p ∈ s,
    let A := s.filter (p ≤ ·)
    let D := ∏ q ∈ A, (q:ℝ)
    Even A.card → max (2*primeExponent w p) (primeExponent w p+2) ≤ Real.log (Y/D) / Real.log w + 2 - 1/100

theorem cast_suffix (s : Finset ℕ) (p : ℕ) :
    (s.filter (fun q : ℝ => (p:ℝ) ≤ q)) =
      (s.filter (p ≤ ·)).image (fun n : ℕ => (n:ℝ)) := by
  change ((s.sup fun n => ({(n:ℝ)} : Finset ℝ)).filter (fun q => (p:ℝ) ≤ q)) = _
  rw [Finset.sup_eq_biUnion,Finset.biUnion_singleton,Finset.filter_image]
  simp

theorem logTest_real_suffix (w Y : ℝ) (s : Finset ℕ) :
    logTest w Y s ↔
      ∀ p ∈ s, let t : Finset ℝ := s.filter fun q => (p:ℝ) ≤ q
        Even t.card → max (2*primeExponent w p) (primeExponent w p+2) ≤
          Real.log (Y/(∏ q ∈ t,q))/Real.log w+2-1/100 := by
  unfold logTest
  have hinj : Function.Injective (fun n : ℕ => (n:ℝ)) := Nat.cast_injective
  simp only [cast_suffix, Finset.card_image_of_injective _ hinj, Finset.prod_image hinj.injOn]


end SprintAudit
end
section
-- Adapted from the Jacobsthal formalization in openai/math at adc7f124.
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop :=
  (if leftClosed then a ≤ t else a < t) ∧ (if rightClosed then t ≤ b else t < b)
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w

noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (primeExponent w p) then (p : ℝ)⁻¹ else 0

lemma exponent_le_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t := by
  rw [div_le_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure

namespace OAI

namespace Erdos970

section

open Set MeasureTheory
namespace ErdosMonotoneQuadrature

theorem bounded_orderConnected_interval {S : Set ℝ} {u v : ℝ}
    (hS : S.OrdConnected) (hne : S.Nonempty) (hsub : S ⊆ Icc u v) :
    ∃ a b : ℝ, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧
      (S = Icc a b ∨ S = Ico a b ∨ S = Ioc a b ∨ S = Ioo a b) := by
  have hb : BddBelow S := ⟨u,fun x hx => (hsub hx).1⟩
  have ha : BddAbove S := ⟨v,fun x hx => (hsub hx).2⟩
  have hu : u ≤ sInf S := le_csInf hne (fun x hx => (hsub hx).1)
  have hv : sSup S ≤ v := csSup_le hne (fun x hx => (hsub hx).2)
  obtain ⟨x,hx⟩ := hne
  have hab : sInf S ≤ sSup S := (csInf_le hb hx).trans (le_csSup ha hx)
  have hc : IsConnected S := ⟨⟨x,hx⟩,hS.isPreconnected⟩
  have hi := mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
    (hc.Ioo_csInf_csSup_subset hb ha) (subset_Icc_csInf_csSup hb ha)
  exact ⟨sInf S,sSup S,hu,hab,hv,hi⟩

theorem orderConnected_measure_discrepancy (μ ν : Measure ℝ) (u v E : ℝ)
    (hE : 0 ≤ E)
    (hinterval : ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ v →
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E ∧
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E ∧
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E ∧
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {S : Set ℝ} (hS : S.OrdConnected) (hsub : S ⊆ Icc u v) :
    |μ.real S-ν.real S| ≤ E := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hE
  obtain ⟨a,b,hu,hab,hv,he⟩ := bounded_orderConnected_interval hS hne hsub
  obtain ⟨hcc,hco,hoc,hoo⟩ := hinterval a b hu hab hv
  rcases he with rfl | rfl | rfl | rfl
  · exact hcc
  · exact hco
  · exact hoc
  · exact hoo

end ErdosMonotoneQuadrature

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

variable {α : Type*} [MeasurableSpace α]


end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem integrable_layercake_discrepancy
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (K E : ℝ) (hK : 0 ≤ K)
    (hfm : Integrable f μ) (hfn : Integrable f ν)
    (hloμ : 0 ≤ᵐ[μ] f) (hloν : 0 ≤ᵐ[ν] f)
    (hhiμ : f ≤ᵐ[μ] (fun _ => K)) (hhiν : f ≤ᵐ[ν] (fun _ => K))
    (hd : ∀ t ∈ Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ E) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ E*K := by
  have hm : Antitone (fun t : ℝ => μ.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have hn : Antitone (fun t : ℝ => ν.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have him : IntegrableOn (fun t : ℝ => μ.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hm.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hin : IntegrableOn (fun t : ℝ => ν.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hn.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hfm.integral_eq_integral_Ioc_meas_le hloμ hhiμ,
    hfn.integral_eq_integral_Ioc_meas_le hloν hhiν, ← integral_sub him hin]
  calc
    _ ≤ ∫ t in Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioc 0 K, E := integral_mono_ae (him.sub hin).abs (integrable_const E)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => hd t ht))
    _ = E*K := by simp [Real.volume_real_Ioc,max_eq_left hK,mul_comm]

theorem monotone_level_orderConnected {f : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hf : MonotoneOn f J ∨ AntitoneOn f J) (t : ℝ) :
    ({x | t ≤ f x} ∩ J).OrdConnected := by
  constructor
  intro x hx y hy z hz
  have hzJ : z ∈ J := hJ.out hx.2 hy.2 hz
  refine ⟨?_,hzJ⟩
  rcases hf with hm | ha
  · exact hx.1.trans (hm hx.2 hzJ hz.1)
  · exact hy.1.trans (ha hzJ hy.2 hz.2)

theorem nonnegative_monotone_integral_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v K E : ℝ) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Icc u v) ∨ AntitoneOn f (Icc u v))
    (hlo : ∀ x ∈ Icc u v, 0 ≤ f x) (hhi : ∀ x ∈ Icc u v, f x ≤ K)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, f x ∂μ) - ∫ x in J, f x ∂ν| ≤ E*K := by
  have hfm : IntegrableOn f (Icc u v) μ := by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hfn : IntegrableOn f (Icc u v) ν := by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hflocal : MonotoneOn f J ∨ AntitoneOn f J := hf.elim
    (fun hm => Or.inl (hm.mono hsub)) (fun ha => Or.inr (ha.mono hsub))
  apply integrable_layercake_discrepancy (μ.restrict J) (ν.restrict J) f K E hK
    (hfm.mono_set hsub) (hfn.mono_set hsub)
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hlo x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hlo x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hhi x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hhi x (hsub hx))
  · intro t _ht
    rw [measureReal_restrict_apply' hJ.measurableSet,measureReal_restrict_apply' hJ.measurableSet]
    exact hd _ (monotone_level_orderConnected hJ hflocal t) (fun x hx => hsub hx.2)

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

noncomputable def reciprocalWeight (u x : ℝ) : ℝ := (max u x)⁻¹

theorem reciprocalWeight_pos {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 < reciprocalWeight u x := inv_pos.mpr (hu.trans_le (le_max_left _ _))

theorem reciprocalWeight_le {u : ℝ} (hu : 0 < u) (x : ℝ) :
    reciprocalWeight u x ≤ u⁻¹ := inv_anti₀ hu (le_max_left _ _)

theorem reciprocalWeight_continuous {u : ℝ} (hu : 0 < u) :
    Continuous (reciprocalWeight u) :=
  (continuous_const.max continuous_id).inv₀ (fun x => ne_of_gt (hu.trans_le (le_max_left u x)))

theorem reciprocalWeight_antitone {u : ℝ} (hu : 0 < u) :
    Antitone (reciprocalWeight u) := by
  intro x y hxy
  exact inv_anti₀ (hu.trans_le (le_max_left u x)) (max_le_max_left u hxy)

theorem reciprocalWeight_eq {u x : ℝ} (hx : u ≤ x) : reciprocalWeight u x=x⁻¹ := by
  simp only [reciprocalWeight,max_eq_right hx]

noncomputable def reciprocalMeasure (μ : Measure ℝ) (u : ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (reciprocalWeight u x))

theorem reciprocalMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) :
    IsFiniteMeasure (reciprocalMeasure μ u) := by
  have h : Integrable (reciprocalWeight u) μ :=
    Integrable.of_bound (reciprocalWeight_continuous hu).measurable.aestronglyMeasurable u⁻¹
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs,abs_of_pos (reciprocalWeight_pos hu x)] using reciprocalWeight_le hu x)
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral

theorem reciprocalMeasure_integral (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    (g : ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J, g x ∂reciprocalMeasure μ u) = ∫ x in J, reciprocalWeight u x*g x ∂μ := by
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ:=μ) ((reciprocalWeight_continuous hu).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g hJ
  simpa only [reciprocalMeasure,ENNReal.toReal_ofReal (reciprocalWeight_pos hu _).le,smul_eq_mul] using h

theorem reciprocalMeasure_real (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    (reciprocalMeasure μ u).real J = ∫ x in J, reciprocalWeight u x ∂μ := by
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] using
    reciprocalMeasure_integral μ hu (fun _ => (1:ℝ)) hJ

theorem reciprocalMeasure_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v E : ℝ) (hu : 0 < u)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(reciprocalMeasure μ u).real J-(reciprocalMeasure ν u).real J| ≤ E*u⁻¹ := by
  rw [reciprocalMeasure_real μ hu hJ.measurableSet,reciprocalMeasure_real ν hu hJ.measurableSet]
  exact nonnegative_monotone_integral_discrepancy μ ν u v u⁻¹ E (inv_nonneg.mpr hu.le)
    (reciprocalWeight u) (Or.inr ((reciprocalWeight_antitone hu).antitoneOn _))
    (fun x _ => (reciprocalWeight_pos hu x).le) (fun x _ => reciprocalWeight_le hu x) hd hJ hsub

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem signed_monotone_integral_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hD : 0 ≤ D) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v))
    (hbound : ∀ x ∈ Icc u v, |g x| ≤ D)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, g x ∂μ) - ∫ x in J, g x ∂ν| ≤ 3*E*D := by
  have hgm : IntegrableOn g J μ := by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set hsub
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hgn : IntegrableOn g J ν := by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set hsub
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hshift : MonotoneOn (fun x => g x+D) (Icc u v) ∨
      AntitoneOn (fun x => g x+D) (Icc u v) := by
    rcases hg with hm | ha
    · exact Or.inl (fun x hx y hy hxy => by dsimp; linarith [hm hx hy hxy])
    · exact Or.inr (fun x hx y hy hxy => by dsimp; linarith [ha hx hy hxy])
  have hpos : ∀ x ∈ Icc u v, 0 ≤ g x+D := by
    intro x hx
    have h := (abs_le.mp (hbound x hx)).1
    linarith
  have hhi : ∀ x ∈ Icc u v, g x+D ≤ 2*D := by
    intro x hx
    have h := (abs_le.mp (hbound x hx)).2
    linarith
  have h := nonnegative_monotone_integral_discrepancy μ ν u v (2*D) E
    (by positivity) (fun x => g x+D) hshift hpos hhi hd hJ hsub
  have heq : (∫ x in J, g x ∂μ) - ∫ x in J, g x ∂ν =
      ((∫ x in J, g x+D ∂μ) - ∫ x in J, g x+D ∂ν) - D*(μ.real J-ν.real J) := by
    rw [integral_add hgm (integrable_const D),integral_add hgn (integrable_const D)]
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J, g x+D ∂μ) - ∫ x in J, g x+D ∂ν| + |D*(μ.real J-ν.real J)| :=
      abs_sub _ _
    _ ≤ E*(2*D) + D*E := add_le_add h (by
      rw [abs_mul,abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_left (hd J hJ hsub) hD)
    _ = 3*E*D := by ring

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem weighted_monotone_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hu : 0 < u) (hD : 0 ≤ D) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v))
    (hbound : ∀ x ∈ Icc u v, |g x| ≤ D)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, g x/x ∂μ) - ∫ x in J, g x/x ∂ν| ≤ 3*E*D/u := by
  let := reciprocalMeasure_finite μ hu
  let := reciprocalMeasure_finite ν hu
  have h := signed_monotone_integral_discrepancy (reciprocalMeasure μ u)
    (reciprocalMeasure ν u) u v D (E*u⁻¹) hD g hg hbound
    (fun S hS hs => reciprocalMeasure_discrepancy μ ν u v E hu hd hS hs) hJ hsub
  have hm : (∫ x in J, g x ∂reciprocalMeasure μ u) = ∫ x in J, g x/x ∂μ := by
    rw [reciprocalMeasure_integral μ hu g hJ.measurableSet]
    apply setIntegral_congr_fun hJ.measurableSet
    intro x hx
    dsimp only
    rw [reciprocalWeight_eq (hsub hx).1]
    simp only [div_eq_mul_inv,mul_comm]
  have hn : (∫ x in J, g x ∂reciprocalMeasure ν u) = ∫ x in J, g x/x ∂ν := by
    rw [reciprocalMeasure_integral ν hu g hJ.measurableSet]
    apply setIntegral_congr_fun hJ.measurableSet
    intro x hx
    dsimp only
    rw [reciprocalWeight_eq (hsub hx).1]
    simp only [div_eq_mul_inv,mul_comm]
  rw [hm,hn] at h
  convert! h using 1
  ring

theorem weighted_from_all_endpoint_intervals
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hu : 0 < u) (hD : 0 ≤ D) (hE : 0 ≤ E) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v))
    (hbound : ∀ x ∈ Icc u v, |g x| ≤ D)
    (hinterval : ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ v →
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E ∧
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E ∧
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E ∧
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, g x/x ∂μ) - ∫ x in J, g x/x ∂ν| ≤ 3*E*D/u :=
  weighted_monotone_discrepancy μ ν u v D E hu hD g hg hbound
    (fun _ hS hs => orderConnected_measure_discrepancy μ ν u v E hE hinterval hS hs) hJ hsub

end ErdosMonotoneQuadrature

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.HarmonicReferenceMeasure

open _root_.MeasureTheory _root_.Set
open ErdosMonotoneQuadrature ErdosPrimeInputs.PrimeEndpoints

noncomputable def referenceMeasure (u v : ℝ) : Measure ℝ :=
  reciprocalMeasure (volume.restrict (Icc u v)) u

theorem referenceMeasure_finite {u v : ℝ} (hu : 0 < u) : IsFiniteMeasure (referenceMeasure u v) :=
  reciprocalMeasure_finite _ hu

theorem referenceMeasure_real {u v : ℝ} (hu : 0 < u) {J : Set ℝ}
    (hJ : MeasurableSet J) (hsub : J ⊆ Icc u v) :
    (referenceMeasure u v).real J=∫ x in J,(1:ℝ)/x := by
  rw [referenceMeasure,reciprocalMeasure_real _ hu hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun hJ
  intro x hx
  rw [reciprocalWeight_eq (hsub hx).1,one_div]

theorem referenceMeasure_weightedIntegral {u v : ℝ} (hu : 0 < u) (g : ℝ → ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (hsub : J ⊆ Icc u v) :
    (∫ x in J,g x/x ∂referenceMeasure u v)=∫ x in J,g x/x^2 := by
  rw [referenceMeasure,reciprocalMeasure_integral _ hu _ hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun hJ
  intro x hx
  dsimp only
  rw [reciprocalWeight_eq (hsub hx).1]
  simp only [div_eq_mul_inv,pow_two,mul_inv_rev]
  ring

theorem intervalGuard_subset {u v a b : ℝ} (hua : u ≤ a) (hbv : b ≤ v) (lc rc : Bool) :
    {x | intervalGuard lc rc a b x} ⊆ Icc u v := by
  intro x hx
  have ha : a ≤ x := by cases lc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.1]
  have hb : x ≤ b := by cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.2]
  exact ⟨hua.trans ha,hb.trans hbv⟩

theorem intervalGuard_measurable (lc rc : Bool) (a b : ℝ) : MeasurableSet {x | intervalGuard lc rc a b x} := by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability

theorem referenceMeasure_interval {u v a b : ℝ} (hu : 0 < u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (lc rc : Bool) :
    (referenceMeasure u v).real {x | intervalGuard lc rc a b x}=Real.log b-Real.log a := by
  rw [referenceMeasure_real hu (intervalGuard_measurable lc rc a b) (intervalGuard_subset hua hbv lc rc)]
  have ha : 0 < a := hu.trans_le hua
  have hb : 0 < b := ha.trans_le hab
  have hbase : (∫ x in Ioc a b,(1:ℝ)/x)=Real.log b-Real.log a := by
    rw [← intervalIntegral.integral_of_le hab,integral_one_div_of_pos ha hb,Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  cases lc <;> cases rc
  · change (∫ x in Ioo a b,(1:ℝ)/x)=_
    rw [← integral_Ioc_eq_integral_Ioo]
    exact hbase
  · exact hbase
  · change (∫ x in Ico a b,(1:ℝ)/x)=_
    rw [integral_Ico_eq_integral_Ioc]
    exact hbase
  · change (∫ x in Icc a b,(1:ℝ)/x)=_
    rw [integral_Icc_eq_integral_Ioc]
    exact hbase

end NumberTheoryLean.HarmonicReferenceMeasure

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.HarmonicPrimeAtomicMeasure

open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints

noncomputable def primeAtom (w : ℝ) (p : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((p:ℝ)⁻¹) • Measure.dirac (primeExponent w p)

noncomputable def primeMeasure (w V : ℝ) : Measure ℝ :=
  ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,primeAtom w p

instance primeAtom_finite (w : ℝ) (p : ℕ) : IsFiniteMeasure (primeAtom w p) := by
  constructor
  simp [primeAtom,Measure.smul_apply]

instance primeMeasure_finite (w V : ℝ) : IsFiniteMeasure (primeMeasure w V) := by
  unfold primeMeasure
  infer_instance

theorem integrable_primeAtom (w : ℝ) (p : ℕ) (F : ℝ → ℝ) : Integrable F (primeAtom w p) := by
  unfold primeAtom
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem primeMeasure_integral (w V : ℝ) (F : ℝ → ℝ) :
    (∫ x,F x ∂primeMeasure w V)=∑ p ∈ Nat.primesLE ⌊w^V⌋₊,(p:ℝ)⁻¹*F (primeExponent w p) := by
  unfold primeMeasure
  rw [integral_finsetSum_measure (fun p _ => integrable_primeAtom w p F)]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [primeAtom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem primeMeasure_setIntegral (w V : ℝ) (F : ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J,F x ∂primeMeasure w V)=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F (primeExponent w p) else 0 := by
  rw [← integral_indicator hJ,primeMeasure_integral]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hp : primeExponent w p ∈ J <;> simp [hp]

theorem primeMeasure_real (w V : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (primeMeasure w V).real J=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹ else 0 := by
  have h := primeMeasure_setIntegral w V (fun _ => (1:ℝ)) hJ
  simpa only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_one] using h

theorem intervalGuard_measurable (lc rc : Bool) (a b : ℝ) :
    MeasurableSet {x | intervalGuard lc rc a b x} := by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability

theorem primeMeasure_interval {w a b V : ℝ} (hw : 1 < w) (hbV : b ≤ V) (lc rc : Bool) :
    (primeMeasure w V).real {x | intervalGuard lc rc a b x}=harmonicMass w lc rc a b := by
  rw [primeMeasure_real w V (intervalGuard_measurable lc rc a b),harmonicMass]
  have hw0 : 0 < w := by linarith
  have hpow : w^b ≤ w^V := Real.rpow_le_rpow_of_exponent_le hw.le hbV
  have hsub : Nat.primesLE ⌊w^b⌋₊ ⊆ Nat.primesLE ⌊w^V⌋₊ := by
    intro p hp
    obtain ⟨hpB,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpB.trans (Nat.floor_mono hpow),hprime⟩
  symm
  apply Finset.sum_subset hsub
  intro p hpV hpB
  have hprime := (Nat.mem_primesLE.mp hpV).2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hnot : ¬intervalGuard lc rc a b (primeExponent w p) := by
    intro hguard
    have hxp : primeExponent w p ≤ b := by
      have hh := hguard.2
      cases rc with
      | false => exact hh.le
      | true => exact hh
    have hpx := (exponent_le_iff hw hp0).mp hxp
    exact hpB (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 b).le).mpr hpx,hprime⟩)
  exact if_neg hnot

end NumberTheoryLean.HarmonicPrimeAtomicMeasure

end

section

open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure


end ErdosContinuousBoundary

end

section

namespace NumberTheoryLean.ActualPrimeQuadrature

open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open HarmonicPrimeAtomicMeasure HarmonicReferenceMeasure

theorem actual_interval_discrepancy
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ u v : ℝ,2 ≤ u → u ≤ v → ∀ a b : ℝ,u ≤ a → a ≤ b → b ≤ v →
      ∀ lc rc : Bool,
        |(primeMeasure w v).real {x | intervalGuard lc rc a b x}-
          (referenceMeasure u v).real {x | intervalGuard lc rc a b x}| ≤
          C*Real.exp (-c*Real.sqrt (u*Real.log w)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw u v hu _huv a b hua hab hbv lc rc
  have hw1 : 1 < w := hw₀.trans_le hw
  have hu0 : 0 < u := by linarith
  rw [primeMeasure_interval hw1 hbv,referenceMeasure_interval hu0 hua hab hbv]
  have hh := h w hw a b (by linarith) hab lc rc
  have hm : Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ Real.exp (-c*Real.sqrt (u*Real.log w)) := by
    apply Real.exp_le_exp.mpr
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hua (Real.log_pos hw1).le)
    nlinarith
  exact hh.trans (mul_le_mul_of_nonneg_left hm hC.le)

theorem actual_weighted_prime_quadrature
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ u v : ℝ,2 ≤ u → u ≤ v → ∀ D : ℝ,0 ≤ D → ∀ g : ℝ → ℝ,
      (MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v)) →
      (∀ x ∈ Icc u v,|g x| ≤ D) → ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc u v →
        |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊,if primeExponent w p ∈ J then
            (p:ℝ)⁻¹*g (primeExponent w p)/primeExponent w p else 0)-
          ∫ x in J,g x/x^2| ≤ (C*D/u)*Real.exp (-c*Real.sqrt (u*Real.log w)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := actual_interval_discrepancy hprime
  refine ⟨c,3*C,w₀,hc,by positivity,hw₀,?_⟩
  intro w hw u v hu huv D hD g hg hbound J hJ hsub
  have hu0 : 0 < u := by linarith
  let := referenceMeasure_finite (v:=v) hu0
  let E := C*Real.exp (-c*Real.sqrt (u*Real.log w))
  have hinter : ∀ a b : ℝ,u ≤ a → a ≤ b → b ≤ v →
      |(primeMeasure w v).real (Icc a b)-(referenceMeasure u v).real (Icc a b)| ≤ E ∧
      |(primeMeasure w v).real (Ico a b)-(referenceMeasure u v).real (Ico a b)| ≤ E ∧
      |(primeMeasure w v).real (Ioc a b)-(referenceMeasure u v).real (Ioc a b)| ≤ E ∧
      |(primeMeasure w v).real (Ioo a b)-(referenceMeasure u v).real (Ioo a b)| ≤ E := by
    intro a b hua hab hbv
    have hh := h w hw u v hu huv a b hua hab hbv
    exact ⟨hh true true,hh true false,hh false true,hh false false⟩
  have hq := weighted_from_all_endpoint_intervals (primeMeasure w v) (referenceMeasure u v)
    u v D E hu0 hD (by dsimp [E]; positivity) g hg hbound hinter hJ hsub
  rw [primeMeasure_setIntegral w v _ hJ.measurableSet,
    referenceMeasure_weightedIntegral hu0 g hJ.measurableSet hsub] at hq
  calc
    _ ≤ 3*E*D/u := by simpa only [mul_div_assoc] using hq
    _ = _ := by dsimp [E]; ring

end NumberTheoryLean.ActualPrimeQuadrature

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.PairedDeficitPositivity

open Filter Set
open scoped Topology

theorem mass_lower_bound {b : ℝ → ℝ} {l u m : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn b (Icc l u)) (hbl : m ≤ b l)
    (hd : ∀ t ∈ Ioo l u, ∃ v, HasDerivAt (fun s => s * b s) v t ∧ m ≤ v) :
    m ≤ b u := by
  have hcM : ContinuousOn (fun s => s * b s) (Icc l u) := continuousOn_id.mul hc
  have hdM : DifferentiableOn ℝ (fun s => s * b s) (interior (Icc l u)) := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, _⟩ := hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have hder : ∀ t ∈ interior (Icc l u), m ≤ deriv (fun s => s * b s) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, hm⟩ := hd t ht
    simpa only [hv.deriv] using hm
  have h := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM hder
    l ⟨le_rfl, hlu⟩ u ⟨hlu, le_rfl⟩ hlu
  have hbase : l * m ≤ l * b l := mul_le_mul_of_nonneg_left hbl hl.le
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  nlinarith

theorem feedback_lower_bound_upto {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    (n : ℕ) : ∀ s ∈ Icc r (r + 1 + n), m ≤ b s := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    intro s hs
    by_cases hsn : s ≤ r + 1 + n
    · exact ih s ⟨hs.1, hsn⟩
    · have hbase : r + 1 + n < s := lt_of_not_ge hsn
      apply mass_lower_bound (l := r + 1 + n) (by positivity) hbase.le
      · exact hc.mono (fun t ht => by change r ≤ t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩
      · intro t ht
        obtain ⟨v, hv, hvb⟩ := hd t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
        refine ⟨v, hv, le_trans (ih (t - 1) ⟨?_, ?_⟩) hvb⟩
        · linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
        · push_cast at hs
          linarith [ht.2, hs.2]

theorem feedback_lower_bound {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    {s : ℝ} (hs : r ≤ s) : m ≤ b s := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s - r - 1)
  exact feedback_lower_bound_upto hr hc hi hd n s ⟨hs, by linarith⟩

theorem feedback_not_tendsto_zero {b d : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r)) (hz : b r = 0)
    (hi : ∀ s ∈ Ioc r (r + 1), 0 < b s)
    (hp : ∀ s, r < s → 0 < d s)
    (hd : ∀ s, r + 1 < s →
      HasDerivAt (fun t => t * b t) (b (s - 1) + d (s - 1)) s) :
    ¬ Tendsto b atTop (𝓝 0) := by
  have hder : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v := by
    intro s hs
    exact ⟨_, hd s hs, by linarith [hp (s - 1) (by linarith)]⟩
  have hn : ∀ s, r ≤ s → 0 ≤ b s := by
    apply fun s hs => feedback_lower_bound hr hc ?_ hder hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hz]
    · exact (hi s ⟨h, hs.2⟩).le
  have hpos : ∀ s ∈ Icc (r + 1) (r + 2), 0 < b s := by
    intro s hs
    have hmono : StrictMonoOn (fun t => t * b t) (Icc (r + 1) s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have hmass : (r + 1) * b (r + 1) ≤ s * b s :=
      hmono.monotoneOn ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hfirst : 0 < b (r + 1) := hi _ ⟨by linarith, le_rfl⟩
    have hstart : 0 < (r + 1) * b (r + 1) := mul_pos (by linarith) hfirst
    have hspos : 0 < s := by linarith [hs.1]
    nlinarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])) hpos
  have htail : ∀ s, r + 1 ≤ s → m ≤ b s := by
    intro s hs
    apply feedback_lower_bound (r := r + 1) (by linarith)
      (hc.mono (by intro t ht; change r ≤ t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc, one_add_one_eq_two] using hmin
    · intro t ht
      exact hder t (by linarith)
  intro hlim
  have hevent : ∀ᶠ s in atTop, b s < m := (tendsto_order.mp hlim).2 m hm
  obtain ⟨s, hs, hsm⟩ := (hevent.and (eventually_ge_atTop (r + 1))).exists
  exact (not_lt_of_ge (htail s hsm)) hs

theorem first_zero_of_nonpos {z : ℝ → ℝ} (hc : ContinuousOn z (Ici 1))
    (hi : ∀ s ∈ Icc 1 2, 0 < z s) {S : ℝ} (hS : 1 ≤ S) (hzS : z S ≤ 0) :
    ∃ r, 2 < r ∧ z r = 0 ∧ ∀ s ∈ Ico 1 r, 0 < z s := by
  have h2 : 0 < z 2 := hi _ ⟨by norm_num, le_rfl⟩
  have hS2 : 2 < S := by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS, le_of_not_gt h⟩)
  let Z : Set ℝ := Icc 2 S ∩ z ⁻¹' {0}
  have hcont : ContinuousOn z (Icc 2 S) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' hS2.le hcont ⟨hzS, h2.le⟩
  have hne : Z.Nonempty := ⟨t, ht, hzt⟩
  obtain ⟨r, hr⟩ := hcompact.exists_isLeast hne
  have hr2 : 2 ≤ r := hr.1.1.1
  have hrS : r ≤ S := hr.1.1.2
  have hzr : z r = 0 := hr.1.2
  have hr2' : 2 < r := lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r, hr2', hzr, ?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hi s ⟨hs.1, hs2⟩
  · by_contra h
    have hz : z s ≤ 0 := le_of_not_gt h
    have hcs : ContinuousOn z (Icc 2 s) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
    obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz, h2.le⟩
    have htr : r ≤ t := hr.2 ⟨⟨ht.1, by linarith [ht.2, hs.2]⟩, hzt⟩
    linarith [ht.2, hs.2]

theorem no_first_zero {a c : ℝ → ℝ} {r : ℝ} (hr : 2 < r)
    (ha : ContinuousOn a (Ici 1)) (har : a r = 0)
    (hcprev : ∀ s ∈ Ico 1 r, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hd : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hlim : Tendsto a atTop (𝓝 0)) : False := by
  let b : ℝ → ℝ := fun s => -a s
  have hbc : ContinuousOn b (Ici r) := ha.neg.mono (by intro t ht; change 1 ≤ t; exact le_trans (by linarith) ht)
  have hbder : ∀ s, 2 < s → HasDerivAt (fun t => t * b t) (c (s - 1)) s := by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi : ∀ s ∈ Ioc r (r + 1), 0 < b s := by
    intro s hs
    have hm : StrictMonoOn (fun t => t * b t) (Icc r s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht => ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hbder t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have hmass := hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    have hbr : b r = 0 := by simp [b, har]
    change r * b r < s * b s at hmass
    rw [hbr, mul_zero] at hmass
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1] : 0 < s)).mp hmass
  apply feedback_not_tendsto_zero (d := fun s => a s + c s) (by linarith) hbc
    (by simp [b, har]) hbi (fun s hs => hsum s (by linarith)) ?_
  · simpa only [b, neg_zero] using hlim.neg
  · intro s hs
    convert! hbder s (by linarith) using 1
    dsimp [b]
    ring

theorem paired_pos {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Ici 1)) (hc : ContinuousOn c (Ici 1))
    (hai : ∀ s ∈ Icc 1 2, 0 < a s) (hci : ∀ s ∈ Icc 1 2, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hda : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hdc : ∀ s, 2 < s → HasDerivAt (fun t => t * c t) (-a (s - 1)) s)
    (hla : Tendsto a atTop (𝓝 0)) (hlc : Tendsto c atTop (𝓝 0)) :
    ∀ s, 1 ≤ s → 0 < a s ∧ 0 < c s := by
  intro S hS
  by_contra h
  have hbad : min (a S) (c S) ≤ 0 := by
    exact le_of_not_gt (fun hpos => h (lt_min_iff.mp hpos))
  obtain ⟨r, hr, hzero, hpre⟩ := first_zero_of_nonpos (ha.inf hc)
    (fun s hs => lt_min (hai s hs) (hci s hs)) hS hbad
  by_cases harc : a r ≤ c r
  · have har : a r = 0 := by simpa only [min_eq_left harc] using hzero
    exact no_first_zero hr ha har (fun s hs => (lt_min_iff.mp (hpre s hs)).2) hsum hda hla
  · have hcr : c r = 0 := by simpa only [min_eq_right (le_of_not_ge harc)] using hzero
    exact no_first_zero hr hc hcr (fun s hs => (lt_min_iff.mp (hpre s hs)).1)
      (fun s hs => by simpa only [add_comm] using hsum s hs) hdc hlc

end NumberTheoryLean.PairedDeficitPositivity

end

end Erdos970

end OAI


namespace OAI

namespace Erdos970

section

open scoped BigOperators

namespace ErdosAverageCertificates

def PairwiseCoprime (A : Finset ℕ) : Prop :=
  (A : Set ℕ).Pairwise Nat.Coprime

def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ PairwiseCoprime A


noncomputable def admissibleSets (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Ico 1 n).powerset.filter (Admissible n)

@[simp]
theorem mem_admissibleSets {n : ℕ} {A : Finset ℕ} :
    A ∈ admissibleSets n ↔ Admissible n A := by
  simp [admissibleSets, Admissible]

@[simp]
theorem empty_admissible (n : ℕ) : Admissible n ∅ := by
  simp [Admissible, PairwiseCoprime]


def IsRough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

@[simp]
theorem one_isRough (y : ℕ) : IsRough 1 y :=
  Or.inl rfl


end ErdosAverageCertificates

end

section

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

noncomputable def roughSet (x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter fun m ↦ IsRough m y

@[simp]
theorem mem_roughSet {x y m : ℕ} :
    m ∈ roughSet x y ↔ 1 ≤ m ∧ m ≤ x ∧ IsRough m y := by
  classical
  simp [roughSet, and_assoc]


noncomputable def roughLayer (x y z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ y < m.minFac ∧ m.minFac ≤ z

@[simp]
theorem mem_roughLayer {x y z m : ℕ} :
    m ∈ roughLayer x y z ↔
      2 ≤ m ∧ m ≤ x ∧ y < m.minFac ∧ m.minFac ≤ z := by
  classical
  simp [roughLayer, and_assoc]

noncomputable def leastPrimeFiber (x p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ m.minFac = p

@[simp]
theorem mem_leastPrimeFiber {x p m : ℕ} :
    m ∈ leastPrimeFiber x p ↔ 2 ≤ m ∧ m ≤ x ∧ m.minFac = p := by
  classical
  simp [leastPrimeFiber, and_assoc]

def layerPrimes (y z : ℕ) : Finset ℕ :=
  (Finset.Ioc y z).filter Nat.Prime

@[simp]
theorem mem_layerPrimes {y z p : ℕ} :
    p ∈ layerPrimes y z ↔ y < p ∧ p ≤ z ∧ p.Prime := by
  simp [layerPrimes, and_assoc]


end

end ErdosAverageCertificates

end

end Erdos970

end OAI


/-
This file has been adapted from an external source.
An attribution header has been generated because the source file did not contain a copyright header.
The applicable license information is stated below.
-/

/-
Generated attribution header: the source file did not contain a copyright header.
This file is adapted from PrimeNumberTheoremAnd.IEANTN.PVIdentity.
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/IEANTN/PVIdentity.lean
License: Apache License 2.0.

This code has been modified.
-/


namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal


lemma integrableOn_one_sub_exp_neg_div :
    IntegrableOn (fun t => (1 - exp (-t)) / t) (Ioc 0 1) := by

  have h_bound : ∀ t ∈ Set.Ioc 0 1, (1 - Real.exp (-t)) / t ≤ 1 := by
    exact fun t ht => by rw [ div_le_iff₀ ht.1 ] ; linarith [ Real.add_one_le_exp ( -t ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun t => 1, by norm_num, by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( measurable_const.sub ( Real.continuous_exp.measurable.comp ( measurable_neg ) ) ) measurable_id' ), Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun t ht => by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ ht.1, ht.2 ] ) ht.1.le ) ] ; exact h_bound t ht ]

lemma integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t => exp (-t) / t) (Ioi 1) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 1) := by
    exact MeasureTheory.IntegrableOn.mono_set ( by exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) ( Set.Ioi_subset_Ioi zero_le_one );
  refine' h_integrable.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( ContinuousAt.rexp ( continuousAt_id.neg ) ) continuousAt_id ( by linarith [ ht.out ] ) ) ) measurableSet_Ioi;
  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ) ] ; exact div_le_self ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ;


lemma tendsto_integral_one_sub_exp_neg_div :
    Tendsto (fun ε => ∫ t in ε..1, (1 - exp (-t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t)) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t) (Set.Ioc 0 1) := by
    exact integrableOn_one_sub_exp_neg_div;

  have h_cont : ContinuousOn (fun ε => ∫ t in (ε)..1, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
    have h_cont : ContinuousOn (fun ε => ∫ t in (1 : ℝ)..ε, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> aesop;
    exact ContinuousOn.congr ( h_cont.fun_neg ) fun x hx => by rw [ ← intervalIntegral.integral_symm ] ;
  have := h_cont 0 ( by norm_num );
  convert this.tendsto.mono_left _ using 2 ; norm_num [ Set.Ioi_subset_Ici_self ];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self


lemma eulerMascheroni_eq_integral :
    eulerMascheroniConstant =
      (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t := by

  have h_gamma_deriv : Real.eulerMascheroniConstant = -∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by
    have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by

      have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, t^0 * Real.exp (-t) * Real.log t := by
        have h_def : ∀ s > 0, Real.Gamma s = ∫ t in Set.Ioi 0, t^(s-1) * Real.exp (-t) := by
          exact fun s hs => by rw [ Real.Gamma_eq_integral hs ] ; congr; ext; ring;

        have h_dominated : Filter.Tendsto (fun h => ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0, Real.log t * Real.exp (-t))) := by

          have h_dominate : ∀ h ∈ Set.Ioo 0 1, ∀ t ∈ Set.Ioi 0, abs ((t^h - 1) / h * Real.exp (-t)) ≤ abs (Real.log t) * Real.exp (-t) * (t + 1) := by
            intros h hh t ht
            have h_abs : abs ((t^h - 1) / h) ≤ abs (Real.log t) * (t + 1) := by

              obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo 0 h, t^h - 1 = h * t^c * Real.log t := by

                have h_mean_value : ∃ c ∈ Set.Ioo 0 h, deriv (fun x => t^x) c = (t^h - 1) / h := by
                  have := exists_deriv_eq_slope ( f := fun x => t ^ x ) hh.1;
                  simpa using this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ ht.out ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_const _ ) differentiableAt_id <| by linarith [ ht.out ] );
                norm_num [ Real.rpow_def_of_pos ht, mul_assoc, mul_comm, mul_left_comm ] at *;
                exact h_mean_value.imp fun x hx => ⟨ hx.1, by rw [ hx.2, mul_div_cancel₀ _ hh.1.ne' ] ⟩;
              by_cases h_zero : h = 0 <;> simp_all +decide [ abs_mul, mul_assoc, mul_comm ];
              by_cases h₂ : t ≤ 1;
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_one ht.le h₂ ( by linarith ) ) ( by linarith ) ) ( abs_nonneg _ );
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( abs_nonneg _ );
            rw [ abs_mul, abs_of_nonneg ( Real.exp_pos _ |> LT.lt.le ) ] ; nlinarith [ Real.exp_pos ( -t ) ];

          have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * (t + 1)) (Set.Ioi 0) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * t) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 0) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * abs (Real.log t)) (Set.Ioc 0 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.log t) (Set.Ioc 0 1) := by
                      exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                    refine' h_integrable.norm.congr _;
                    filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le ] ;
                  refine' h_integrable.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.norm.aestronglyMeasurable );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ht.1.le ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right ht.1.le ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ht.1.le ) ) ) ( abs_nonneg _ ) ;
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * t) (Set.Ioi 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t^2 * Real.exp (-t)) (Set.Ioi 1) := by
                      have h_gamma : ∫ t in Set.Ioi 0, t^2 * Real.exp (-t) = Real.Gamma 3 := by
                        rw [ h_def ] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_gamma; rw [ MeasureTheory.integral_undef h_gamma ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                    exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
                  refine' h_integrable.mono' _ _;
                  · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log.norm ) );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ abs_of_nonneg ( Real.log_nonneg ( by linarith [ ht.out ] ) ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
              exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioc 0 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : ∫ t in Set.Ioc 0 1, abs (Real.log t) = 1 := by
                    rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ), ← intervalIntegral.integral_of_le ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; norm_num );
                refine' h_integrable.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( h_integrable.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le ) <| abs_nonneg <| Real.log t;
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi 1) := by
                  have := @integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ) ) ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                refine' h_integrable.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg ht.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( by positivity ) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
            simp_all +decide [ mul_add ];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t => |Real.log t| * Real.exp ( -t ) * ( t + 1 );
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
          · filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with h hh using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun t ht => h_dominate h hh t ht;
          · exact h_integrable;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [ div_eq_inv_mul, Real.rpow_def_of_pos ht ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( HasDerivAt.exp ( HasDerivAt.const_mul ( Real.log t ) ( hasDerivAt_id 0 ) ) ) ( hasDerivAt_const 0 1 ) );

        have h_deriv : Filter.Tendsto (fun h => (Real.Gamma (1 + h) - Real.Gamma 1) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)) := by
          have h_deriv : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 := by
            exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m => by linarith );
          simpa [ div_eq_inv_mul ] using h_deriv.tendsto_slope_zero_right;

        have h_gamma_def : ∀ h > 0, (Real.Gamma (1 + h) - Real.Gamma 1) / h = ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t) := by
          intro h hh; rw [ h_def ( 1 + h ) ( by linarith ), h_def 1 zero_lt_one ] ; simp +decide [ sub_mul, div_mul_eq_mul_div, MeasureTheory.integral_div ] ;
          rw [ MeasureTheory.integral_sub ] <;> norm_num [ integral_exp_Iic ];
          · have := @integral_rpow_mul_exp_neg_rpow 1;
            exact ( by have := @this h ( by norm_num ) ( by linarith ) ; exact ( by contrapose! this; rw [ MeasureTheory.integral_undef ( by aesop ) ] ; positivity ) );
          · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
        simpa [ mul_assoc, mul_comm, mul_left_comm ] using tendsto_nhds_unique h_deriv ( h_dominated.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => h_gamma_def x hx ▸ rfl );
      aesop;
    rw [ ← h_gamma_deriv, Real.eulerMascheroniConstant_eq_neg_deriv ];

  have h_split : ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t = (∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t) + (∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t) := by
    rw [ ← MeasureTheory.setIntegral_union ] <;> norm_num;
    · have h_integrable : MeasureTheory.IntegrableOn (fun t => Real.log t) (Set.Ioc 0 1) := by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ];
        norm_num +zetaDelta at *;
      refine' h_integrable.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) h_integrable.aestronglyMeasurable;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul, Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_left ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1, hx.2 ] ) ;
    ·
      have h_conv : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Set.Ioi 1) := by
        have h_integrable : ∫ t in Set.Ioi 0, Real.exp (-t) * t = Real.Gamma 2 := by
          rw [ Real.Gamma_eq_integral ] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' h_conv.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.mul ( ContinuousAt.rexp ( continuousAt_id.neg ) ) ( Real.continuousAt_log ( by linarith [ ht.out ] ) ) ) ) measurableSet_Ioi;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_eq_abs, abs_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg ht.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans ht.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;

  have h_log_zero_one : ∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t = -∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s := by
    have h_log_zero_one : ∀ t ∈ Set.Ioc 0 1, Real.log t = -∫ s in t..1, 1 / s := by
      intro t ht; rw [ integral_one_div_of_pos ] <;> aesop;
    rw [ ← MeasureTheory.integral_neg ] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ h_log_zero_one x hx ] ; simp +decide [ div_eq_mul_inv, mul_comm ] ;

  have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ s in Set.Ioc 0 1, ∫ t in Set.Ioc 0 s, Real.exp (-t) / s := by
    have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ t in Set.Ioc 0 1, ∫ s in Set.Ioc 0 1, (if t ≤ s then Real.exp (-t) / s else 0) := by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => _;
      rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      rw [ intervalIntegral.integral_of_le ht.2 ];
      rw [ ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      grind;
    rw [ h_fubini, ← MeasureTheory.integral_integral_swap ];
    · norm_num [ ← MeasureTheory.integral_indicator, Set.indicator_apply ];
      grind +splitImp;
    · rw [ MeasureTheory.integrable_prod_iff ];
      · field_simp;
        constructor;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc ( by exact Continuous.div_const ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) _ );
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x => ∫ y in Set.Ioc 0 x, Real.exp ( -y ) / x;
          ·
            have h_inner : ∀ x ∈ Set.Ioc 0 1, ∫ y in Set.Ioc 0 x, Real.exp (-y) / x = (1 - Real.exp (-x)) / x := by
              intro x hx; rw [ ← intervalIntegral.integral_of_le hx.1.le ] ; norm_num [ intervalIntegral.integral_comp_neg ] ;
            rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun x hx => h_inner x hx ) ];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x => 1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable ( fun x hx => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( continuousAt_const.sub ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) continuousAt_id ( ne_of_gt hx.1 ) ) ) measurableSet_Ioc;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ hx.1, hx.2 ] ) hx.1.le ) ] ; exact div_le_one_of_le₀ ( by linarith [ hx.1, hx.2, Real.add_one_le_exp ( -x ) ] ) hx.1.le;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
            rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
            congr with y ; split_ifs <;> norm_num;
            · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) hx.1.le ) ];
            · grind +revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) ( by exact Measurable.div ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_snd ) ) measurable_fst ) measurable_const );

  have h_log_one_infty : ∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t = ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s := by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
    norm_num [ div_eq_mul_inv, ht.out.le ];

  have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi s, Real.exp (-t) / s := by
    have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi 1, Real.exp (-t) / s * (if s ≤ t then 1 else 0) := by
      rw [ ← MeasureTheory.integral_integral_swap ];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
        rw [ intervalIntegral.integral_of_le ht.out.le, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        simp only [ ← ite_and ];
      · rw [ MeasureTheory.integrable_prod_iff ];
        · constructor;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;

            have h_integrable : MeasureTheory.IntegrableOn (fun y => Real.exp (-t) / y) (Set.Ioc 1 t) := by
              exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ hx.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [ ← MeasureTheory.integrable_indicator_iff ( measurableSet_Ioc ) ] at h_integrable;
            rw [ MeasureTheory.integrable_congr ];
            convert h_integrable.restrict;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with y hy using by rw [ Set.indicator_apply ] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x => ∫ y in Set.Ioc 1 x, Real.exp ( -x ) / y;
            ·
              have h_inner : ∀ x ∈ Set.Ioi 1, ∫ y in Set.Ioc 1 x, Real.exp (-x) / y = Real.exp (-x) * Real.log x := by
                intro x hx; rw [ ← intervalIntegral.integral_of_le hx.out.le ] ; norm_num [ div_eq_mul_inv, hx.out.le ] ;
              rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) h_inner ) ];
              have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 0) := by
                  have h_integrable : ∫ x in Set.Ioi 0, Real.exp (-x) * x = Real.Gamma 2 := by
                    rw [ Real.Gamma_eq_integral ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity );
                exact h_integrable.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' h_integrable.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) ( Real.measurable_log.aestronglyMeasurable );
              · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg hx.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx;
              rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
              congr with y ; split_ifs <;> norm_num;
              · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( by linarith ) ) ];
              · linarith;
              · grind +revert;
              · grind +qlia;
        · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_fst ) ) ( measurable_snd.inv ) ) ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) measurable_const measurable_const ) );
    rw [ h_fubini_one_infty ];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => _;
    rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ), ← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ];
    simp +decide [ Set.indicator ];
    rw [ ← MeasureTheory.integral_congr_ae ];
    filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( MeasureTheory.measure_singleton s ) ] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [ hs.out ] ;
  simp_all +decide [ div_eq_mul_inv, ← intervalIntegral.integral_of_le zero_le_one ];
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; norm_num [ MeasureTheory.integral_mul_const, integral_exp_neg_Ioi ] ; ring_nf;
  norm_num [ integral_exp_Iic, ← intervalIntegral.integral_of_le zero_le_one ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ ← intervalIntegral.integral_of_le hx.1.le ] ] ; norm_num [ intervalIntegral.integral_comp_neg ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ]


end

end Erdos970

end OAI


namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ErdosAverageCertificates

noncomputable section

theorem exponentialIntegral_log_limit :
    Tendsto
      (fun s : ℝ ↦ Real.log s +
        ∫ t in Set.Ioi s, Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)) := by
  have hbase := tendsto_integral_one_sub_exp_neg_div
  have htail : Tendsto
      (fun _s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)) :=
    tendsto_const_nhds
  have hlim := hbase.neg.add htail
  have htarget :
      -(∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t =
        -Real.eulerMascheroniConstant := by
    rw [eulerMascheroni_eq_integral]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs : 0 < s := hs0
  have hsle : s ≤ 1 := hs1.le
  have hfinite : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht' := Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t ≠ 0
        linarith
      · change t ≠ 0
        linarith
  have hone : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht' := Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t ≠ 0
      linarith
    · change t ≠ 0
      linarith
  have hsplitSet : Set.Ioi s = Set.Ioc s 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi hsle).symm
  have hdisj : Disjoint (Set.Ioc s 1) (Set.Ioi 1) :=
    Set.Ioc_disjoint_Ioi_same
  have htailInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi 1) :=
    integrableOn_exp_neg_div_Ioi
  have hfiniteOn : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioc s 1) := by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le hsle]
  rw [hsplitSet, setIntegral_union hdisj measurableSet_Ioi hfiniteOn htailInt]
  have hlog : (∫ t in s..1, (1 : ℝ) / t) = -Real.log s := by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have hsub :
      (∫ t in s..1, (1 - Real.exp (-t)) / t) =
        (∫ t in s..1, (1 : ℝ) / t) -
          ∫ t in s..1, Real.exp (-t) / t := by
    rw [← intervalIntegral.integral_sub hone hfinite]
    congr 1
    funext t
    ring
  rw [hsub, hlog]
  rw [← intervalIntegral.integral_of_le hsle]
  ring

theorem exponentialIntegral_exp_limit :
    Tendsto
      (fun s : ℝ ↦ s * Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp exponentialIntegral_log_limit
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s +
      ∫ t in Set.Ioi s, Real.exp (-t) / t) = _
  rw [Real.exp_add, Real.exp_log hs]

theorem laplace_final_value_of_tendsto
    (f : ℝ → ℝ) (L C : ℝ)
    (hf : Measurable f) (hC : 0 ≤ C)
    (hbound : ∀ u : ℝ, 1 ≤ u → |f u| ≤ C)
    (hlim : Tendsto f atTop (nhds L)) :
    Tendsto
      (fun s : ℝ ↦ s * ∫ u in Set.Ioi 1, f u * Real.exp (-s * u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (Set.Ioi s).indicator (fun t ↦ f (t / s) * Real.exp (-t)) t
  let G : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ L * Real.exp (-t)) t
  let B : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ C * Real.exp (-t)) t
  have hBint : Integrable B := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
      integrableOn_exp_neg_Ioi 0
    have hmul : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi 0) :=
      hexp.const_mul C
    simpa [B, integrable_indicator_iff measurableSet_Ioi] using hmul
  have hFmeas : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hcomp : Measurable (fun t : ℝ ↦ f (t / s)) :=
      hf.comp (measurable_id.div_const s)
    have hprod : Measurable (fun t : ℝ ↦
        f (t / s) * Real.exp (-t)) :=
      hcomp.mul ((continuous_exp.comp continuous_neg).measurable)
    exact hprod.aestronglyMeasurable.indicator measurableSet_Ioi
  have hFbound : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t : ℝ, ‖F s t‖ ≤ B t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst : s < t
    · have hs0 : 0 < s := hs
      have ht0 : 0 < t := hs0.trans hst
      have hratio : 1 ≤ t / s := by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC := hbound (t / s) hratio
      have hstmem : t ∈ Set.Ioi s := hst
      have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_mem hstmem, Set.indicator_of_mem htmem]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have hnot : t ∉ Set.Ioi s := hst
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_notMem hnot, norm_zero]
      by_cases ht0 : 0 < t
      · have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_mem htmem]
        positivity
      · have htmem : t ∉ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_notMem htmem]
  have hFlim : ∀ᵐ t : ℝ,
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)) := by
    filter_upwards with t
    by_cases ht : 0 < t
    · have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hratio : Tendsto (fun s : ℝ ↦ t / s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have hfpart := hlim.comp hratio
      have hconst : Tendsto (fun _s : ℝ ↦ Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))) :=
        tendsto_const_nhds
      have hprod := hfpart.mul hconst
      have hprod' : Tendsto
          (fun s : ℝ ↦ f (t / s) * Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L * Real.exp (-t))) := hprod
      have hG : G t = L * Real.exp (-t) := by simp [G, ht]
      rw [hG]
      apply hprod'.congr'
      filter_upwards [hevent] with s hst
      simp [F, hst]
    · have ht0 : t ≤ 0 := le_of_not_gt ht
      have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s :=
        self_mem_nhdsWithin
      have hzero : Tendsto (fun _s : ℝ ↦ (0 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
      have hzero' : G t = 0 := by simp [G, ht]
      rw [hzero']
      apply hzero.congr'
      filter_upwards [hevent] with s hs
      have hnot : ¬s < t := by linarith
      simp [F, hnot]
  have hint := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B hFmeas hFbound hBint hFlim
  have hGint : (∫ t : ℝ, G t) = L := by
    have hGset : (∫ t : ℝ, G t) =
        ∫ t in Set.Ioi (0 : ℝ), L * Real.exp (-t) := by
      rw [← integral_indicator measurableSet_Ioi]
    rw [hGset, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [hGint] at hint
  refine hint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hsne : s ≠ 0 := hs0.ne'
  have hscale := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ f (t / s) * Real.exp (-t)) 1 hs0
  have hscale' :
      (∫ u in Set.Ioi (1 : ℝ), f u * Real.exp (-s * u)) =
        s⁻¹ * ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    simpa [hsne, smul_eq_mul] using hscale
  have hFset : (∫ t : ℝ, F s t) =
      ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    rw [← integral_indicator measurableSet_Ioi]
  rw [hFset]
  rw [hscale']
  simp [hsne]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI


namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology

namespace ErdosAverageCertificates

noncomputable section

theorem laplace_ode_solution
    {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 0))
    (hpos : ∀ s : ℝ, 0 < s → 0 < 1 + F s)
    (hode : ∀ s : ℝ, 0 < s →
      s * deriv F s + Real.exp (-s) * (1 + F s) = 0)
    (hinfty : Tendsto F atTop (nhds 0)) :
    ∀ s : ℝ, 0 < s →
      1 + F s = Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  intro s hs
  have hlogDeriv : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + F y))
        (-Real.exp (-x) / x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hs hx
    have hFx : DifferentiableAt ℝ F x :=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + F y) (deriv F x) x :=
      hFx.hasDerivAt.const_add 1
    have hlog := (Real.hasDerivAt_log (hpos x hx0).ne').comp x hinner
    have hxne : x ≠ 0 := hx0.ne'
    have hHne : 1 + F x ≠ 0 := (hpos x hx0).ne'
    have hratio : (1 + F x)⁻¹ * deriv F x = -Real.exp (-x) / x := by
      rw [inv_mul_eq_div]
      field_simp [hxne, hHne]
      nlinarith [hode x hx0]
    exact hlog.congr_deriv hratio
  have hlogLim : Tendsto (fun x : ℝ ↦ Real.log (1 + F x))
      atTop (nhds 0) := by
    have hinner : Tendsto (fun x : ℝ ↦ 1 + F x) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add hinfty)
    change Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  have hneg : ∀ x ∈ Set.Ioi s, -Real.exp (-x) / x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    hlogDeriv hneg hlogLim
  have hlogEq : Real.log (1 + F s) =
      ∫ t in Set.Ioi s, Real.exp (-t) / t := by
    have hrewrite : (fun x : ℝ ↦ -Real.exp (-x) / x) =
        fun x : ℝ ↦ -(Real.exp (-x) / x) := by
      funext x
      ring
    rw [hrewrite, integral_neg] at hint
    linarith
  rw [← hlogEq, Real.exp_log (hpos s hs)]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI


namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.DelayConstruction

open MeasureTheory Filter
open scoped Topology

noncomputable def kernel (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) / max 1 t

theorem kernel_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (kernel f) := by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h := le_max_left (1 : ℝ) t
  linarith

noncomputable def stepApprox (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t

theorem stepApprox_continuous (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hk := kernel_continuous ih
      have hInt : Continuous (fun u : ℝ => ∫ t in (1 : ℝ)..u, kernel (stepApprox σ n) t) :=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))


theorem stepApprox_succ_stable (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u := by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero, zero_add] at hu; simp [stepApprox, max_eq_left hu]
  | succ n ih =>
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ => 1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have hmax : max 1 u ≤ (n : ℝ) + 2 := by
        apply max_le
        · have hn0 := Nat.cast_nonneg (α := ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
      unfold kernel
      rw [ih htbound]

theorem stepApprox_stable (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [stepApprox_succ_stable σ m, ih]
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith

noncomputable def delay (σ u : ℝ) : ℝ := stepApprox σ ⌈u⌉₊ u

theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u := by
  unfold delay
  have hceil : u ≤ (⌈u⌉₊ : ℝ) + 1 := by have h := Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact stepApprox_stable σ h hu
  · exact (stepApprox_stable σ h hceil).symm

theorem delay_continuous (σ : ℝ) : Continuous (delay σ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n := ⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1 := by have h := Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (stepApprox_continuous σ n).continuousAt

theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1 := by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl

theorem delay_integral (σ u : ℝ) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (delay σ) t := by
  let n := ⌈u⌉₊
  have hu : u ≤ (n : ℝ) := Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n + 1) (by push_cast; linarith)]
  change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t) = _
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
  have hmax : max 1 u ≤ (n : ℝ) + 1 := max_le (by have hn0 := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith)
  have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n htbound]

theorem delay_integral_of_one_le (σ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..u, delay σ (t - 1) / t := by
  rw [delay_integral σ u, max_eq_right hu]
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel, max_eq_right ht.1]

theorem delay_hasDerivAt (σ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (delay σ) (σ * delay σ (u - 1) / u) u := by
  have hk := kernel_continuous (delay_continuous σ)
  have hInt := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hPrim := (hInt.const_mul σ).const_add 1
  have heq : delay σ =ᶠ[𝓝 u] (fun x => 1 + σ * ∫ t in (1 : ℝ)..x, kernel (delay σ) t) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [delay_integral σ x, max_eq_right hx.le]
  have hD := hPrim.congr_of_eventuallyEq heq
  simpa only [kernel, max_eq_right hu.le, mul_div_assoc] using hD

end NumberTheoryLean.DelayConstruction

end

section

namespace NumberTheoryLean.DelayUniqueness

theorem shifted_unique_upto (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    (n : ℕ) : ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 → F u = G u := by
  induction n with
  | zero =>
      intro u hu1 hu2
      have hu : u ≤ 2 := by simpa only [Nat.cast_zero, zero_add] using hu2
      rw [hFinit u hu1 hu, hGinit u hu1 hu]
  | succ n ih =>
      intro u hu1 hun
      by_cases hu2 : u ≤ 2
      · rw [hFinit u hu1 hu2, hGinit u hu1 hu2]
      · have hu : 2 < u := lt_of_not_ge hu2
        rw [hFrec u hu, hGrec u hu]
        apply congrArg (fun I : ℝ => 1 + σ * I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
        change F t / t = G t / t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]

theorem shifted_unique (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    {u : ℝ} (hu : 1 ≤ u) : F u = G u := by
  apply shifted_unique_upto σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h := Nat.le_ceil u
  linarith

end NumberTheoryLean.DelayUniqueness

end

section

namespace NumberTheoryLean.Dickman

open MeasureTheory Filter
open scoped Topology

noncomputable def rho : ℝ → ℝ := DelayConstruction.delay (-1)

theorem rho_continuous : Continuous rho := DelayConstruction.delay_continuous (-1)

theorem rho_initial {u : ℝ} (hu : u ≤ 1) : rho u = 1 := DelayConstruction.delay_initial (-1) hu

theorem rho_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u := by
  simpa only [rho, neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu


theorem rho_integral {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ t in (1 : ℝ)..u, rho (t - 1) / t := by
  simpa only [rho, neg_one_mul, sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu

theorem rho_first_interval {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : rho u = 1 - Real.log u := by
  rw [rho_integral hu1]
  have hInt : (∫ t in (1 : ℝ)..u, rho (t - 1) / t) = ∫ t in (1 : ℝ)..u, 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1) / t = 1 / t
    rw [rho_initial (by linarith [ht.2])]
  rw [hInt, integral_one_div_of_pos (by norm_num) (by linarith), div_one]

noncomputable def primitive (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, rho t

theorem primitive_continuous : Continuous primitive :=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous

theorem primitive_hasDerivAt (u : ℝ) : HasDerivAt primitive (rho u) u :=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt

noncomputable def identityDifference (u : ℝ) : ℝ := u * rho u - (primitive u - primitive (u - 1))

theorem identityDifference_continuous : Continuous identityDifference :=
  (continuous_id.mul rho_continuous).sub (primitive_continuous.sub
    (primitive_continuous.comp (continuous_id.sub continuous_const)))

theorem identityDifference_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt identityDifference 0 u := by
  have hProd := (hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have hShift := (primitive_hasDerivAt (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have hDiff := hProd.sub ((primitive_hasDerivAt u).sub hShift)
  have hvalue : (1 * rho u + id u * (-rho (u - 1) / u) - (rho u - rho (u - 1) * 1)) = 0 := by
    dsimp only [id_eq]
    field_simp
    ring
  rw [hvalue] at hDiff
  convert! hDiff using 1

theorem identityDifference_one : identityDifference 1 = 0 := by
  have hp1 : primitive 1 = 1 := by
    unfold primitive
    calc
      (∫ t in (0 : ℝ)..1, rho t) = ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1 := by simp
  have hp0 : primitive 0 = 0 := by simp [primitive]
  simp only [identityDifference, rho_initial (le_refl 1), one_mul, sub_self, hp1, hp0, sub_zero]

theorem rho_unit_integral {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ t in u - 1..u, rho t := by
  have hzero : identityDifference u = 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      identityDifference_continuous.continuousOn
      (fun x hx => identityDifference_hasDerivAt hx.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero, identityDifference_one, sub_zero] using hFTC.symm
  have hInt := intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ := volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  change primitive (u - 1) + (∫ t in u - 1..u, rho t) = primitive u at hInt
  unfold identityDifference at hzero
  linarith

theorem rho_antitone_segment (b : ℝ)
    (hprev : ∀ t : ℝ, 0 ≤ t → t ≤ b - 1 → 0 ≤ rho t) : AntitoneOn rho (Set.Icc 1 b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hprev (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])

theorem rho_nonneg_upto (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) + 1 → 0 ≤ rho u := by
  induction n with
  | zero =>
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero, zero_add] using hu)]
      norm_num
  | succ n ih =>
      intro u hu0 hu
      have hub : u ≤ (n : ℝ) + 2 := by push_cast at hu; linarith
      have hmono : AntitoneOn rho (Set.Icc 1 ((n : ℝ) + 2)) :=
        rho_antitone_segment _ (fun t ht0 htb => ih t ht0 (by linarith))
      by_cases hu1 : u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u := lt_of_not_ge hu1
        have hpoint : ∀ t ∈ Set.Icc (u - 1) u, rho u ≤ rho t := by
          intro t ht
          by_cases ht1 : 1 ≤ t
          · exact hmono ⟨ht1, ht.2.trans hub⟩ ⟨hu1'.le, hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h := hmono ⟨le_rfl, by linarith⟩ ⟨hu1'.le, hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have hint := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u) hpoint
        have hconst : (∫ _t in u - 1..u, rho u) = rho u := by simp
        rw [hconst, ← rho_unit_integral hu1'.le] at hint
        have hprod : 0 ≤ (u - 1) * rho u := by nlinarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith)

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply rho_nonneg_upto ⌈u⌉₊ u (by linarith)
    have h := Nat.le_ceil u
    linarith

theorem rho_antitone : Antitone rho := by
  intro x y hxy
  by_cases hy : y ≤ 1
  · rw [rho_initial hy, rho_initial (hxy.trans hy)]
  · have hy1 : 1 < y := lt_of_not_ge hy
    have hmono := rho_antitone_segment y (fun t _ _ => rho_nonneg t)
    by_cases hx : x ≤ 1
    · rw [rho_initial hx]
      have h := hmono ⟨le_rfl, hy1.le⟩ ⟨hy1.le, le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact hmono ⟨le_of_not_ge hx, hxy⟩ ⟨hy1.le, le_rfl⟩ hxy

theorem rho_half_step {u : ℝ} (hu : 1 ≤ u) : rho (u - 1 / 2) ≤ 2 * u * rho u := by
  have hconst := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u - 1 / 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1 / 2)) volume (u - 1) (u - 1 / 2))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) (u - 1 / 2))
    (fun t ht => rho_antitone ht.2)
  have hvalue : (∫ _t in u - 1..u - 1 / 2, rho (u - 1 / 2)) = (1 / 2 : ℝ) * rho (u - 1 / 2) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hvalue] at hconst
  have hsub := intervalIntegral.integral_mono_interval (μ := volume)
    (a := u - 1) (b := u - 1 / 2) (c := u - 1) (d := u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t => rho_nonneg t))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  rw [← rho_unit_integral hu] at hsub
  nlinarith

theorem rho_lower_comparison {u : ℝ} (hu : 2 ≤ u) : rho (u - 1) ≤ 4 * u ^ 2 * rho u := by
  have h1 := rho_half_step (u := u) (by linarith)
  have h2 := rho_half_step (u := u - 1 / 2) (by linarith)
  have harg : u - 1 / 2 - 1 / 2 = u - 1 := by ring
  rw [harg] at h2
  calc
    rho (u - 1) ≤ 2 * (u - 1 / 2) * rho (u - 1 / 2) := h2
    _ ≤ 2 * (u - 1 / 2) * (2 * u * rho u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4 * u * (u - 1 / 2)) * rho u := by ring
    _ ≤ 4 * u ^ 2 * rho u := mul_le_mul_of_nonneg_right (by nlinarith) (rho_nonneg u)

theorem rho_pos_initial {u : ℝ} (hu : u ≤ 2) : 0 < rho u := by
  by_cases hu1 : u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u := lt_of_not_ge hu1
    rw [rho_first_interval hu1'.le hu]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have hlogu := Real.log_le_log (show 0 < u by linarith) hu
    linarith

theorem rho_pos_upto (n : ℕ) : ∀ u : ℝ, u ≤ (n : ℝ) + 2 → 0 < rho u := by
  induction n with
  | zero => intro u hu; exact rho_pos_initial (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      by_cases hu2 : u ≤ 2
      · exact rho_pos_initial hu2
      · have hu2' : 2 < u := lt_of_not_ge hu2
        have hprev : 0 < rho (u - 1) := ih (u - 1) (by push_cast at hu; linarith)
        have hbound := rho_lower_comparison hu2'.le
        by_contra hnot
        have hnonpos : rho u ≤ 0 := le_of_not_gt hnot
        have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * u ^ 2 by positivity) hnonpos
        linarith

theorem rho_pos (u : ℝ) : 0 < rho u := by
  apply rho_pos_upto ⌈u⌉₊ u
  have h := Nat.le_ceil u
  linarith

theorem rho_upper_comparison {u : ℝ} (hu : 1 ≤ u) : u * rho u ≤ rho (u - 1) := by
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1)) volume (u - 1) u)
    (fun t ht => rho_antitone ht.1)
  have hconst : (∫ _t in u - 1..u, rho (u - 1)) = rho (u - 1) := by simp
  rw [hconst, ← rho_unit_integral hu] at hInt
  exact hInt


end NumberTheoryLean.Dickman

end

section

namespace NumberTheoryLean.DickmanDecay

open MeasureTheory Filter
open scoped Topology
open Dickman

noncomputable def hazard (u : ℝ) : ℝ := rho (u - 1) / (u * rho u)

theorem hazard_eq_neg_deriv {u : ℝ} (hu : 1 < u) : hazard u = -deriv rho u / rho u := by
  rw [(rho_hasDerivAt hu).deriv]
  unfold hazard
  field_simp

theorem hazard_ge_one {u : ℝ} (hu : 2 ≤ u) : 1 ≤ hazard u := by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using rho_upper_comparison (u := u) (by linarith)

theorem deriv_le_of_hazard {u rate : ℝ} (hu : 1 < u) (hrate : rate ≤ hazard u) :
    deriv rho u ≤ -rate * rho u := by
  rw [hazard_eq_neg_deriv hu] at hrate
  have h := (le_div_iff₀ (rho_pos u)).mp hrate
  linarith

theorem rho_exponential_comparison (T rate a b : ℝ) (hT : 2 ≤ T)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (ha : T ≤ a) (hab : a ≤ b) :
    rho b ≤ rho a * Real.exp (-rate * (b - a)) := by
  let H : ℝ → ℝ := fun t => Real.exp (rate * t) * rho t
  have hCont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous
  have hDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (rate * t) * (deriv rho t + rate * rho t)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hExp := ((hasDerivAt_id t).const_mul rate).exp
    have hRho := (rho_hasDerivAt ht1).differentiableAt.hasDerivAt
    have hProd := hExp.mul hRho
    convert! hProd using 1
    simp only [id_eq, mul_one]
    ring
  have hMono : AntitoneOn H (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hCont.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hDeriv t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd := deriv_le_of_hazard (u := t) (rate := rate) (by linarith [ht.1]) (htail t (by linarith [ht.1]))
      linarith
  have hHb : H b ≤ H a := hMono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hQ : rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := hQ
    _ = rho a * (Real.exp (rate * a) / Real.exp (rate * b)) := by ring
    _ = rho a * Real.exp (-rate * (b - a)) := by rw [← Real.exp_sub]; congr 1; congr 1; ring

theorem unit_exponential_integral (rate u : ℝ) (hrate : rate ≠ 0) :
    (∫ t in u - 1..u, Real.exp (-rate * (t - (u - 1)))) = (1 - Real.exp (-rate)) / rate := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => Real.exp (-rate * t)) (u - 1)]
  simp only [sub_self, sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate), integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem hazard_bootstrap (T rate u : ℝ) (hT : 2 ≤ T) (hrate : 0 < rate)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (hu : T + 1 ≤ u) :
    rate / (1 - Real.exp (-rate)) ≤ hazard u := by
  have hu1 : 1 ≤ u := by linarith
  have hcomp : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1) * Real.exp (-rate * (t - (u - 1))) := by
    intro t ht
    exact rho_exponential_comparison T rate (u - 1) t hT htail (by linarith) ht.1
  have hCont : Continuous (fun t : ℝ => rho (u - 1) * Real.exp (-rate * (t - (u - 1)))) := by fun_prop
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (hCont.intervalIntegrable (μ := volume) (u - 1) u) hcomp
  rw [← rho_unit_integral hu1, intervalIntegral.integral_const_mul,
    unit_exponential_integral rate u (ne_of_gt hrate)] at hInt
  have he : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at hInt
  have hmul := (le_div_iff₀ hrate).mp hInt
  nlinarith

theorem bootstrap_uniform_gain (L rate : ℝ) (hrate1 : 1 ≤ rate) (hrateL : rate ≤ L) :
    rate + Real.exp (-L) ≤ rate / (1 - Real.exp (-rate)) := by
  have hrate0 : 0 < rate := by linarith
  have he0 : 0 < Real.exp (-rate) := Real.exp_pos _
  have hd0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hle : Real.exp (-L) ≤ Real.exp (-rate) := Real.exp_le_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg (show 0 ≤ rate - 1 by linarith) he0.le, mul_nonneg hd0.le he0.le]

theorem hazard_step_bound (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∀ u : ℝ, (n : ℝ) + 2 ≤ u →
      min L (1 + (n : ℝ) * Real.exp (-L)) ≤ hazard u := by
  induction n with
  | zero =>
      intro u hu
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hL]
      exact hazard_ge_one (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      let d := Real.exp (-L)
      let rate := min L (1 + (n : ℝ) * d)
      have hd : 0 < d := Real.exp_pos _
      have hr1 : 1 ≤ rate := le_min hL (by have hn := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      have hrL : rate ≤ L := min_le_left _ _
      have htail : ∀ t : ℝ, (n : ℝ) + 2 ≤ t → rate ≤ hazard t := fun t ht => ih t ht
      have hboost := hazard_bootstrap ((n : ℝ) + 2) rate u
        (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith) htail
        (by push_cast at hu; linarith)
      have hgain := bootstrap_uniform_gain L rate hr1 hrL
      have hstep : min L (1 + ((n + 1 : ℕ) : ℝ) * d) ≤ rate + d := by
        by_cases hcase : L ≤ 1 + (n : ℝ) * d
        · have hr : rate = L := min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr : rate = 1 + (n : ℝ) * d := min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm := min_le_right L (1 + ((n + 1 : ℕ) : ℝ) * d)
          push_cast at hm ⊢
          linarith
      exact hstep.trans (hgain.trans hboost)

theorem exists_hazard_tail (rate : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → rate ≤ hazard u := by
  let L := max 1 rate
  let d := Real.exp (-L)
  have hL : 1 ≤ L := le_max_left _ _
  have hd : 0 < d := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_ge ((L - 1) / d)
  have hreach : L ≤ 1 + (n : ℝ) * d := by
    have h := (div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n : ℝ) + 2, by have h := Nat.cast_nonneg (α := ℝ) n; linarith, ?_⟩
  intro u hu
  have h := hazard_step_bound L hL n u hu
  rw [min_eq_left hreach] at h
  exact (le_max_right 1 rate).trans h


theorem rho_exponential_majorant (rate : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u →
      rho u ≤ C * Real.exp (-rate * u) := by
  obtain ⟨T, hT, htail⟩ := exists_hazard_tail rate
  refine ⟨rho T * Real.exp (rate * T), mul_pos (rho_pos T) (Real.exp_pos _), T, hT, ?_⟩
  intro u hu
  have h := rho_exponential_comparison T rate T u hT htail le_rfl hu
  have heq : Real.exp (-rate * (u - T)) = Real.exp (rate * T) * Real.exp (-rate * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

theorem rho_faster_than_exponential (rate : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (rate * u) * rho u) atTop (𝓝 0) := by
  obtain ⟨C, hC, T, _, hbound⟩ := rho_exponential_majorant (rate + 1)
  have hUpper : (fun u : ℝ => Real.exp (rate * u) * rho u) ≤ᶠ[atTop]
      (fun u => C * Real.exp (-u)) := by
    apply eventually_atTop.mpr
    refine ⟨T, ?_⟩
    intro u hu
    have h := mul_le_mul_of_nonneg_left (hbound u hu) (Real.exp_pos (rate * u)).le
    have heq : Real.exp (rate * u) * (C * Real.exp (-(rate + 1) * u)) = C * Real.exp (-u) := by
      calc
        _ = C * (Real.exp (rate * u) * Real.exp (-(rate + 1) * u)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have hLower : (0 : ℝ → ℝ) ≤ᶠ[atTop] (fun u : ℝ => Real.exp (rate * u) * rho u) :=
    Filter.Eventually.of_forall (fun u => mul_nonneg (Real.exp_pos _).le (rho_nonneg u))
  have hLimit : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' hLower hUpper hLimit

theorem rho_tendsto_zero : Tendsto rho atTop (𝓝 0) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using rho_faster_than_exponential 0

end NumberTheoryLean.DickmanDecay

end

section

namespace NumberTheoryLean.DickmanFiniteDecay

open Dickman


end NumberTheoryLean.DickmanFiniteDecay

end

end Erdos970

end OAI


namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.LinearSieveFunctions

open MeasureTheory Filter
open scoped Topology

noncomputable def plus : ℝ → ℝ := DelayConstruction.delay 1

theorem plus_continuous : Continuous plus := DelayConstruction.delay_continuous 1

theorem plus_initial {u : ℝ} (hu : u ≤ 1) : plus u = 1 := DelayConstruction.delay_initial 1 hu

noncomputable def f (A s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)

noncomputable def F (A s : ℝ) : ℝ :=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)

noncomputable def startingExtension (A s : ℝ) : ℝ := A * Real.log (s - 1) / s

theorem f_initial (A : ℝ) {s : ℝ} (hs : s ≤ 2) : f A s = 0 := by simp only [f, if_pos hs]

theorem f_eq_difference (A s : ℝ) :
    f A s = A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s) := by
  by_cases hs : s ≤ 2
  · rw [f_initial A hs, plus_initial (by linarith), Dickman.rho_initial (by linarith)]
    simp
  · simp only [f, if_neg hs]

theorem plus_add_rho_initial {u : ℝ} (hu : u ≤ 2) : plus u + Dickman.rho u = 2 := by
  change DelayConstruction.delay 1 u + DelayConstruction.delay (-1) u = 2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox, DelayConstruction.kernel, one_mul, neg_one_mul]
  ring

theorem mass_f (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * f A s = (A / 2) * (plus (s - 1) - Dickman.rho (s - 1)) := by
  rw [f_eq_difference]
  field_simp

theorem mass_F (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * F A s = (A / 2) * (plus (s - 1) + Dickman.rho (s - 1)) := by
  unfold F
  field_simp

theorem F_initial (A : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : F A s = A / s := by
  unfold F
  rw [plus_add_rho_initial (by linarith)]
  field_simp

theorem f_continuousAt_of_ne_zero (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (f A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have hraw : ContinuousAt (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1)) / (2 * x)) s :=
    hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (f_eq_difference A))).mpr hraw

theorem f_continuous (A : ℝ) : Continuous (f A) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : f A =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
      exact f_initial A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact f_continuousAt_of_ne_zero A hs

theorem F_continuousAt (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (F A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) + Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)

theorem gap_identity (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s - f A s = A * Dickman.rho (s - 1) / s := by
  rw [f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

theorem mass_f_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * f A x) (F A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.sub hrShift).const_mul (A / 2)
  have heq : (fun x => x * f A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) - Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_f A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring

theorem mass_F_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * F A x) (f A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.add hrShift).const_mul (A / 2)
  have heq : (fun x => x * F A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) + Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_F A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [f_eq_difference]
  field_simp
  ring

theorem F_continuousOn (A : ℝ) : ContinuousOn (F A) (Set.Ioi 0) := by
  intro s hs
  exact (F_continuousAt A (ne_of_gt hs)).continuousWithinAt


theorem mass_f_integral (A : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    s * f A s = ∫ t in (2 : ℝ)..s, F A (t - 1) := by
  have hInt : IntervalIntegrable (fun t : ℝ => F A (t - 1)) volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hF := F_continuousAt A (s := t - 1) (by linarith [ht.1])
    have hshift : ContinuousAt (fun x : ℝ => x - 1) t := (continuous_id.sub continuous_const).continuousAt
    exact (hF.comp (f := fun x : ℝ => x - 1) (x := t) hshift).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuous_id.mul (f_continuous A)).continuousOn
    (fun t ht => mass_f_hasDerivAt A ht.1) hInt
  simpa only [Pi.mul_apply, id_eq, f_initial A (le_refl 2), mul_zero, sub_zero] using hFTC.symm


theorem f_first_formula (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    f A s = A * Real.log (s - 1) / s := by
  have hMass := mass_f_integral A hs2
  have hInt : (∫ t in (2 : ℝ)..s, F A (t - 1)) = A * Real.log (s - 1) := by
    calc
      (∫ t in (2 : ℝ)..s, F A (t - 1)) = ∫ t in (2 : ℝ)..s, A / (t - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs2] at ht
        change F A (t - 1) = A / (t - 1)
        exact F_initial A (by linarith [ht.1]) (by linarith [ht.2])
      _ = ∫ t in (1 : ℝ)..s - 1, A / t := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_right (fun t : ℝ => A / t) 1 (a := 2) (b := s)
      _ = A * ∫ t in (1 : ℝ)..s - 1, 1 / t := by
        simp only [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul]
      _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by linarith), div_one]
  rw [hInt] at hMass
  apply (eq_div_iff (show s ≠ 0 by linarith)).mpr
  nlinarith

theorem startingExtension_eq_f (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    startingExtension A s = f A s := (f_first_formula A hs2 hs4).symm

theorem gap_pos {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : 0 < F A s - f A s := by
  rw [gap_identity A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)

end NumberTheoryLean.LinearSieveFunctions

end

end Erdos970

end OAI


namespace OAI

namespace Erdos970

section

open scoped Interval
open MeasureTheory
open Filter

namespace ErdosAverageCertificates

noncomputable section

noncomputable def buchstabStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, u =>
      if u ≤ 2 then 1
      else 1 + ∫ t in 1..u - 1, buchstabStage n t / t

@[simp] theorem buchstabStage_zero (u : ℝ) : buchstabStage 0 u = 1 := rfl

theorem buchstabStage_succ_eq_one {n : ℕ} {u : ℝ} (hu : u ≤ 2) :
    buchstabStage (n + 1) u = 1 := by
  simp [buchstabStage, hu]

theorem buchstabStage_succ_eq_integral {n : ℕ} {u : ℝ} (hu : 2 < u) :
    buchstabStage (n + 1) u =
      1 + ∫ t in 1..u - 1, buchstabStage n t / t := by
  rw [buchstabStage, if_neg (not_le_of_gt hu)]

theorem buchstabStage_succ_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabStage (n + 1) u = buchstabStage n u := by
  induction n generalizing u with
  | zero =>
      have hu2 : u ≤ 2 := by simpa using hun
      simp [buchstabStage, hu2]
  | succ n ih =>
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabStage_succ_eq_integral hu2',
          buchstabStage_succ_eq_integral hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
          simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
        have htupper : t ≤ n + 2 := by
          norm_num at hun ⊢
          linarith [ht'.2]
        change buchstabStage (n + 1) t / t = buchstabStage n t / t
        rw [ih ht'.1 htupper]

theorem buchstabStage_eq_of_le {m n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hum : u ≤ m + 2) (hmn : m ≤ n) :
    buchstabStage n u = buchstabStage m u := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      have hun : u ≤ n + 2 := by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [buchstabStage_succ_eq_stage hu1 hun, ih]

noncomputable def buchstabAux (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabStage ⌈u⌉₊ u

noncomputable def buchstabFunction (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabAux u / u

theorem buchstabAux_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabAux u = buchstabStage n u := by
  rw [buchstabAux, if_neg (not_lt_of_ge hu1)]
  let k : ℕ := max ⌈u⌉₊ n
  have huceil : u ≤ (⌈u⌉₊ : ℝ) + 2 :=
    (Nat.le_ceil u).trans (by norm_num)
  have hceilk : ⌈u⌉₊ ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  calc
    buchstabStage ⌈u⌉₊ u = buchstabStage k u :=
      (buchstabStage_eq_of_le hu1 huceil hceilk).symm
    _ = buchstabStage n u := buchstabStage_eq_of_le hu1 hun hnk

theorem buchstabFunction_eq_aux_div {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u = buchstabAux u / u := by
  rw [buchstabFunction, if_neg (not_lt_of_ge hu)]


theorem buchstabAux_eq_one {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabAux u = 1 := by
  simpa using buchstabAux_eq_stage (n := 0) hu1 (by simpa using hu2)

theorem buchstabFunction_eq_inv {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabFunction u = u⁻¹ := by
  rw [buchstabFunction_eq_aux_div hu1, buchstabAux_eq_one hu1 hu2]
  exact one_div u

theorem mul_buchstabFunction {u : ℝ} (hu : 1 ≤ u) :
    u * buchstabFunction u = buchstabAux u := by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u ≠ 0 by linarith]

theorem buchstabAux_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    buchstabAux u = 1 + ∫ t in 1..u - 1, buchstabFunction t := by
  let n : ℕ := ⌈u⌉₊
  have hu1 : 1 ≤ u := by linarith
  have hun : u ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    norm_num at hceil ⊢
    linarith
  rw [buchstabAux_eq_stage hu1 hun,
    buchstabStage_succ_eq_integral hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  have htn : t ≤ (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith [ht'.2]
  change buchstabStage n t / t = buchstabFunction t
  rw [← buchstabAux_eq_stage ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]


private noncomputable def buchstabStageIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  buchstabStage n (max t 1) / max t 1

private theorem integral_buchstabStageIntegrand_eq {n : ℕ} {u : ℝ}
    (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabStageIntegrand n t) =
      ∫ t in 1..u - 1, buchstabStage n t / t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabStageIntegrand, max_eq_left ht'.1]

private theorem continuous_buchstabStage : ∀ n : ℕ,
    Continuous (buchstabStage n)
  | 0 => by exact continuous_const
  | n + 1 => by
      have hstage := continuous_buchstabStage n
      have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
        continuous_id.max continuous_const
      have hmax0 : ∀ t : ℝ, max t 1 ≠ 0 := fun t ↦ by
        have : (1 : ℝ) ≤ max t 1 := le_max_right _ _
        linarith
      have hint : Continuous (buchstabStageIntegrand n) := by
        unfold buchstabStageIntegrand
        exact (hstage.comp hmax).div hmax (hmax0)
      have hright : Continuous (fun u : ℝ ↦
          1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t) := by
        have hprimitive : Continuous (fun v : ℝ ↦
            ∫ t in 1..v, buchstabStageIntegrand n t) :=
          (intervalIntegral.differentiable_integral_of_continuous hint).continuous
        exact continuous_const.add
          (hprimitive.comp (continuous_id.sub continuous_const))
      rw [show buchstabStage (n + 1) = fun u : ℝ ↦
          if u ≤ 2 then 1
          else 1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t by
        funext u
        by_cases hu : u ≤ 2
        · simp [buchstabStage, hu]
        · rw [buchstabStage, if_neg hu,
            integral_buchstabStageIntegrand_eq (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact hright.continuousOn
      · rintro u rfl
        norm_num

theorem continuousOn_buchstabAux : ContinuousOn buchstabAux (Set.Ici 1) := by
  intro u hu
  let n : ℕ := ⌈u⌉₊
  have huBound : u < (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith
  have hlocal : ∀ᶠ v in nhdsWithin u (Set.Ici (1 : ℝ)),
      buchstabAux v = buchstabStage n v := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds huBound),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact buchstabAux_eq_stage hv1 hvBound.le
  exact (continuous_buchstabStage n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    hlocal (buchstabAux_eq_stage hu huBound.le)

theorem continuousOn_buchstabFunction :
    ContinuousOn buchstabFunction (Set.Ici 1) := by
  have hdiv : ContinuousOn (fun u ↦ buchstabAux u / u) (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabAux.div continuousOn_id fun u hu ↦ by
      change 1 ≤ u at hu
      linarith
  exact hdiv.congr fun u hu ↦ buchstabFunction_eq_aux_div hu

private noncomputable def buchstabContinuousExtension (t : ℝ) : ℝ :=
  buchstabFunction (max t 1)

private theorem continuous_buchstabContinuousExtension :
    Continuous buchstabContinuousExtension := by
  have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
    continuous_id.max continuous_const
  unfold buchstabContinuousExtension
  simpa only [Function.comp_def] using
    continuousOn_buchstabFunction.comp_continuous hmax
      (fun t ↦ le_max_right t 1)

private theorem integral_buchstabContinuousExtension_eq {u : ℝ} (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabContinuousExtension t) =
      ∫ t in 1..u - 1, buchstabFunction t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabContinuousExtension, max_eq_left ht'.1]

theorem hasDerivAt_buchstabAux {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabAux (buchstabFunction (u - 1)) u := by
  have hext := continuous_buchstabContinuousExtension
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (a := (1 : ℝ)) (b := u - 1)
    (hext.intervalIntegrable _ _)
    hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt
  have hcomp := hprim.comp u ((hasDerivAt_id u).sub_const 1)
  have hright : HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1)) u := by
    have h := hcomp.const_add 1
    change HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1) * 1) u at h
    simpa only [mul_one] using h
  have heq : buchstabAux =ᶠ[nhds u]
      fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      integral_buchstabContinuousExtension_eq hv.le]
  have h := hright.congr_of_eventuallyEq heq
  simpa [buchstabContinuousExtension, max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] using h

theorem hasDerivAt_mul_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v ↦ v * buchstabFunction v)
      (buchstabFunction (u - 1)) u := by
  have heq : (fun v : ℝ ↦ v * buchstabFunction v) =ᶠ[nhds u] buchstabAux := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact mul_buchstabFunction hv.le
  exact (hasDerivAt_buchstabAux hu).congr_of_eventuallyEq heq

theorem hasDerivAt_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabFunction
      ((buchstabFunction (u - 1) - buchstabFunction u) / u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hquot := (hasDerivAt_buchstabAux hu).div (hasDerivAt_id u) hu0
  have hEq : ∀ᶠ v in nhds u, buchstabFunction v = buchstabAux v / v := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h := hquot.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq, one_mul]
  rw [← mul_buchstabFunction (show 1 ≤ u by linarith)]
  field_simp

private theorem buchstabStage_nonneg : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    0 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

private theorem buchstabStage_one_le : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    1 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

theorem buchstabAux_one_le {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ buchstabAux u := by
  rw [buchstabAux_eq_stage (n := ⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact buchstabStage_one_le _ hu

theorem buchstabFunction_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ buchstabFunction u := by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (buchstabAux_one_le hu |>.trans' zero_le_one) (by linarith)


private theorem buchstabFunction_le_one_induction : ∀ n : ℕ,
    ∀ {u : ℝ}, 1 ≤ u → u ≤ n + 2 → buchstabFunction u ≤ 1
  | 0, u, hu1, hu2 => by
      rw [buchstabFunction_eq_inv hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n + 1, u, hu1, huN => by
      by_cases hu2 : u ≤ 2
      · rw [buchstabFunction_eq_inv hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith : 0 < u)]
        have hInt : (∫ t in 1..u - 1, buchstabFunction t) ≤ u - 2 := by
          have hcont : ContinuousOn buchstabFunction (Set.Icc (1 : ℝ) (u - 1)) :=
            continuousOn_buchstabFunction.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1, buchstabFunction t) ≤
                ∫ _t in 1..u - 1, (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1 : 1 ≤ t := ht.1
                have htu : t ≤ n + 2 := by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact buchstabFunction_le_one_induction n ht1 htu
            _ = u - 2 := by simp; ring
        linarith

theorem buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u ≤ 1 := by
  let n : ℕ := ⌈u⌉₊
  apply buchstabFunction_le_one_induction n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)

theorem abs_buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    |buchstabFunction u| ≤ 1 := by
  rw [abs_of_nonneg (buchstabFunction_nonneg hu)]
  exact buchstabFunction_le_one hu


theorem abs_deriv_buchstabFunction_le_two_div {u : ℝ} (hu : 2 < u) :
    |deriv buchstabFunction u| ≤ 2 / u := by
  rw [(hasDerivAt_buchstabFunction hu).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have hnum : |buchstabFunction (u - 1) - buchstabFunction u| ≤ 2 := by
    calc
      |buchstabFunction (u - 1) - buchstabFunction u| ≤
          |buchstabFunction (u - 1)| + |buchstabFunction u| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        (abs_buchstabFunction_le_one (by linarith))
        (abs_buchstabFunction_le_one (by linarith))
      _ = 2 := by norm_num
  exact div_le_div_of_nonneg_right hnum (by linarith)

theorem abs_buchstabFunction_sub_shift_le_two_div {u : ℝ} (hu : 3 < u) :
    |buchstabFunction u - buchstabFunction (u - 1)| ≤ 2 / (u - 1) := by
  have hdiff : ∀ x ∈ Set.Icc (u - 1) u,
      DifferentiableAt ℝ buchstabFunction x := by
    intro x hx
    exact (hasDerivAt_buchstabFunction (by linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Set.Icc (u - 1) u,
      ‖deriv buchstabFunction x‖ ≤ 2 / (u - 1) := by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / x :=
        abs_deriv_buchstabFunction_le_two_div (by linarith [hx.1])
      _ ≤ 2 / (u - 1) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv := (convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1) = 1 by ring, norm_one, mul_one, Real.norm_eq_abs] using hmv

theorem abs_deriv_buchstabFunction_le_two_div_mul_sub_one {u : ℝ}
    (hu : 3 < u) :
    |deriv buchstabFunction u| ≤ 2 / (u * (u - 1)) := by
  rw [(hasDerivAt_buchstabFunction (by linarith)).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have h := abs_buchstabFunction_sub_shift_le_two_div hu
  rw [abs_sub_comm] at h
  calc
    |buchstabFunction (u - 1) - buchstabFunction u| / u ≤
        (2 / (u - 1)) / u :=
      div_le_div_of_nonneg_right h (by linarith)
    _ = 2 / (u * (u - 1)) := by
      field_simp [show u ≠ 0 by linarith, show u - 1 ≠ 0 by linarith]

theorem continuousOn_deriv_buchstabFunction :
    ContinuousOn (deriv buchstabFunction) (Set.Ioi 2) := by
  have hω : ContinuousOn buchstabFunction (Set.Ioi (2 : ℝ)) :=
    continuousOn_buchstabFunction.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have hshift : ContinuousOn (fun u : ℝ ↦ buchstabFunction (u - 1))
      (Set.Ioi 2) := by
    apply continuousOn_buchstabFunction.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1 ≤ u - 1
    linarith [Set.mem_Ioi.mp hu]
  have hformula : ContinuousOn
      (fun u : ℝ ↦ (buchstabFunction (u - 1) - buchstabFunction u) / u)
      (Set.Ioi 2) :=
    (hshift.sub hω).div continuousOn_id fun u hu ↦ by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact hformula.congr fun u hu ↦
    (hasDerivAt_buchstabFunction (Set.mem_Ioi.mp hu)).deriv

theorem integrableOn_deriv_buchstabFunction :
    IntegrableOn (deriv buchstabFunction) (Set.Ioi 3) := by
  have hmodel : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (3 : ℝ))
      (m := (-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · exact (continuousOn_deriv_buchstabFunction.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / (x * (x - 1)) :=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one hx3
      _ ≤ 2 / ((x - 1) * (x - 1)) := by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ) := by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv, zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]

noncomputable def buchstabLimit : ℝ :=
  limUnder atTop buchstabFunction

theorem tendsto_buchstabFunction_atTop :
    Tendsto buchstabFunction atTop (nhds buchstabLimit) := by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a := (3 : ℝ))
    (fun x hx ↦ ((hasDerivAt_buchstabFunction
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    integrableOn_deriv_buchstabFunction


noncomputable def buchstabLaplace (s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), buchstabFunction u * Real.exp (-s * u)

theorem measurable_buchstabFunction : Measurable buchstabFunction := by
  have hlow : ContinuousOn buchstabFunction (Set.Iio (1 : ℝ)) := by
    have hz : ∀ u ∈ Set.Iio (1 : ℝ), buchstabFunction u = 0 := by
      intro u hu
      rw [buchstabFunction, if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu ↦ hz u hu
  have hhigh : ContinuousOn buchstabFunction (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabFunction
  have hpiece : buchstabFunction = (Set.Ici (1 : ℝ)).piecewise
      buchstabFunction (fun _ ↦ 0) := by
    funext u
    by_cases hu : 1 ≤ u
    · simp [hu]
    · simp [Set.piecewise, hu, buchstabFunction, lt_of_not_ge hu]
  rw [hpiece]
  exact hhigh.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici

theorem integrableOn_buchstabLaplace_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 1) :=
    exp_neg_integrableOn_Ioi 1 hs
  apply hexp.mono'
  · have hprod : Measurable (fun u : ℝ ↦
        buchstabFunction u * Real.exp (-s * u)) :=
      measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hprod.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)

private theorem integrableOn_id_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u)) (Set.Ioi 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * t
  have hf : IntegrableOn f (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f, Real.rpow_one, mul_comm]
  have hcomp : IntegrableOn (fun u : ℝ ↦ f (s * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have hscaled : IntegrableOn (fun u : ℝ ↦ s⁻¹ * f (s * u)) (Set.Ioi 0) :=
    Integrable.const_mul hcomp s⁻¹
  have htarget : IntegrableOn (fun u : ℝ ↦
      u * Real.exp (-s * u)) (Set.Ioi 0) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact htarget.mono_set (Set.Ioi_subset_Ioi (by norm_num))

private theorem integrableOn_buchstabLaplace_deriv_integrand {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      -u * buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hmodel := integrableOn_id_mul_exp_neg_mul hs
  apply hmodel.mono'
  · have hm : Measurable (fun u : ℝ ↦
        -u * buchstabFunction u * Real.exp (-s * u)) :=
      (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by linarith : 0 < u)]
    calc
      u * |buchstabFunction u| * Real.exp (-s * u) ≤
          u * 1 * Real.exp (-s * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ = u * Real.exp (-s * u) := by ring

theorem hasDerivAt_buchstabLaplace {s : ℝ} (hs : 0 < s) :
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1 : ℝ),
        -(u * buchstabFunction u * Real.exp (-s * u))) s := by
  let P : ℝ → ℝ → ℝ := fun x u ↦
    buchstabFunction u * Real.exp (-x * u)
  let P' : ℝ → ℝ → ℝ := fun x u ↦
    -u * buchstabFunction u * Real.exp (-x * u)
  let b : ℝ → ℝ := fun u ↦
    u * Real.exp (-(s / 2) * u)
  have hsHalf : 0 < s / 2 := by linarith
  have hnhds : Set.Ioi (s / 2) ∈ nhds s := Ioi_mem_nhds (by linarith)
  have hPmeas : ∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards with x
    have hm : Measurable (P x) := by
      unfold P
      exact measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -x * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hPint : Integrable (P s) (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using integrableOn_buchstabLaplace_integrand hs
  have hP'meas : AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)) := by
    have hm : Measurable (P' s) := by
      unfold P'
      exact (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hbint : Integrable b (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using integrableOn_id_mul_exp_neg_mul hsHalf
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), ‖P' x u‖ ≤ b u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hexp : Real.exp (-x * u) ≤ Real.exp (-(s / 2) * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
    dsimp [P', b]
    calc
      u * |buchstabFunction u| * Real.exp (-x * u) ≤
          u * 1 * Real.exp (-x * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ ≤ u * Real.exp (-(s / 2) * u) := by
        simpa using mul_le_mul_of_nonneg_left hexp hu0
  have hdiff : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), HasDerivAt (P · u) (P' x u) x := by
    filter_upwards with u
    intro x hx
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * u))
        (-u * Real.exp (-x * u)) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x := by
        simpa [mul_neg, neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply hinner.exp.congr_deriv
      ring
    dsimp [P, P']
    have hc := hexp.const_mul (buchstabFunction u)
    apply hc.congr_deriv
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (x₀ := s) (s := Set.Ioi (s / 2)) (bound := b)
    hnhds hPmeas hPint hP'meas hbound hbint hdiff
  change HasDerivAt
    (fun n : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ),
      buchstabFunction u * Real.exp (-n * u))
    (∫ u in Set.Ioi (1 : ℝ),
      -(u * buchstabFunction u * Real.exp (-s * u))) s
  simpa [P, P'] using hmain.2

theorem differentiableOn_buchstabLaplace :
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0) := by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (hasDerivAt_buchstabLaplace (Set.mem_Ioi.mp hs)).differentiableAt

private theorem integrableOn_buchstabShift_mul_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 2) :=
    exp_neg_integrableOn_Ioi 2 hs
  apply hexp.mono'
  · have hm : Measurable (fun u : ℝ ↦
        buchstabFunction (u - 1) * Real.exp (-s * u)) :=
      (measurable_buchstabFunction.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u - 1 := by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one hu1)

private theorem integrableOn_mul_buchstab_mul_exp_deriv {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2) := by
  have hbase := integrableOn_buchstabLaplace_deriv_integrand hs
  have hscaled : IntegrableOn (fun u : ℝ ↦
      s * (-u * buchstabFunction u * Real.exp (-s * u))) (Set.Ioi 1) :=
    Integrable.const_mul hbase s
  have hcongr : IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 1) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact hcongr.mono_set (Set.Ioi_subset_Ioi (by norm_num))

theorem integral_mul_buchstab_mul_exp_Ioi_two {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (2 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      Real.exp (-s * 2) / s +
        (1 / s) * ∫ u in Set.Ioi (2 : ℝ),
          buchstabFunction (u - 1) * Real.exp (-s * u) := by
  let g : ℝ → ℝ := fun u ↦ u * buchstabFunction u
  let g' : ℝ → ℝ := fun u ↦ buchstabFunction (u - 1)
  let e : ℝ → ℝ := fun u ↦ Real.exp (-s * u)
  let e' : ℝ → ℝ := fun u ↦ -s * Real.exp (-s * u)
  have hg : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    exact hasDerivAt_mul_buchstabFunction (Set.mem_Ioi.mp hu)
  have he : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt e (e' u) u := by
    intro u hu
    dsimp [e, e']
    have hinner : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply hinner.exp.congr_deriv
    ring
  have hge' : IntegrableOn (g * e') (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2)
    exact integrableOn_mul_buchstab_mul_exp_deriv hs
  have hg'e : IntegrableOn (g' * e) (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2)
    exact integrableOn_buchstabShift_mul_exp hs
  have hzero : Tendsto (g * e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s * 2))) := by
    have hω2 : ContinuousAt buchstabFunction 2 :=
      continuousOn_buchstabFunction.continuousAt
        (Ici_mem_nhds (by norm_num))
    have hprod : ContinuousAt (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u)) 2 :=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht : Tendsto (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2 * buchstabFunction 2) * Real.exp (-s * 2))) :=
      hprod.tendsto.mono_left inf_le_left
    change Tendsto (fun u : ℝ ↦
      (u * buchstabFunction u) * Real.exp (-s * u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s * 2)))
    simpa [buchstabFunction_eq_inv (u := (2 : ℝ))
      (by norm_num) (by norm_num)] using ht
  have hinfty : Tendsto (g * e) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun u : ℝ ↦
      u ^ (1 : ℝ) * Real.exp (-s * u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u := zero_le_one.trans hu
      change ‖(u * buchstabFunction u) * Real.exp (-s * u)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
      calc
        u * |buchstabFunction u| * Real.exp (-s * u) ≤
            u * 1 * Real.exp (-s * u) := by
          gcongr
          exact abs_buchstabFunction_le_one hu
        _ = u ^ (1 : ℝ) * Real.exp (-s * u) := by
          rw [Real.rpow_one, mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e hzero hinfty
  have hleft : (∫ u in Set.Ioi (2 : ℝ), g u * e' u) =
      -s * ∫ u in Set.Ioi (2 : ℝ), g u * e u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [hleft] at hibp
  dsimp [g, g', e] at hibp ⊢
  have hs0 : s ≠ 0 := hs.ne'
  let A := ∫ u in Set.Ioi (2 : ℝ),
    u * buchstabFunction u * Real.exp (-s * u)
  let B := ∫ u in Set.Ioi (2 : ℝ),
    buchstabFunction (u - 1) * Real.exp (-s * u)
  let E := Real.exp (-s * 2)
  have hAB : s * A = E + B := by
    dsimp [A, B, E]
    linarith [hibp]
  change A = E / s + (1 / s) * B
  calc
    A = (E + B) / s := (eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _ = E / s + (1 / s) * B := by field_simp [hs0]

theorem integral_buchstabShift_mul_exp_Ioi_two {s : ℝ} :
    (∫ u in Set.Ioi (2 : ℝ),
      buchstabFunction (u - 1) * Real.exp (-s * u)) =
      Real.exp (-s) * buchstabLaplace s := by
  let h : ℝ → ℝ := fun u ↦
    buchstabFunction (u - 1) * Real.exp (-s * u)
  calc
    (∫ u in Set.Ioi (2 : ℝ),
        buchstabFunction (u - 1) * Real.exp (-s * u)) =
        ∫ u : ℝ, (Set.Ioi (2 : ℝ)).indicator h u := by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v : ℝ, (Set.Ioi (2 : ℝ)).indicator h (v + 1) := by
      rw [integral_add_right_eq_self]
    _ = ∫ v : ℝ, (Set.Ioi (1 : ℝ)).indicator
        (fun v ↦ Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v))) v := by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : 1 < v
      · rw [Set.indicator_of_mem (show v + 1 ∈ Set.Ioi (2 : ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v + 1 - 1 = v by ring,
          show -s * (v + 1) = -s + (-s * v) by ring, Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v + 1 ∉ Set.Ioi (2 : ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1 : ℝ) by exact hv)]
    _ = ∫ v in Set.Ioi (1 : ℝ), Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v)) := by
      rw [integral_indicator measurableSet_Ioi]
    _ = Real.exp (-s) * buchstabLaplace s := by
      rw [integral_const_mul]
      rfl

theorem integral_mul_buchstab_mul_exp_Ioi_one {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (1 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      (Real.exp (-s) / s) * (1 + buchstabLaplace s) := by
  let q : ℝ → ℝ := fun u ↦
    (u * buchstabFunction u) * Real.exp (-s * u)
  have hq1 : IntegrableOn q (Set.Ioi (1 : ℝ)) := by
    have h := (integrableOn_buchstabLaplace_deriv_integrand hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2 : IntegrableOn q (Set.Ioi (2 : ℝ)) :=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit := intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have hfinite : (∫ u in (1 : ℝ)..2, q u) =
      ∫ u in (1 : ℝ)..2, Real.exp (-s * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (1 : ℝ) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    dsimp [q]
    rw [buchstabFunction_eq_inv hu'.1 hu'.2]
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have hexp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
  have hexp2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 2) := exp_neg_integrableOn_Ioi 2 hs
  have hexpSplit := intervalIntegral.integral_interval_add_Ioi hexp1 hexp2
  have hexpTail (c : ℝ) :
      (∫ u in Set.Ioi c, Real.exp (-s * u)) = Real.exp (-s * c) / s := by
    have h := integral_exp_mul_Ioi (a := -s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [hexpTail 1, hexpTail 2] at hexpSplit
  rw [hfinite] at hsplit
  have htail := integral_mul_buchstab_mul_exp_Ioi_two hs
  rw [integral_buchstabShift_mul_exp_Ioi_two] at htail
  dsimp [q] at hsplit ⊢
  rw [htail] at hsplit
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0] at hexpSplit hsplit ⊢
  nlinarith [hsplit, hexpSplit]

theorem buchstabLaplace_nonneg {s : ℝ} : 0 ≤ buchstabLaplace s := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (buchstabFunction_nonneg (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le

theorem buchstabLaplace_ode {s : ℝ} (hs : 0 < s) :
    s * deriv buchstabLaplace s +
      Real.exp (-s) * (1 + buchstabLaplace s) = 0 := by
  have hd := (hasDerivAt_buchstabLaplace hs).deriv
  rw [integral_neg] at hd
  have htotal := integral_mul_buchstab_mul_exp_Ioi_one hs
  rw [hd, htotal]
  field_simp [hs.ne']
  ring

theorem tendsto_buchstabLaplace_atTop :
    Tendsto buchstabLaplace atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : ℝ ↦ Real.exp (-s))
  · filter_upwards with s
    exact buchstabLaplace_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s := zero_lt_one.trans_le hs1
    have hFint := integrableOn_buchstabLaplace_integrand hs
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
        (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
    have hle : buchstabLaplace s ≤
        ∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u) := by
      apply setIntegral_mono_on hFint hexp measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)
    have heval : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u)) =
        Real.exp (-s) / s := by
      have h := integral_exp_mul_Ioi (a := -s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [heval] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero

theorem one_add_buchstabLaplace_eq_exponentialIntegral {s : ℝ} (hs : 0 < s) :
    1 + buchstabLaplace s = Real.exp
      (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  exact laplace_ode_solution differentiableOn_buchstabLaplace
    (fun x hx ↦ by linarith [buchstabLaplace_nonneg (s := x)])
    (fun x hx ↦ buchstabLaplace_ode hx)
    tendsto_buchstabLaplace_atTop s hs

theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant :
    buchstabLimit = Real.exp (-Real.eulerMascheroniConstant) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hzero : Tendsto (fun s : ℝ ↦ s) l (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have hleft : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l (nhds buchstabLimit) := by
    have hab : Tendsto (fun s : ℝ ↦ s * buchstabLaplace s) l
        (nhds buchstabLimit) :=
      laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
        measurable_buchstabFunction (by norm_num)
        (fun u hu ↦ abs_buchstabFunction_le_one hu)
        tendsto_buchstabFunction_atTop
    have hsum := hzero.add hab
    simpa [mul_add] using hsum
  have hright : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    apply exponentialIntegral_exp_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [one_add_buchstabLaplace_eq_exponentialIntegral hs]
  exact tendsto_nhds_unique hleft hright


end

end ErdosAverageCertificates

end

section

namespace NumberTheoryLean.BuchstabBridge

open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions

theorem plus_eq_buchstabAux {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) = ErdosAverageCertificates.buchstabAux s := by
  apply DelayUniqueness.shifted_unique 1 (fun u => plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact plus_initial (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus, one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u := u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu, one_mul]
    apply congrArg (fun I : ℝ => 1 + I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs

theorem plus_div_eq_buchstabFunction {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) / s = ErdosAverageCertificates.buchstabFunction s := by
  rw [plus_eq_buchstabAux hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm

theorem pair_sum_eq_buchstab (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s + f A s = A * ErdosAverageCertificates.buchstabFunction s := by
  rw [← plus_div_eq_buchstabFunction hs, f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

noncomputable def sieveA : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

theorem sieveA_pos : 0 < sieveA := by unfold sieveA; positivity

theorem sieveA_gt_two : 2 < sieveA := by
  have hgamma : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp : 1 < Real.exp Real.eulerMascheroniConstant := Real.one_lt_exp_iff.mpr hgamma
  unfold sieveA
  linarith

theorem sieveA_normalization : sieveA * Real.exp (-Real.eulerMascheroniConstant) = 2 := by
  unfold sieveA
  rw [mul_assoc, ← Real.exp_add]
  simp

theorem normalized_pair_sum_tendsto_two :
    Tendsto (fun s : ℝ => F sieveA s + f sieveA s) atTop (𝓝 2) := by
  have hlim := ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    sieveA_normalization] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (pair_sum_eq_buchstab sieveA hs).symm

theorem pair_gap_tendsto_zero (A : ℝ) :
    Tendsto (fun s : ℝ => F A s - f A s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b + 1, fun s hs => by linarith⟩
  have hrho := DickmanDecay.rho_tendsto_zero.comp hshift
  have hlim := (hrho.const_mul A).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [gap_identity A hs, div_eq_mul_inv]
  rfl

theorem normalized_F_tendsto_one : Tendsto (F sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.add (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

theorem normalized_f_tendsto_one : Tendsto (f sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.sub (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

end NumberTheoryLean.BuchstabBridge

end

end Erdos970

end OAI


namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.NormalizedDeficits

open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge

noncomputable def lowerDeficit (s : ℝ) : ℝ := 1 - f sieveA s
noncomputable def upperDeficit (s : ℝ) : ℝ := F sieveA s - 1
noncomputable def gap (s : ℝ) : ℝ := F sieveA s - f sieveA s

theorem deficit_sum (s : ℝ) : lowerDeficit s + upperDeficit s = gap s := by
  unfold lowerDeficit upperDeficit gap
  ring

theorem gap_eq_rho {s : ℝ} (hs : 1 ≤ s) : gap s = sieveA * Dickman.rho (s - 1) / s :=
  gap_identity sieveA hs

theorem lowerDeficit_continuous : Continuous lowerDeficit :=
  continuous_const.sub (f_continuous sieveA)

theorem upperDeficit_continuousOn : ContinuousOn upperDeficit (Ici 1) :=
  ((F_continuousOn sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const

theorem gap_continuousOn : ContinuousOn gap (Ici 1) := by
  have h := lowerDeficit_continuous.continuousOn.add upperDeficit_continuousOn
  have heq : gap = fun s => lowerDeficit s + upperDeficit s := funext (fun s => (deficit_sum s).symm)
  rw [heq]
  exact h

theorem gap_pos {s : ℝ} (hs : 1 ≤ s) : 0 < gap s :=
  LinearSieveFunctions.gap_pos sieveA_pos hs

theorem lowerDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * lowerDeficit t) (-upperDeficit (s - 1)) s := by
  convert! (hasDerivAt_id s).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (1 - f sieveA t) = t - t * f sieveA t
    ring
  · simp only [upperDeficit]
    ring

theorem upperDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t * (F sieveA t - 1) = t * F sieveA t - t
    ring
  · simp only [lowerDeficit]
    ring

theorem gap_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * gap t) (-gap (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (F sieveA t - f sieveA t) = t * F sieveA t - t * f sieveA t
    ring
  · simp only [gap]
    ring

theorem lowerDeficit_tendsto_zero : Tendsto lowerDeficit atTop (𝓝 0) := by
  convert! normalized_f_tendsto_one.const_sub 1 using 1
  simp

theorem upperDeficit_tendsto_zero : Tendsto upperDeficit atTop (𝓝 0) := by
  convert! normalized_F_tendsto_one.sub_const 1 using 1
  simp

theorem gap_tendsto_zero : Tendsto gap atTop (𝓝 0) := pair_gap_tendsto_zero sieveA

theorem deficits_pos {s : ℝ} (hs : 1 ≤ s) : 0 < lowerDeficit s ∧ 0 < upperDeficit s := by
  apply PairedDeficitPositivity.paired_pos lowerDeficit_continuous.continuousOn
    upperDeficit_continuousOn ?_ ?_ ?_ (fun _ h => lowerDeficit_mass_deriv h)
    (fun _ h => upperDeficit_mass_deriv h) lowerDeficit_tendsto_zero upperDeficit_tendsto_zero s hs
  · intro t ht
    simp only [lowerDeficit, f_initial sieveA ht.2, sub_zero, zero_lt_one]
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    change 0 < F sieveA t - 1
    rw [F_initial sieveA ht0 (by linarith [ht.2])]
    have h := (lt_div_iff₀ ht0).mpr (show 1 * t < sieveA by linarith [sieveA_gt_two, ht.2])
    linarith
  · intro t ht
    rw [deficit_sum]
    exact gap_pos ht

end NumberTheoryLean.NormalizedDeficits
end
end Erdos970
end OAI


namespace OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
open LinearSieveFunctions BuchstabBridge NormalizedDeficits Dickman DickmanFiniteDecay
noncomputable def benchmark : Bool → ℝ → ℝ
  | false => f sieveA
  | true => F sieveA

@[simp] theorem benchmark_even_below_two {s : ℝ} (hs : s ≤ 2) : benchmark false s=0 :=
  f_initial sieveA hs


end OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp

namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
namespace OAI.Erdos970.ErdosPrimeInputs.MertensStrong
end OAI.Erdos970.ErdosPrimeInputs.MertensStrong
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeAbel
end OAI.Erdos970.ErdosPrimeInputs.PrimeAbel
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
end OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixTail
end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixTail
namespace OAI.Erdos970.ErdosPrimeInputs.StrongChebyshev
end OAI.Erdos970.ErdosPrimeInputs.StrongChebyshev
namespace OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
end OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
namespace OAI.Erdos970.NumberTheoryLean.ActualPrimeHigh
end OAI.Erdos970.NumberTheoryLean.ActualPrimeHigh
namespace OAI.Erdos970.NumberTheoryLean.ActualPrimeQuadrature
end OAI.Erdos970.NumberTheoryLean.ActualPrimeQuadrature
namespace OAI.Erdos970.NumberTheoryLean.BoundaryAnomaly
end OAI.Erdos970.NumberTheoryLean.BoundaryAnomaly
namespace OAI.Erdos970.NumberTheoryLean.BuchstabBridge
end OAI.Erdos970.NumberTheoryLean.BuchstabBridge
namespace OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
end OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
namespace OAI.Erdos970.NumberTheoryLean.DerivativeWeights
end OAI.Erdos970.NumberTheoryLean.DerivativeWeights
namespace OAI.Erdos970.NumberTheoryLean.Dickman
end OAI.Erdos970.NumberTheoryLean.Dickman
namespace OAI.Erdos970.NumberTheoryLean.DickmanDecay
end OAI.Erdos970.NumberTheoryLean.DickmanDecay
namespace OAI.Erdos970.NumberTheoryLean.DickmanFiniteDecay
end OAI.Erdos970.NumberTheoryLean.DickmanFiniteDecay
namespace OAI.Erdos970.NumberTheoryLean.ExponentialMesh
end OAI.Erdos970.NumberTheoryLean.ExponentialMesh
namespace OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
end OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
namespace OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
end OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
namespace OAI.Erdos970.NumberTheoryLean.HighGapResidual
end OAI.Erdos970.NumberTheoryLean.HighGapResidual
namespace OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
end OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
namespace OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
end OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
namespace OAI.Erdos970.NumberTheoryLean.NormalizedPrimeBins
end OAI.Erdos970.NumberTheoryLean.NormalizedPrimeBins
namespace OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
end OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
namespace OAI.Erdos970.NumberTheoryLean.PrimeHistories
end OAI.Erdos970.NumberTheoryLean.PrimeHistories
namespace OAI.Erdos970.NumberTheoryLean.PrimeKilledChain
end OAI.Erdos970.NumberTheoryLean.PrimeKilledChain
namespace OAI.Erdos970.NumberTheoryLean.PrimeRatioBins
end OAI.Erdos970.NumberTheoryLean.PrimeRatioBins
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
end OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltPrefixes
end OAI.Erdos970.NumberTheoryLean.PrimeTiltPrefixes
namespace OAI.Erdos970.NumberTheoryLean.ReferenceAdmission
end OAI.Erdos970.NumberTheoryLean.ReferenceAdmission
namespace OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
end OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
end OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCutoffRecurrence
end OAI.Erdos970.NumberTheoryLean.ReferenceCutoffRecurrence
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
end OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
namespace OAI.Erdos970.NumberTheoryLean.ReferenceEulerRecurrence
end OAI.Erdos970.NumberTheoryLean.ReferenceEulerRecurrence
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
end OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
namespace OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
end OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
namespace OAI.Erdos970.NumberTheoryLean.ReferencePruning
end OAI.Erdos970.NumberTheoryLean.ReferencePruning
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
end OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourceDecomposition
end OAI.Erdos970.NumberTheoryLean.ReferenceSourceDecomposition
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
end OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
end OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
namespace OAI.Erdos970.NumberTheoryLean.SourceNodeCoordinates
end OAI.Erdos970.NumberTheoryLean.SourceNodeCoordinates
namespace OAI.Erdos970.NumberTheoryLean.TransitionKernels
end OAI.Erdos970.NumberTheoryLean.TransitionKernels
namespace OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
end OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
namespace OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
end OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
namespace OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
end OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
namespace OAI.Erdos970.NumberTheoryLean.WeightFutureIntegrals
end OAI.Erdos970.NumberTheoryLean.WeightFutureIntegrals
namespace OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
end OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
section
namespace OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge
open scoped Classical
theorem deficit_offsets_pos {δ : ℝ} (hhalf : δ < 1 / 2)
    (hδA : δ * sieveA < 1) (hδA2 : δ * sieveA < sieveA - 2)
    {s : ℝ} (hs : 1 ≤ s) :
    0 < lowerDeficit s - δ * gap s ∧ 0 < upperDeficit s - δ * gap s := by
  let a : ℝ → ℝ := fun t => lowerDeficit t - δ * gap t
  let c : ℝ → ℝ := fun t => upperDeficit t - δ * gap t
  have ha : ContinuousOn a (Ici 1) :=
    lowerDeficit_continuous.continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hc : ContinuousOn c (Ici 1) :=
    upperDeficit_continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hginit : ∀ t ∈ Icc 1 2, gap t = sieveA / t := by
    intro t ht
    simp only [gap, f_initial sieveA ht.2, sub_zero,
      F_initial sieveA (s := t) (by linarith [ht.1]) (by linarith [ht.2])]
  have hai : ∀ t ∈ Icc 1 2, 0 < a t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : δ * sieveA / t < 1 := (div_lt_one ht0).mpr (lt_of_lt_of_le hδA ht.1)
    dsimp [a, lowerDeficit]
    rw [f_initial sieveA ht.2, hginit t ht]
    have heq : δ * (sieveA / t) = δ * sieveA / t := by ring
    rw [heq]
    linarith
  have hci : ∀ t ∈ Icc 1 2, 0 < c t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : 0 < (sieveA - δ * sieveA - t) / t :=
      div_pos (by linarith [ht.2]) ht0
    dsimp [c, upperDeficit]
    rw [F_initial sieveA ht0 (by linarith [ht.2]), hginit t ht]
    convert! hdiv using 1
    field_simp
    ring
  have hsum : ∀ t, 1 ≤ t → 0 < a t + c t := by
    intro t ht
    have heq : a t + c t = (1 - 2 * δ) * gap t := by
      dsimp [a, c]
      rw [← deficit_sum t]
      ring
    rw [heq]
    exact mul_pos (by linarith) (gap_pos ht)
  have hda : ∀ t, 2 < t → HasDerivAt (fun u => u * a u) (-c (t - 1)) t := by
    intro t ht
    convert! (lowerDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (lowerDeficit u - δ * gap u) = u * lowerDeficit u - δ * (u * gap u)
      ring
    · dsimp [c]
      ring
  have hdc : ∀ t, 2 < t → HasDerivAt (fun u => u * c u) (-a (t - 1)) t := by
    intro t ht
    convert! (upperDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (upperDeficit u - δ * gap u) = u * upperDeficit u - δ * (u * gap u)
      ring
    · dsimp [a]
      ring
  have hla : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using lowerDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  have hlc : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using upperDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  exact PairedDeficitPositivity.paired_pos ha hc hai hci hsum hda hdc hla hlc s hs

theorem deficits_uniform_comparison : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
    ∀ s : ℝ, 1 ≤ s →
      δ * gap s < lowerDeficit s ∧ lowerDeficit s < (1 - δ) * gap s ∧
      δ * gap s < upperDeficit s ∧ upperDeficit s < (1 - δ) * gap s := by
  let δ : ℝ := min 1 (sieveA - 2) / (4 * sieveA)
  have hδpos : 0 < δ := div_pos (lt_min zero_lt_one (sub_pos.mpr sieveA_gt_two))
    (mul_pos (by norm_num) sieveA_pos)
  have heq : δ * sieveA = min 1 (sieveA - 2) / 4 := by
    dsimp [δ]
    field_simp [ne_of_gt sieveA_pos]
  have hδA : δ * sieveA < 1 := by rw [heq]; linarith [min_le_left (1 : ℝ) (sieveA - 2)]
  have hδA2 : δ * sieveA < sieveA - 2 := by
    rw [heq]
    linarith [min_le_right (1 : ℝ) (sieveA - 2), sieveA_gt_two]
  have hhalf : δ < 1 / 2 := by nlinarith [sieveA_gt_two]
  refine ⟨δ, hδpos, hhalf, ?_⟩
  intro s hs
  obtain ⟨ha, hc⟩ := deficit_offsets_pos hhalf hδA hδA2 hs
  have hsum := deficit_sum s
  constructor
  · linarith
  constructor
  · nlinarith
  constructor
  · linarith
  · nlinarith

end OAI.Erdos970.NumberTheoryLean.NormalizedDeficits
end
section
namespace OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open scoped Classical
theorem upperDeficit_mass_deriv_of_one_lt {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  by_cases hs2 : 2 < s
  · exact upperDeficit_mass_deriv hs2
  · have heq : (fun t => t * upperDeficit t) =ᶠ[𝓝 s] (fun t => sieveA - t) := by
      filter_upwards [Ioo_mem_nhds (show 0 < s by linarith) (show s < 3 by linarith)] with t ht
      change t * (F sieveA t - 1) = sieveA - t
      rw [F_initial sieveA ht.1 ht.2.le]
      field_simp [ne_of_gt ht.1]
    have h := ((hasDerivAt_const s sieveA).sub (hasDerivAt_id s)).congr_of_eventuallyEq heq
    convert! h using 1
    simp only [lowerDeficit, f_initial sieveA (s := s - 1) (by linarith), sub_zero, zero_sub]

theorem lowerDeficit_nonneg (s : ℝ) : 0 ≤ lowerDeficit s := by
  by_cases hs : 1 ≤ s
  · exact (deficits_pos hs).1.le
  · simp only [lowerDeficit, f_initial sieveA (by linarith : s ≤ 2), sub_zero, zero_le_one]

end OAI.Erdos970.NumberTheoryLean.DeficitFutureIntegrals
end
section
namespace OAI.Erdos970.NumberTheoryLean.DerivativeWeights
open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits DeficitFutureIntegrals
open scoped Classical
noncomputable def evenInitial (s : ℝ) : ℝ :=
  sieveA * (s / (s - 1) - Real.log (s - 1))

noncomputable def phiEven (s : ℝ) : ℝ :=
  if s ≤ 2 then evenInitial s else s * (lowerDeficit s + upperDeficit (s - 1))

noncomputable def phiOdd (s : ℝ) : ℝ :=
  if s ≤ 3 then sieveA else s * (upperDeficit s + lowerDeficit (s - 1))

theorem phiOdd_initial {s : ℝ} (hs : s ≤ 3) : phiOdd s = sieveA := by
  simp only [phiOdd, if_pos hs]

theorem phiEven_initial {s : ℝ} (hs : s ≤ 2) : phiEven s = evenInitial s := by
  simp only [phiEven, if_pos hs]

theorem phiEven_eq_deficits {s : ℝ} (hs : 2 ≤ s) :
    phiEven s = s * (lowerDeficit s + upperDeficit (s - 1)) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    norm_num [phiEven, evenInitial, lowerDeficit, upperDeficit,
      f_initial, F_initial sieveA (s := 1) (by norm_num) (by norm_num)]
    ring
  · exact if_neg (not_le_of_gt h)

theorem phiOdd_eq_deficits {s : ℝ} (hs : 1 ≤ s) :
    phiOdd s = s * (upperDeficit s + lowerDeficit (s - 1)) := by
  by_cases hs3 : s ≤ 3
  · rw [phiOdd_initial hs3]
    simp only [upperDeficit, lowerDeficit, f_initial sieveA (s := s - 1) (by linarith),
      F_initial sieveA (s := s) (by linarith) hs3]
    field_simp
    ring
  · exact if_neg hs3

theorem phiEven_explicit {s : ℝ} (hs : 1 < s) (hs4 : s ≤ 4) :
    phiEven s = evenInitial s := by
  by_cases hs2 : s ≤ 2
  · exact phiEven_initial hs2
  · rw [phiEven_eq_deficits (by linarith)]
    unfold lowerDeficit upperDeficit evenInitial
    rw [f_first_formula sieveA (by linarith) hs4,
      F_initial sieveA (s := s - 1) (by linarith) (by linarith)]
    field_simp
    ring

theorem hasDerivAt_of_mass {g : ℝ → ℝ} {s v : ℝ} (hs : s ≠ 0)
    (hm : HasDerivAt (fun t => t * g t) v s) :
    HasDerivAt g ((v - g s) / s) s := by
  have heq : g =ᶠ[𝓝 s] (fun t => (t * g t) / t) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    field_simp
  have h := (hm.div (hasDerivAt_id s) hs).congr_of_eventuallyEq heq
  convert! h using 1
  simp only [id_eq, mul_one]
  field_simp

theorem lowerDeficit_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt lowerDeficit (-phiEven s / s ^ 2) s := by
  have h := hasDerivAt_of_mass (by linarith : s ≠ 0) (lowerDeficit_mass_deriv hs)
  convert! h using 1
  rw [phiEven_eq_deficits hs.le]
  field_simp
  ring

theorem upperDeficit_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt upperDeficit (-phiOdd s / s ^ 2) s := by
  have h := hasDerivAt_of_mass (by linarith : s ≠ 0) (upperDeficit_mass_deriv_of_one_lt hs)
  convert! h using 1
  rw [phiOdd_eq_deficits hs.le]
  field_simp
  ring

theorem evenInitial_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt evenInitial (-s / (s - 1) ^ 2 * sieveA) s := by
  have hn : s - 1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) hn).sub
    (((hasDerivAt_id s).sub_const 1).log hn)).const_mul sieveA
  convert! h using 1
  simp only [id_eq, one_mul, mul_one]
  field_simp
  ring

theorem phiEven_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt phiEven (-s / (s - 1) ^ 2 * phiOdd (s - 1)) s := by
  by_cases hs3 : s < 3
  · have heq : phiEven =ᶠ[𝓝 s] evenInitial := by
      filter_upwards [Ioo_mem_nhds hs hs3] with t ht
      exact phiEven_explicit ht.1 (by linarith [ht.2])
    rw [phiOdd_initial (s := s - 1) (by linarith)]
    exact (evenInitial_hasDerivAt hs).congr_of_eventuallyEq heq
  · have hs2 : 2 < s := by linarith
    have hU := (upperDeficit_hasDerivAt (s := s - 1) (by linarith)).comp s
      ((hasDerivAt_id s).sub_const 1)
    have h := (hasDerivAt_id s).mul ((lowerDeficit_hasDerivAt hs2).add hU)
    have heq : phiEven =ᶠ[𝓝 s] (fun t => t * (lowerDeficit t + upperDeficit (t - 1))) := by
      filter_upwards [Ioi_mem_nhds hs2] with t ht
      exact phiEven_eq_deficits ht.le
    have hd := h.congr_of_eventuallyEq heq
    convert! hd using 1
    simp only [id_eq, Pi.add_apply, Function.comp_apply, one_mul, mul_one]
    rw [phiEven_eq_deficits hs2.le]
    field_simp
    ring

theorem phiOdd_hasDerivAt {s : ℝ} (hs : 3 < s) :
    HasDerivAt phiOdd (-s / (s - 1) ^ 2 * phiEven (s - 1)) s := by
  have hA := (lowerDeficit_hasDerivAt (s := s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have h := (hasDerivAt_id s).mul ((upperDeficit_hasDerivAt (by linarith : 1 < s)).add hA)
  have heq : phiOdd =ᶠ[𝓝 s] (fun t => t * (upperDeficit t + lowerDeficit (t - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
    exact phiOdd_eq_deficits ht.le
  have hd := h.congr_of_eventuallyEq heq
  convert! hd using 1
  simp only [id_eq, Pi.add_apply, Function.comp_apply, one_mul, mul_one]
  rw [phiOdd_eq_deficits (by linarith)]
  field_simp
  ring

theorem phiEven_pos {s : ℝ} (hs : 1 < s) : 0 < phiEven s := by
  by_cases hs2 : 2 ≤ s
  · rw [phiEven_eq_deficits hs2]
    exact mul_pos (by linarith) (add_pos (deficits_pos (by linarith)).1
      (deficits_pos (s := s - 1) (by linarith)).2)
  · rw [phiEven_initial (by linarith)]
    unfold evenInitial
    have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
    exact mul_pos sieveA_pos (sub_pos.mpr (lt_trans hlog (div_pos (by linarith) (by linarith))))

theorem phiOdd_pos (s : ℝ) : 0 < phiOdd s := by
  by_cases hs3 : s ≤ 3
  · rw [phiOdd_initial hs3]
    exact sieveA_pos
  · rw [phiOdd_eq_deficits (by linarith)]
    exact mul_pos (by linarith) (add_pos (deficits_pos (by linarith)).2
      (deficits_pos (s := s - 1) (by linarith)).1)

theorem phiEven_continuousAt {s : ℝ} (hs : 1 < s) : ContinuousAt phiEven s :=
  (phiEven_hasDerivAt hs).continuousAt

theorem phiOdd_continuous : Continuous phiOdd := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs3 : s < 3
  · have heq : phiOdd =ᶠ[𝓝 s] (fun _ => sieveA) := by
      filter_upwards [Iio_mem_nhds hs3] with t ht
      exact phiOdd_initial ht.le
    exact continuousAt_const.congr_of_eventuallyEq heq
  · have heq : phiOdd =ᶠ[𝓝 s] (fun t => t * (upperDeficit t + lowerDeficit (t - 1))) := by
      filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
      exact phiOdd_eq_deficits ht.le
    have hcU : ContinuousAt upperDeficit s :=
      (F_continuousAt sieveA (by linarith)).sub continuousAt_const
    have hcA : ContinuousAt (fun t => lowerDeficit (t - 1)) s :=
      (lowerDeficit_continuous.comp (continuous_id.sub continuous_const)).continuousAt
    exact (continuousAt_id.mul (hcU.add hcA)).congr_of_eventuallyEq heq

theorem F_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (F sieveA) (-phiOdd s / s ^ 2) s := by
  by_cases hs1 : 1 < s
  · convert! (upperDeficit_hasDerivAt hs1).add_const 1 using 1
    ext t
    change F sieveA t = (F sieveA t - 1) + 1
    ring
  · have heq : F sieveA =ᶠ[𝓝 s] (fun t => sieveA / t) := by
      filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
      exact F_initial sieveA ht.1 ht.2.le
    have hd := ((hasDerivAt_const s sieveA).div (hasDerivAt_id s) (ne_of_gt hs)).congr_of_eventuallyEq heq
    convert! hd using 1
    rw [phiOdd_initial (by linarith)]
    simp only [id_eq, zero_mul, zero_sub, mul_one]

theorem phiEven_strictAntiOn : StrictAntiOn phiEven (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro s hs
    exact (phiEven_continuousAt hs).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change 1 < s at hs
    rw [(phiEven_hasDerivAt hs).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith)
      (sq_pos_of_pos (by linarith))) (phiOdd_pos _)

theorem phiOdd_antitone : Antitone phiOdd := by
  have htail : AntitoneOn phiOdd (Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3) phiOdd_continuous.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (phiOdd_hasDerivAt hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 3 < s at hs
      rw [(phiOdd_hasDerivAt hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (phiEven_pos (by linarith)).le
  intro x y hxy
  by_cases hy : y ≤ 3
  · rw [phiOdd_initial hy, phiOdd_initial (le_trans hxy hy)]
  · by_cases hx : x ≤ 3
    · rw [phiOdd_initial hx, ← phiOdd_initial (s := 3) le_rfl]
      exact htail (by simp) (le_of_not_ge hy) (le_of_not_ge hy)
    · exact htail (le_of_not_ge hx) (le_of_not_ge hy) hxy

end OAI.Erdos970.NumberTheoryLean.DerivativeWeights
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceWeightDomination ReferenceResidualErrors
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def primeError (c w t : ℝ) : ℝ := Real.exp (-c*Real.sqrt (t*Real.log w))

theorem primeError_pos (c w t : ℝ) : 0 < primeError c w t := Real.exp_pos _

theorem primeError_antitone {c w t s : ℝ} (hc : 0 ≤ c) (hw : 1 < w) (hts : t ≤ s) :
    primeError c w s ≤ primeError c w t := by
  apply Real.exp_le_exp.mpr
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hts (Real.log_pos hw).le)
  nlinarith

theorem divided_error_bound {c C w t : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w) (ht : 2 ≤ t) :
    (C/t)*primeError c w t ≤ (C/2)*primeError c w 2 := by
  apply mul_le_mul (div_le_div_of_nonneg_left hC (by norm_num : (0:ℝ)<2) ht)
    (primeError_antitone hc hw ht) (primeError_pos _ _ _).le (by positivity)

end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
open ReferenceProductErrorBounds
open scoped Classical
noncomputable def powerDecay (M B : ℝ) : ℝ := Real.exp (-M*Real.log B)

theorem powerDecay_pos (M B : ℝ) : 0 < powerDecay M B := Real.exp_pos _

theorem primeError_le_one {c : ℝ} (hc : 0 ≤ c) (w t : ℝ) : primeError c w t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Real.sqrt_nonneg _))

theorem linear_log_cutoff_saving {c d M : ℝ} (hc : 0 < c) (hd : 0 < d) (hM : 0 < M) :
    ∃ K : ℝ,1 ≤ K ∧ ∀ B w : ℝ,1 ≤ B → 1 < w → Real.log B ≤ d*Real.log w →
      primeError c w (K*Real.log B) ≤ powerDecay M B := by
  let q := M/c
  let K := 1+d*q^2
  have hq : 0 < q := div_pos hM hc
  have hK : 1 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg q))
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hK,?_⟩
  intro B w hB hw hcomp
  have hL : 0 ≤ Real.log B := Real.log_nonneg hB
  have hW : 0 ≤ Real.log w := (Real.log_pos hw).le
  have hm := mul_le_mul_of_nonneg_left hcomp (mul_nonneg (sq_nonneg q) hL)
  have hsquare : (q*Real.log B)^2 ≤ (K*Real.log B)*Real.log w := by
    dsimp only [K]
    nlinarith only [hm,mul_nonneg hL hW]
  have harg : 0 ≤ (K*Real.log B)*Real.log w := by positivity
  have hsqrt : q*Real.log B ≤ Real.sqrt ((K*Real.log B)*Real.log w) := by
    nlinarith only [hsquare,Real.sq_sqrt harg,Real.sqrt_nonneg ((K*Real.log B)*Real.log w),mul_nonneg hq.le hL]
  have hcq : c*q=M := by dsimp [q]; field_simp
  have hpay : M*Real.log B ≤ c*Real.sqrt ((K*Real.log B)*Real.log w) := by
    calc
      _ = c*(q*Real.log B) := by rw [← mul_assoc,hcq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hc.le
  change Real.exp (-c*Real.sqrt ((K*Real.log B)*Real.log w)) ≤ Real.exp (-M*Real.log B)
  exact Real.exp_le_exp.mpr (by linarith)

theorem gap_over_linear_cutoff {K L r b : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hb : 0 < b)
    (hbK : b ≤ K*L) (hr : L^2/2 ≤ r) : L/(2*K) ≤ r/b := by
  apply (le_div_iff₀ hb).mpr
  have hm := mul_le_mul_of_nonneg_left hbK (div_nonneg hL (by positivity : 0 ≤ 2*K))
  have he : L/(2*K)*(K*L)=L^2/2 := by field_simp
  rw [he] at hm
  exact hm.trans hr

end OAI.Erdos970.NumberTheoryLean.GlobalResidualScale
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
open _root_.Filter
open scoped Topology
open ReferenceProductErrorBounds ExponentialMesh
open scoped Classical
theorem primeError_two_eq (c w : ℝ) :
    primeError c w 2=Real.exp (-(c*Real.sqrt 2)*Real.sqrt (Real.log w)) := by
  unfold primeError
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferencePruning
open scoped BigOperators
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail
open scoped Classical
noncomputable def survivorProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P,(1-(p : ℝ)⁻¹)

end OAI.Erdos970.NumberTheoryLean.ReferencePruning
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
open _root_.Finset
open ReferencePruning ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.MertensStrong
open scoped Classical
theorem prime_factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1-(p:ℝ)⁻¹ := by
  apply sub_pos.mpr
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem endpoint_card_le_one (P : Finset ℕ) (x : ℝ) :
    (P.filter (fun p : ℕ => (p:ℝ)=x)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have he := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  exact_mod_cast he

end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open scoped Classical
theorem lower_deficit_antitone : Antitone lowerDeficit := by
  have htail : AntitoneOn lowerDeficit (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2) lowerDeficit_continuous.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (lowerDeficit_hasDerivAt hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 2 < s at hs
      rw [(lowerDeficit_hasDerivAt hs).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (phiEven_pos (by linarith)).le) (sq_nonneg _)
  intro x y hxy
  by_cases hy : y ≤ 2
  · simp only [lowerDeficit,f_initial sieveA hy,f_initial sieveA (hxy.trans hy),sub_zero,le_refl]
  · by_cases hx : x ≤ 2
    · have hh := htail (show (2:ℝ) ∈ Ici 2 by norm_num) (le_of_not_ge hy) (le_of_not_ge hy)
      simpa only [lowerDeficit,f_initial sieveA hx,f_initial sieveA (le_refl (2:ℝ)),sub_zero] using hh
    · exact htail (le_of_not_ge hx) (le_of_not_ge hy) hxy

theorem upper_deficit_pos_positive {s : ℝ} (hs : 0 < s) : 0 < upperDeficit s := by
  by_cases hs1 : 1 ≤ s
  · exact (deficits_pos hs1).2
  · change 0 < F sieveA s-1
    rw [F_initial sieveA hs (by linarith)]
    have h : 1 < sieveA/s := (one_lt_div hs).mpr (by linarith [sieveA_gt_two])
    linarith

theorem upper_deficit_antitone : AntitoneOn upperDeficit (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro s hs
    exact ((F_continuousAt sieveA (ne_of_gt hs)).sub continuousAt_const).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact ((F_hasDerivAt hs).sub_const 1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change deriv (fun t => F sieveA t-1) s ≤ 0
    rw [((F_hasDerivAt hs).sub_const 1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (phiOdd_pos s).le) (sq_nonneg _)

end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
open Set
open DerivativeWeights TransitionKernels
open scoped Classical
inductive Side | even | odd deriving DecidableEq

def Side.flip : Side → Side | .even => .odd | .odd => .even

noncomputable def weight : Side → ℝ → ℝ | .even => phiEven | .odd => phiOdd

def Valid : Side → ℝ → Prop
  | .even, s => 198 / 100 ≤ s
  | .odd, s => 95 / 100 ≤ s

theorem valid_pos {i : Side} {s : ℝ} (hs : Valid i s) : 0 < s := by
  cases i <;> dsimp [Valid] at hs <;> linarith

theorem weight_pos {i : Side} {s : ℝ} (hs : Valid i s) : 0 < weight i s := by
  cases i with
  | even => exact phiEven_pos (by dsimp [Valid] at hs; linarith)
  | odd => exact phiOdd_pos s

end OAI.Erdos970.NumberTheoryLean.FinitePathGeometry
end
section
namespace OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
open Set
open DerivativeWeights WeightFutureIntegrals FinitePathGeometry
open scoped Classical
noncomputable def baseRatio : Side → ℝ | .even => 198 / 100 | .odd => 95 / 100

theorem baseRatio_valid (i : Side) : Valid i (baseRatio i) := by cases i <;> exact le_rfl

theorem baseRatio_le {i : Side} {s : ℝ} (hs : Valid i s) : baseRatio i ≤ s := by
  cases i <;> exact hs

theorem weight_antitone {i : Side} {s t : ℝ} (hs : Valid i s) (ht : Valid i t) (hst : s ≤ t) :
    weight i t ≤ weight i s := by
  cases i with
  | even =>
    exact phiEven_strictAntiOn.antitoneOn
      (by change 1 < s; dsimp [Valid] at hs; linarith)
      (by change 1 < t; dsimp [Valid] at ht; linarith) hst
  | odd => exact phiOdd_antitone hst

end OAI.Erdos970.NumberTheoryLean.TwoStepDensityBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualPrimeHigh ActualBoundaryDomain
open SourceNodeCoordinates ReferenceSourceDecomposition ReferenceResidualPointwise ReferenceProductErrorBounds
open ReferenceLocalResidual TwoStepDensityBounds
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.PrimePrefixTail
open scoped Classical
theorem uniform_weight_bound : ∃ W : ℝ,0 < W ∧ ∀ i s,Valid i s → weight i s ≤ W := by
  let W := max (weight .even (baseRatio .even)) (weight .odd (baseRatio .odd))
  refine ⟨W,(weight_pos (baseRatio_valid .even)).trans_le (le_max_left _ _),?_⟩
  intro i s hs
  have h := weight_antitone (baseRatio_valid i) hs (baseRatio_le hs)
  cases i with
  | even => exact h.trans (le_max_left _ _)
  | odd => exact h.trans (le_max_right _ _)

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualSum
end
section
namespace OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ActualPrimeHigh SourceNodeCoordinates
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
def BoundaryDomain : Side → ℝ → Prop
  | .even, r => 4 ≤ r
  | .odd, r => 2 ≤ r

end OAI.Erdos970.NumberTheoryLean.ActualBoundaryDomain
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open Dickman DickmanFiniteDecay
open scoped Classical
noncomputable def benchmark : Side → ℝ → ℝ
  | .even => f sieveA
  | .odd => F sieveA

end OAI.Erdos970.NumberTheoryLean.ReferenceBenchmarkDecay
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge ReferenceBenchmarkDecay
open scoped Classical
noncomputable def parentBenchmark : Side → ℝ → ℝ
  | .even, s => if s ≤ 2 then startingExtension sieveA s else f sieveA s
  | .odd, s => F sieveA s

def ParentDomain : Side → ℝ → Prop
  | .even, s => 1 < s
  | .odd, s => 0 < s

theorem parent_even_eq_starting {s : ℝ} (hs : s ≤ 4) :
    parentBenchmark .even s = startingExtension sieveA s := by
  simp only [parentBenchmark]
  split_ifs with h
  · rfl
  · exact (startingExtension_eq_f sieveA (le_of_lt (lt_of_not_ge h)) hs).symm

theorem parent_even_eq_ordinary {s : ℝ} (hs : 2 ≤ s) :
    parentBenchmark .even s = benchmark .even s := by
  simp only [parentBenchmark,benchmark]
  split_ifs with h
  · exact startingExtension_eq_f sieveA hs (by linarith)
  · rfl

theorem parent_mass_derivative (i : Side) {s : ℝ} (hs : ParentDomain i s) :
    HasDerivAt (fun t => t*parentBenchmark i t) (benchmark i.flip (s-1)) s := by
  cases i with
  | even =>
    change 1 < s at hs
    by_cases hs2 : 2 < s
    · have heq : (fun t => t*parentBenchmark .even t) =ᶠ[𝓝 s] (fun t => t*f sieveA t) := by
        filter_upwards [Ioi_mem_nhds hs2] with t ht
        rw [parent_even_eq_ordinary ht.le]
        rfl
      exact (mass_f_hasDerivAt sieveA hs2).congr_of_eventuallyEq heq
    · have hsle : s ≤ 2 := le_of_not_gt hs2
      have heq : (fun t => t*parentBenchmark .even t) =ᶠ[𝓝 s] (fun t => sieveA*Real.log (t-1)) := by
        filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
        rw [parent_even_eq_starting (by linarith [ht.2] : t ≤ 4)]
        unfold startingExtension
        field_simp [show t ≠ 0 by linarith [ht.1]]
      have hd := ((((hasDerivAt_id s).sub_const 1).log (by linarith : s-1 ≠ 0)).const_mul sieveA)
      have h := hd.congr_of_eventuallyEq heq
      convert! h using 1
      change F sieveA (s-1) = _
      rw [F_initial sieveA (by linarith) (by linarith)]
      simp only [id_eq]
      ring
  | odd =>
    change 0 < s at hs
    by_cases hs2 : 2 < s
    · exact mass_F_hasDerivAt sieveA hs2
    · have hsle : s ≤ 2 := le_of_not_gt hs2
      have heq : (fun t => t*parentBenchmark .odd t) =ᶠ[𝓝 s] (fun _ => sieveA) := by
        filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
        change t*F sieveA t=sieveA
        rw [F_initial sieveA ht.1 ht.2.le]
        field_simp [ne_of_gt ht.1]
      have hd := (hasDerivAt_const s sieveA).congr_of_eventuallyEq heq
      convert! hd using 1
      change f sieveA (s-1)=0
      exact f_initial sieveA (by linarith)

theorem reference_derivative (i : Side) {r b : ℝ} (hb : 0 < b)
    (hdomain : ParentDomain i (r/b)) :
    HasDerivAt (fun x => (parentBenchmark i (r/x)-1)/x)
      (-(benchmark i.flip (r/b-1)-1)/b^2) b := by
  have hrb : 0 < r/b := by cases i <;> simp only [ParentDomain] at hdomain <;> linarith
  have hr : 0 < r := (div_pos_iff.mp hrb).resolve_right (by intro h; linarith [h.2]) |>.1
  have hmass := (parent_mass_derivative i hdomain).sub (hasDerivAt_id (r/b))
  have hcomp := hmass.comp b ((hasDerivAt_const b r).div (hasDerivAt_id b) (ne_of_gt hb))
  have h := hcomp.div_const r
  have heq : (fun x => (parentBenchmark i (r/x)-1)/x) =ᶠ[𝓝 b]
      (fun x => ((r/x)*parentBenchmark i (r/x)-r/x)/r) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    change 0 < x at hx
    field_simp [ne_of_gt hr,ne_of_gt hx]
  have hh := h.congr_of_eventuallyEq heq
  convert! hh using 1
  simp only [zero_mul,mul_one,zero_sub]
  field_simp

end OAI.Erdos970.NumberTheoryLean.ReferenceDifferentiation
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
open _root_.MeasureTheory _root_.Set
open FinitePathGeometry LinearSieveFunctions BuchstabBridge ReferenceBenchmarkDecay
open ReferenceDifferentiation ReferenceAdmission
open scoped Classical
theorem parent_domain_mono (i : Side) {s t : ℝ} (hs : ParentDomain i s) (hst : s ≤ t) :
    ParentDomain i t := by cases i <;> simp only [ParentDomain] at hs ⊢ <;> linarith

theorem positive_gap_of_parent_domain (i : Side) {r b : ℝ} (hb : 0 < b)
    (hs : ParentDomain i (r/b)) : 0 < r := by
  have hrb : 0 < r/b := by cases i <;> simp only [ParentDomain] at hs <;> linarith
  exact ((div_pos_iff.mp hrb).resolve_right (by intro h; linarith [h.2])).1

theorem parent_domain_interval (i : Side) {r b x : ℝ} (hb : 2 ≤ b)
    (hs : ParentDomain i (r/b)) (hx : x ∈ Icc 2 b) : ParentDomain i (r/x) := by
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < b) hs
  exact parent_domain_mono i hs (div_le_div_of_nonneg_left hr.le (by linarith [hx.1]) hx.2)

theorem prospective_integrand_continuousAt (i : Side) {r x : ℝ} (hx : 0 < x)
    (hs : ParentDomain i (r/x)) :
    ContinuousAt (fun t => (benchmark i.flip (r/t-1)-1)/t^2) x := by
  have hmap : ContinuousAt (fun t : ℝ => r/t-1) x :=
    (continuousAt_const.div continuousAt_id (ne_of_gt hx)).sub continuousAt_const
  have hchild : ContinuousAt (fun t => benchmark i.flip (r/t-1)) x := by
    cases i with
    | even =>
      have hF : ContinuousAt (F sieveA) (r/x-1) :=
        F_continuousAt sieveA (by change 1 < r/x at hs; linarith)
      exact hF.comp (f := fun t => r/t-1) hmap
    | odd => exact (f_continuous sieveA).continuousAt.comp hmap
  exact (hchild.sub continuousAt_const).div (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt hx))

theorem prospective_interval_integrable (i : Side) {r b : ℝ} (hb : 2 ≤ b)
    (hs : ParentDomain i (r/b)) :
    IntervalIntegrable (fun x => (benchmark i.flip (r/x-1)-1)/x^2) volume 2 b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hb
  intro x hx
  exact (prospective_integrand_continuousAt i (by linarith [hx.1])
    (parent_domain_interval i hb hs hx)).continuousWithinAt

theorem continuous_reference_cancellation (i : Side) {r b : ℝ} (hb : 2 ≤ b)
    (hs : ParentDomain i (r/b)) :
    (parentBenchmark i (r/2)-1)/2-(parentBenchmark i (r/b)-1)/b-
      (∫ x in (2:ℝ)..b,(benchmark i.flip (r/x-1)-1)/x^2)=0 := by
  have hderiv : ∀ x ∈ uIcc 2 b,
      HasDerivAt (fun t => (parentBenchmark i (r/t)-1)/t)
        (-(benchmark i.flip (r/x-1)-1)/x^2) x := by
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact reference_derivative i (by linarith [hx.1]) (parent_domain_interval i hb hs hx)
  have hint : IntervalIntegrable (fun x => -(benchmark i.flip (r/x-1)-1)/x^2) volume 2 b := by
    convert! (prospective_interval_integrable i hb hs).neg using 1
    funext x
    exact neg_div _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp_rw [neg_div] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceCancellation
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
open _root_.Filter _root_.Set
open scoped Topology
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open scoped Classical
theorem even_abs_deviation (s : ℝ) : |benchmark .even s-1| = lowerDeficit s := by
  have he : benchmark .even s-1 = -lowerDeficit s := by unfold benchmark lowerDeficit; ring
  rw [he,abs_neg,abs_of_nonneg (lowerDeficit_nonneg s)]

theorem odd_abs_deviation {s : ℝ} (hs : 0 < s) : |benchmark .odd s-1| = upperDeficit s :=
  abs_of_pos (upper_deficit_pos_positive hs)

theorem prospective_absolute_monotone (i : Side) {r u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hs : ParentDomain i (r/v)) :
    MonotoneOn (fun x => |benchmark i.flip (r/x-1)-1|) (Icc u v) := by
  have hv : 2 ≤ v := hu.trans huv
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < v) hs
  intro x hx y hy hxy
  have harg : r/y-1 ≤ r/x-1 := sub_le_sub_right
    (div_le_div_of_nonneg_left hr.le (by linarith [hx.1]) hxy) 1
  cases i with
  | even =>
    have hdx := parent_domain_interval .even hv hs ⟨hu.trans hx.1,hx.2⟩
    have hdy := parent_domain_interval .even hv hs ⟨hu.trans hy.1,hy.2⟩
    change 1 < r/x at hdx
    change 1 < r/y at hdy
    change |benchmark .odd (r/x-1)-1| ≤ |benchmark .odd (r/y-1)-1|
    rw [odd_abs_deviation (by linarith),odd_abs_deviation (by linarith)]
    exact upper_deficit_antitone (by change 0 < r/y-1; linarith) (by change 0 < r/x-1; linarith) harg
  | odd =>
    change |benchmark .even (r/x-1)-1| ≤ |benchmark .even (r/y-1)-1|
    rw [even_abs_deviation,even_abs_deviation]
    exact lower_deficit_antitone harg

theorem prospective_signed_monotone (i : Side) {r u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v)
    (hs : ParentDomain i (r/v)) :
    (i=.even → MonotoneOn (fun x => benchmark i.flip (r/x-1)-1) (Icc u v)) ∧
    (i=.odd → AntitoneOn (fun x => benchmark i.flip (r/x-1)-1) (Icc u v)) := by
  have hm := prospective_absolute_monotone i hu huv hs
  cases i with
  | even =>
    refine ⟨?_,by intro h; cases h⟩
    intro _ x hx y hy hxy
    have hp := hm hx hy hxy
    have hxD := parent_domain_interval .even (hu.trans huv) hs ⟨hu.trans hx.1,hx.2⟩
    have hyD := parent_domain_interval .even (hu.trans huv) hs ⟨hu.trans hy.1,hy.2⟩
    change 1 < r/x at hxD
    change 1 < r/y at hyD
    change benchmark .odd (r/x-1)-1 ≤ benchmark .odd (r/y-1)-1
    change |benchmark .odd (r/x-1)-1| ≤ |benchmark .odd (r/y-1)-1| at hp
    rw [odd_abs_deviation (by linarith),odd_abs_deviation (by linarith)] at hp
    exact hp
  | odd =>
    constructor
    · intro h
      cases h
    intro _ x hx y hy hxy
    have hp := hm hx hy hxy
    change |benchmark .even (r/x-1)-1| ≤ |benchmark .even (r/y-1)-1| at hp
    rw [even_abs_deviation,even_abs_deviation] at hp
    change f sieveA (r/y-1)-1 ≤ f sieveA (r/x-1)-1
    unfold lowerDeficit at hp
    linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceDeviationMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DeficitFutureIntegrals DerivativeWeights ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open ReferenceDeviationMonotonicity
open scoped Classical
theorem starting_parent_nonpos {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    parentBenchmark .even s ≤ 0 := by
  rw [parent_even_eq_starting (by linarith)]
  unfold startingExtension
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos sieveA_pos.le (Real.log_nonpos (by linarith) (by linarith))) (by linarith)

theorem even_parent_le_one {s : ℝ} (hs : 1 < s) : parentBenchmark .even s ≤ 1 := by
  by_cases hs2 : 2 ≤ s
  · rw [parent_even_eq_ordinary hs2]
    have h := lowerDeficit_nonneg s
    change 0 ≤ 1-f sieveA s at h
    change f sieveA s ≤ 1
    linarith
  · exact (starting_parent_nonpos hs (le_of_lt (lt_of_not_ge hs2))).trans (by norm_num)

theorem even_parent_abs {s : ℝ} (hs : 1 < s) :
    |parentBenchmark .even s-1| = 1-parentBenchmark .even s := by
  rw [abs_of_nonpos (sub_nonpos.mpr (even_parent_le_one hs))]
  ring

theorem weight_deviation_identity (i : Side) {s : ℝ} (hs : ParentDomain i s) :
    weight i s = s*(|parentBenchmark i s-1|+|benchmark i.flip (s-1)-1|) := by
  cases i with
  | even =>
    change 1 < s at hs
    change phiEven s = s*(|parentBenchmark .even s-1|+|benchmark .odd (s-1)-1|)
    rw [even_parent_abs hs,odd_abs_deviation (by linarith)]
    by_cases hs2 : 2 ≤ s
    · rw [phiEven_eq_deficits hs2,parent_even_eq_ordinary hs2]
      rfl
    · have hsle : s ≤ 2 := le_of_lt (lt_of_not_ge hs2)
      rw [phiEven_initial hsle,parent_even_eq_starting (by linarith)]
      unfold evenInitial startingExtension upperDeficit
      rw [F_initial sieveA (by linarith) (by linarith)]
      field_simp
      ring
  | odd =>
    change 0 < s at hs
    change phiOdd s = s*(|benchmark .odd s-1|+|benchmark .even (s-1)-1|)
    rw [odd_abs_deviation hs,even_abs_deviation]
    by_cases hs1 : 1 ≤ s
    · exact phiOdd_eq_deficits hs1
    · rw [phiOdd_initial (by linarith)]
      unfold upperDeficit lowerDeficit
      rw [F_initial sieveA hs (by linarith),f_initial sieveA (by linarith)]
      field_simp
      ring

theorem valid_parent_domain {i : Side} {s : ℝ} (hs : Valid i s) : ParentDomain i s := by
  cases i <;> simp only [Valid,ParentDomain] at hs ⊢ <;> linarith

theorem source_deviation_sum {i : Side} {s : ℝ} (hs : Valid i s) :
    |parentBenchmark i s-1|+|benchmark i.flip (s-1)-1| ≤ 2*weight i s := by
  have hd := valid_parent_domain hs
  have hpos := valid_pos hs
  have he := weight_deviation_identity i hd
  have hs2 : (1/2:ℝ) ≤ s := by cases i <;> simp only [Valid] at hs <;> linarith
  have hsum : 0 ≤ |parentBenchmark i s-1|+|benchmark i.flip (s-1)-1| := by positivity
  nlinarith

theorem ordinary_deviation_le_parent (i : Side) {s : ℝ} (hs : ParentDomain i s) :
    |benchmark i s-1| ≤ |parentBenchmark i s-1| := by
  cases i with
  | odd => exact le_rfl
  | even =>
    change 1 < s at hs
    rw [even_abs_deviation,even_parent_abs hs]
    by_cases hs2 : 2 ≤ s
    · rw [parent_even_eq_ordinary hs2]
      exact le_rfl
    · have hsle := le_of_lt (lt_of_not_ge hs2)
      have h := starting_parent_nonpos hs hsle
      simp only [lowerDeficit,f_initial sieveA hsle,sub_zero]
      linarith

theorem benchmark_absolute_antitone (i : Side) {s t : ℝ} (hs : ParentDomain i s) (hst : s ≤ t) :
    |benchmark i t-1| ≤ |benchmark i s-1| := by
  cases i with
  | even => rw [even_abs_deviation,even_abs_deviation]; exact lower_deficit_antitone hst
  | odd =>
    change 0 < s at hs
    rw [odd_abs_deviation (hs.trans_le hst),odd_abs_deviation hs]
    exact upper_deficit_antitone hs (hs.trans_le hst) hst

theorem residual_deviations_bound (i : Side) {r b x : ℝ} (hb : 2 ≤ b)
    (hs : Valid i (r/b)) (hx : x ∈ Set.Icc 2 b) :
    |parentBenchmark i (r/b)-1|+|benchmark i (r/2)-1|+
      |benchmark i.flip (r/x-1)-1| ≤ 4*weight i (r/b) := by
  have hd := valid_parent_domain hs
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < b) hd
  have hratio : r/b ≤ r/2 := div_le_div_of_nonneg_left hr.le (by norm_num) hb
  have hboundary := (benchmark_absolute_antitone i hd hratio).trans (ordinary_deviation_le_parent i hd)
  have hmono := prospective_absolute_monotone i (u := 2) le_rfl hb hd
  have hnext := hmono hx (show b ∈ Set.Icc 2 b from ⟨hb,le_rfl⟩) hx.2
  have hsum := source_deviation_sum hs
  have hn := abs_nonneg (benchmark i.flip (r/b-1)-1)
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceWeightDomination
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
open _root_.Set
open FinitePathGeometry LinearSieveFunctions BuchstabBridge NormalizedDeficits DerivativeWeights
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination ReferenceDeviationMonotonicity
open scoped Classical
theorem even_parent_deficit_antitone : AntitoneOn (fun s => 1-parentBenchmark .even s) (Ioi 1) := by
  have hd : ∀ s : ℝ,1 < s → HasDerivAt (parentBenchmark .even)
      ((benchmark .odd (s-1)-parentBenchmark .even s)/s) s := by
    intro s hs
    exact hasDerivAt_of_mass (by linarith) (parent_mass_derivative .even hs)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
  · intro s hs
    exact ((hd s hs).const_sub 1).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    exact ((hd s hs).const_sub 1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change 1 < s at hs
    rw [((hd s hs).const_sub 1).deriv]
    have hu := upper_deficit_pos_positive (s:=s-1) (by linarith)
    have he := even_parent_le_one hs
    have hnum : 0 ≤ benchmark .odd (s-1)-parentBenchmark .even s := by
      change 0 < F sieveA (s-1)-1 at hu
      change 0 ≤ F sieveA (s-1)-parentBenchmark .even s
      linarith
    exact neg_nonpos.mpr (div_nonneg hnum (by linarith))

theorem parent_absolute_antitone (i : Side) {s t : ℝ} (hs : ParentDomain i s) (hst : s ≤ t) :
    |parentBenchmark i t-1| ≤ |parentBenchmark i s-1| := by
  cases i with
  | even =>
    change 1 < s at hs
    rw [even_parent_abs (hs.trans_le hst),even_parent_abs hs]
    exact even_parent_deficit_antitone hs (hs.trans_le hst) hst
  | odd => exact benchmark_absolute_antitone .odd hs hst

theorem interval_deviations_bound (i : Side) {r a b x : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hs : Valid i (r/b)) (hx : x ∈ Icc a b) :
    |parentBenchmark i (r/a)-1|+|parentBenchmark i (r/b)-1|+
      |benchmark i.flip (r/x-1)-1| ≤ 4*weight i (r/b) := by
  have hb : 2 ≤ b := ha.trans hab
  have hd := valid_parent_domain hs
  have hr := positive_gap_of_parent_domain i (by linarith : 0 < b) hd
  have hrat : r/b ≤ r/a := div_le_div_of_nonneg_left hr.le (by linarith) hab
  have hleft := parent_absolute_antitone i hd hrat
  have hmono := prospective_absolute_monotone i (u:=2) le_rfl hb hd
  have hnext := hmono ⟨ha.trans hx.1,hx.2⟩ ⟨hb,le_rfl⟩ hx.2
  have hsum := source_deviation_sum hs
  linarith [abs_nonneg (benchmark i.flip (r/b-1)-1)]

end OAI.Erdos970.NumberTheoryLean.ReferenceParentMonotonicity
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem boundary_parent_eq (i : Side) {r : ℝ} (hr : BoundaryDomain i r) :
    parentBenchmark i (r/2)=benchmark i (r/2) := by
  cases i with
  | even => exact parent_even_eq_ordinary (by change 4 ≤ r at hr; linarith)
  | odd => rfl

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceMertens ReferenceResidualErrors ReferenceIntervalCutoff
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem continuous_interval_cancellation (i : Side) {r a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hs : ParentDomain i (r/b)) :
    (parentBenchmark i (r/a)-1)/a-(parentBenchmark i (r/b)-1)/b-
      (∫ x in a..b,(benchmark i.flip (r/x-1)-1)/x^2)=0 := by
  have hb : 2 ≤ b := ha.trans hab
  have hi : IntervalIntegrable (fun x => (benchmark i.flip (r/x-1)-1)/x^2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x hx
    exact (prospective_integrand_continuousAt i (by linarith [hx.1])
      (parent_domain_interval i hb hs ⟨ha.trans hx.1,hx.2⟩)).continuousWithinAt
  have hd : ∀ x ∈ uIcc a b,HasDerivAt (fun t => (parentBenchmark i (r/t)-1)/t)
      (-(benchmark i.flip (r/x-1)-1)/x^2) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact reference_derivative i (by linarith [hx.1]) (parent_domain_interval i hb hs ⟨ha.trans hx.1,hx.2⟩)
  have hin : IntervalIntegrable (fun x => -(benchmark i.flip (r/x-1)-1)/x^2) volume a b := by
    convert! hi.neg using 1
    funext x
    exact neg_div _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hin
  simp_rw [neg_div] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
open _root_.Set _root_.MeasureTheory _root_.Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel
open scoped Classical
noncomputable def decay (c t : ℝ) : ℝ := Real.exp (-c * Real.sqrt (Real.log t))

end OAI.Erdos970.ErdosPrimeInputs.PrimeErrorDecay
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open _root_.Filter Asymptotics
open scoped Topology
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay
open scoped Classical
lemma exponent_lt_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma lt_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p := by
  rw [lt_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

def PrimeInput7 : Prop := ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))

theorem harmonic_prime_measure [h : Fact PrimeInput7] : PrimeInput7 := h.out

end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.MertensStrong
open _root_.Filter Asymptotics _root_.Finset
open scoped Topology
open PrimeAbel PrimeErrorDecay
open scoped Classical
lemma reciprocal_le_decay {c x : ℝ} (hc : c ≤ 1) (hx : 0 < x) (hlog : 1 ≤ Real.log x) :
    1 / x ≤ decay c x := by
  have hs := Real.sqrt_nonneg (Real.log x)
  have hs2 := Real.sq_sqrt (show 0 ≤ Real.log x by linarith)
  have hsmall : Real.sqrt (Real.log x) ≤ Real.log x := by nlinarith
  have hexp : -Real.log x ≤ -c * Real.sqrt (Real.log x) := by nlinarith
  calc
    1 / x = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx, one_div]
    _ ≤ decay c x := Real.exp_le_exp.mpr hexp

noncomputable def primeProduct (x : ℝ) : ℝ :=
  ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1:ℝ) / p)

def ProductInput7 : Prop := ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      |primeProduct x / (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤
        C * Real.exp (-c * Real.sqrt (Real.log x))

theorem prime_product_strong [h : Fact ProductInput7] : ProductInput7 := h.out

end OAI.Erdos970.ErdosPrimeInputs.MertensStrong
end
section
namespace OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
open _root_.Finset
open StrongChebyshev PrimeAbel PrimeEndpoints PrimeErrorDecay HarmonicPrimeMeasure
open scoped Classical
noncomputable def primesBetween (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p => a < (p : ℝ))

end OAI.Erdos970.ErdosPrimeInputs.PrimePrefixMass
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
open _root_.Finset
open ReferencePruning ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.MertensStrong
open scoped Classical
noncomputable def availablePrimes (a x : ℝ) (closed : Bool) : Finset ℕ :=
  (primesBetween a x).filter (fun p => closed=true ∨ (p:ℝ)<x)

noncomputable def availableProduct (a x : ℝ) (closed : Bool) : ℝ :=
  survivorProduct (availablePrimes a x closed)

@[simp] theorem availablePrimes_closed (a x : ℝ) : availablePrimes a x true=primesBetween a x := by
  simp [availablePrimes]

theorem primeProduct_eq_survivor (x : ℝ) : primeProduct x=survivorProduct (Nat.primesLE ⌊x⌋₊) := by
  have he : (Ioc 0 ⌊x⌋₊).filter Nat.Prime=Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hpx⟩,hp⟩
      exact ⟨hpx,hp⟩
    · rintro ⟨hpx,hp⟩
      exact ⟨⟨hp.pos,hpx⟩,hp⟩
  unfold primeProduct survivorProduct
  rw [he]
  simp only [one_div]

theorem actual_primeProduct_pos (x : ℝ) : 0 < primeProduct x := by
  rw [primeProduct_eq_survivor]
  exact Finset.prod_pos (fun p hp => prime_factor_pos (Nat.mem_primesLE.mp hp).2)

theorem availableProduct_pos (a x : ℝ) (closed : Bool) : 0 < availableProduct a x closed := by
  unfold availableProduct survivorProduct
  apply Finset.prod_pos
  intro p hp
  exact prime_factor_pos (Nat.mem_primesLE.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2

theorem primesBetween_eq_sdiff {a x : ℝ} (ha : 0 ≤ a) :
    primesBetween a x=Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
  ext p
  simp only [primesBetween,Finset.mem_filter,Finset.mem_sdiff,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpx,hp⟩,hap⟩
    refine ⟨⟨hpx,hp⟩,?_⟩
    intro hpa
    have h : (p:ℝ) ≤ a := (Nat.le_floor_iff ha).mp hpa.1
    linarith
  · rintro ⟨⟨hpx,hp⟩,hnot⟩
    refine ⟨⟨hpx,hp⟩,?_⟩
    by_contra hn
    exact hnot ⟨(Nat.le_floor_iff ha).mpr (le_of_not_gt hn),hp⟩

theorem closed_product_ratio {a x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) :
    availableProduct a x true=primeProduct x/primeProduct a := by
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hpa,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpa.trans (Nat.floor_mono hax),hp⟩
  apply (eq_div_iff (ne_of_gt (actual_primeProduct_pos a))).mpr
  rw [availableProduct,availablePrimes_closed,primesBetween_eq_sdiff ha,
    primeProduct_eq_survivor,primeProduct_eq_survivor]
  exact Finset.prod_sdiff hsub

theorem endpoint_product_factor {a x : ℝ} (hx : 0 ≤ x) :
    availableProduct a x true = availableProduct a x false ∨
    availableProduct a x true = availableProduct a x false*(1-x⁻¹) := by
  let P := primesBetween a x
  have hpx : ∀ p ∈ P,(p:ℝ) ≤ x := by
    intro p hp
    exact (Nat.le_floor_iff hx).mp (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
  have hfilter : P.filter (fun p : ℕ => ¬(p:ℝ)<x)=P.filter (fun p : ℕ => (p:ℝ)=x) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hn⟩
      exact ⟨hp,le_antisymm (hpx p hp) (le_of_not_gt hn)⟩
    · rintro ⟨hp,he⟩
      exact ⟨hp,by rw [he]; exact lt_irrefl _⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => (p:ℝ)<x) (fun p => 1-(p:ℝ)⁻¹)
  rw [hfilter] at hprod
  have hbd : (∏ p ∈ P.filter (fun p : ℕ => (p:ℝ)=x),(1-(p:ℝ)⁻¹)) =
      (1-x⁻¹)^(P.filter (fun p : ℕ => (p:ℝ)=x)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hbd] at hprod
  have hopen : availableProduct a x false=survivorProduct (P.filter (fun p : ℕ => (p:ℝ)<x)) := by
    simp only [availableProduct,availablePrimes,Bool.false_eq_true,false_or,P]
  have hclosed : availableProduct a x true=survivorProduct P := by
    simp only [availableProduct,availablePrimes_closed,P]
  have hcard := endpoint_card_le_one P x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hzero | hone
  · left
    rw [hzero,pow_zero,mul_one] at hprod
    exact hclosed.trans (hprod.symm.trans hopen.symm)
  · right
    rw [hone,pow_one] at hprod
    rw [hclosed,hopen]
    exact hprod.symm

theorem endpoint_relative_bound {a x : ℝ} (hx : 2 ≤ x) :
    |availableProduct a x false/availableProduct a x true-1| ≤ 2/x := by
  have hc := availableProduct_pos a x true
  have ho := availableProduct_pos a x false
  rcases endpoint_product_factor (a:=a) (by linarith : 0 ≤ x) with he | he
  · rw [he,div_self (ne_of_gt ho),sub_self,abs_zero]
    positivity
  · have hx0 : 0 < x := by linarith
    have hx1 : x⁻¹ ≤ 1/2 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hx
    have hfac : 0 < 1-x⁻¹ := by linarith
    have hratio : availableProduct a x false/availableProduct a x true-1=x⁻¹/(1-x⁻¹) := by
      rw [he,div_mul_eq_div_div,div_self (ne_of_gt ho)]
      rw [div_sub_one (ne_of_gt hfac)]
      congr 1
      ring
    rw [hratio,abs_of_nonneg (div_nonneg (inv_nonneg.mpr hx0.le) hfac.le)]
    apply (div_le_iff₀ hfac).mpr
    have hsmall : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    rw [div_eq_mul_inv]
    nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceProductsBasics
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
open _root_.MeasureTheory _root_.Set _root_.Finset
open FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation
open ReferenceDeviationMonotonicity ReferenceWeightDomination ActualPrimeQuadrature
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem source_weighted_quadrature : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ u v b r : ℝ,2 ≤ u → u ≤ v → v ≤ b → ∀ i : Side,
      Valid i (r/b) → ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc u v →
        |(∑ p ∈ Nat.primesLE ⌊w^v⌋₊,if primeExponent w p ∈ J then
          (p:ℝ)⁻¹*(benchmark i.flip (r/primeExponent w p-1)-1)/primeExponent w p else 0)-
          ∫ x in J,(benchmark i.flip (r/x-1)-1)/x^2| ≤
          (C*weight i (r/b)/u)*Real.exp (-c*Real.sqrt (u*Real.log w)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := actual_weighted_prime_quadrature hprime.out
  refine ⟨c,4*C,w₀,hc,by positivity,hw₀,?_⟩
  intro w hw u v b r hu huv hvb i hs J hJ hsub
  have hb : 2 ≤ b := hu.trans (huv.trans hvb)
  have hparent := valid_parent_domain hs
  have hvdom : ParentDomain i (r/v) := parent_domain_interval i hb hparent ⟨hu.trans huv,hvb⟩
  let g : ℝ → ℝ := fun x => benchmark i.flip (r/x-1)-1
  have hmono : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v) := by
    have hm := prospective_signed_monotone i hu huv hvdom
    cases i with
    | even => exact Or.inl (hm.1 rfl)
    | odd => exact Or.inr (hm.2 rfl)
  have hbound : ∀ x ∈ Icc u v,|g x| ≤ 4*weight i (r/b) := by
    intro x hx
    have hh := residual_deviations_bound i hb hs ⟨hu.trans hx.1,hx.2.trans hvb⟩
    have hp := abs_nonneg (parentBenchmark i (r/b)-1)
    have hbnd := abs_nonneg (benchmark i (r/2)-1)
    dsimp only [g]
    linarith
  have hq := h w hw u v hu huv (4*weight i (r/b)) (by have hp := weight_pos hs; positivity)
    g hmono hbound J hJ hsub
  calc
    _ ≤ (C*(4*weight i (r/b))/u)*Real.exp (-c*Real.sqrt (u*Real.log w)) := hq
    _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.ReferenceWeightedQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
open FinitePathGeometry ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def childRatio (w r : ℝ) (p : ℕ) : ℝ := r / primeExponent w p - 1

noncomputable def capGuard (closed : Bool) (cap x : ℝ) : Prop :=
  if closed then x ≤ cap else x < cap

end OAI.Erdos970.NumberTheoryLean.PrimeTiltGeometry
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeHistories
open FinitePathGeometry PrimeTiltGeometry PrimeTiltPrefixes
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
structure Node where
  side : Side
  ratio : ℝ
  gap : ℝ
  cutoff : ℝ
  closed : Bool

end OAI.Erdos970.NumberTheoryLean.PrimeHistories
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
noncomputable def highInterval (b : ℝ) (closed : Bool) : Set ℝ :=
  {x | 2<x ∧ capGuard closed b x}

theorem highInterval_orderConnected (b : ℝ) (closed : Bool) : (highInterval b closed).OrdConnected := by
  cases closed
  · exact ordConnected_Ioo
  · exact ordConnected_Ioc

theorem highInterval_subset (b : ℝ) (closed : Bool) : highInterval b closed ⊆ Icc 2 b := by
  intro x hx
  refine ⟨hx.1.le,?_⟩
  cases closed
  · exact hx.2.le
  · exact hx.2

theorem highInterval_integral {b : ℝ} (hb : 2 ≤ b) (closed : Bool) (F : ℝ → ℝ) :
    (∫ x in highInterval b closed,F x)=∫ x in (2:ℝ)..b,F x := by
  cases closed
  · change (∫ x in Ioo 2 b,F x)=_
    rw [← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hb]
  · exact (intervalIntegral.integral_of_le hb).symm

end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def primeInterval (a b : ℝ) (closed : Bool) : Set ℝ :=
  {x | a<x ∧ capGuard closed b x}

noncomputable def rebase (z : Node) (a : ℝ) : Node :=
  {z with ratio := z.gap/a,cutoff := a,closed := true}

theorem primeInterval_orderConnected (a b : ℝ) (closed : Bool) : (primeInterval a b closed).OrdConnected := by
  cases closed
  · exact ordConnected_Ioo
  · exact ordConnected_Ioc

theorem primeInterval_subset (a b : ℝ) (closed : Bool) : primeInterval a b closed ⊆ Icc a b := by
  intro x hx
  refine ⟨hx.1.le,?_⟩
  cases closed
  · exact hx.2.le
  · exact hx.2

theorem primeInterval_integral {a b : ℝ} (hab : a ≤ b) (closed : Bool) (F : ℝ → ℝ) :
    (∫ x in primeInterval a b closed,F x)=∫ x in a..b,F x := by
  cases closed
  · change (∫ x in Ioo a b,F x)=_
    rw [← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hab]
  · exact (intervalIntegral.integral_of_le hab).symm

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
open _root_.Set _root_.Finset
open FinitePathGeometry PrimeTiltGeometry PrimeTiltPrefixes PrimeHistories
open PrimeRatioBins NormalizedPrimeBins PrimeKilledChain
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
def Consistent (z : Node) : Prop := z.cutoff = z.gap/z.ratio

end OAI.Erdos970.NumberTheoryLean.PrimeBinMembership
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem ratio_eq_gap_div_cutoff {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 0 < z.cutoff) : z.ratio=z.gap/z.cutoff := by
  have he := (eq_div_iff (ne_of_gt (valid_pos hs))).mp hz
  apply (eq_div_iff (ne_of_gt hb)).mpr
  nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem rebase_invariants {z : Node} (hs : Valid z.side z.ratio) (hr : 0 < z.gap) (hz : Consistent z)
    {a : ℝ} (ha : 0 < a) (hab : a ≤ z.cutoff) :
    Valid (rebase z a).side (rebase z a).ratio ∧ Consistent (rebase z a) := by
  have hb : 0 < z.cutoff := ha.trans_le hab
  have hrat := ratio_eq_gap_div_cutoff hs hz hb
  have hdiv := div_le_div_of_nonneg_left hr.le ha hab
  rw [← hrat] at hdiv
  constructor
  · change Valid z.side (z.gap/a)
    cases hi : z.side <;> simp only [hi,Valid] at hs ⊢ <;> linarith
  · change a=z.gap/(z.gap/a)
    field_simp

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
open _root_.Filter Asymptotics
open scoped Topology
open ReferenceProductsBasics ErdosPrimeInputs.MertensStrong
open scoped Classical
noncomputable def normalization (w : ℝ) : ℝ :=
  Real.exp (-Real.eulerMascheroniConstant)/(Real.log w*primeProduct w)

noncomputable def referenceProduct (w b : ℝ) (closed : Bool) : ℝ :=
  availableProduct w (w^b) closed

theorem normalization_pos {w : ℝ} (hw : 1 < w) : 0 < normalization w :=
  div_pos (Real.exp_pos _) (mul_pos (Real.log_pos hw) (actual_primeProduct_pos w))

theorem closed_normalized_identity {w b : ℝ} (hw : 1 < w) (hb : 1 ≤ b) :
    referenceProduct w b true/(normalization w/b)=
      primeProduct (w^b)/(Real.exp (-Real.eulerMascheroniConstant)/Real.log (w^b)) := by
  have hw0 : 0 < w := by linarith
  have hb0 : 0 < b := by linarith
  have hwb : w ≤ w^b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw.le hb
  rw [referenceProduct,closed_product_ratio hw0.le hwb,normalization,Real.log_rpow hw0]
  field_simp [ne_of_gt (actual_primeProduct_pos w),ne_of_gt (Real.log_pos hw),ne_of_gt hb0]

theorem exp_error_mono_rate {c₁ c₂ t : ℝ} (hc : c₂ ≤ c₁) :
    Real.exp (-c₁*Real.sqrt t) ≤ Real.exp (-c₂*Real.sqrt t) :=
  Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg t])

end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceMertens
open _root_.Filter Asymptotics
open scoped Topology
open ReferenceProductsBasics ErdosPrimeInputs.MertensStrong
open scoped Classical
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem reference_product_strong : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ b : ℝ,2 ≤ b → ∀ closed : Bool,
      |referenceProduct w b closed/(normalization w/b)-1| ≤
        C*Real.exp (-c*Real.sqrt (b*Real.log w)) := by
  obtain ⟨c,C,x₀,hc,hC,hx₀,hprod⟩ := prime_product_strong
  let c' := min c 1
  let W := max x₀ (Real.exp 1)
  have hc' : 0 < c' := lt_min hc zero_lt_one
  refine ⟨c',3*C+2,W,hc',by positivity,
    (by have hh := le_max_left x₀ (Real.exp 1); dsimp [W]; linarith),?_⟩
  intro w hw b hb closed
  have hwX : x₀ ≤ w := (le_max_left _ _).trans hw
  have hwE : Real.exp 1 ≤ w := (le_max_right _ _).trans hw
  have hw1 : 1 < w := by linarith [hx₀.trans hwX]
  have hw0 : 0 < w := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hxw : w ≤ w^b := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw1.le hb1
  have hx2 : 2 ≤ w^b := (hx₀.trans hwX).trans hxw
  have hx0 : 0 < w^b := Real.rpow_pos_of_pos hw0 b
  have hlog : 1 ≤ Real.log (w^b) := by
    have hh := Real.log_le_log (Real.exp_pos 1) (hwE.trans hxw)
    simpa only [Real.log_exp] using hh
  let E := Real.exp (-c'*Real.sqrt (b*Real.log w))
  have hEpos : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (Real.sqrt_nonneg _))
  have hclosed : |referenceProduct w b true/(normalization w/b)-1| ≤ C*E := by
    rw [closed_normalized_identity hw1 hb1]
    have h := hprod (w^b) (hwX.trans hxw)
    have hm := exp_error_mono_rate (t:=Real.log (w^b)) (min_le_left c 1)
    rw [Real.log_rpow hw0] at h hm ⊢
    exact h.trans (mul_le_mul_of_nonneg_left hm hC.le)
  cases closed with
  | true => exact hclosed.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 3*C+2) hEpos.le)
  | false =>
    let D := normalization w/b
    let q := referenceProduct w b true/D
    let k := referenceProduct w b false/referenceProduct w b true
    have hD : 0 < D := div_pos (normalization_pos hw1) hb0
    have hP : 0 < referenceProduct w b true := availableProduct_pos _ _ _
    have hq0 : 0 < q := div_pos hP hD
    have hq : q ≤ C+1 := by
      have hh := (abs_le.mp hclosed).2
      have hh' := mul_le_mul_of_nonneg_left hE1 hC.le
      dsimp only [q,D]
      linarith
    have hk : |k-1| ≤ 2/(w^b) := endpoint_relative_bound hx2
    have hrec : 1/(w^b) ≤ E := by
      have h := ErdosPrimeInputs.MertensStrong.reciprocal_le_decay (min_le_right c 1) hx0 hlog
      simpa only [E,ErdosPrimeInputs.PrimeErrorDecay.decay,Real.log_rpow hw0] using h
    have heq : referenceProduct w b false/D=k*q := by
      dsimp only [k,q]
      field_simp
    change |referenceProduct w b false/D-1| ≤ (3*C+2)*E
    rw [heq]
    calc
      _ = |(k-1)*q+(q-1)| := by congr 1; ring
      _ ≤ |(k-1)*q|+|q-1| := abs_add_le _ _
      _ = |k-1| *q+|q-1| := by rw [abs_mul,abs_of_pos hq0]
      _ ≤ (2/(w^b))*(C+1)+C*E :=
        add_le_add (mul_le_mul hk hq hq0.le (by positivity)) hclosed
      _ ≤ 2*E*(C+1)+C*E := by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ C+1)
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrec (by norm_num : (0:ℝ) ≤ 2)
      _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.ReferenceMertens
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
open _root_.Finset
open FinitePathGeometry PrimeTiltGeometry ReferenceAdmission ReferencePruning ReferenceProductsBasics
open ReferenceMertens ReferenceCutoffRecurrence
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass
open scoped Classical
noncomputable def sourcePrimes (w b : ℝ) (closed : Bool) : Finset ℕ := availablePrimes w (w^b) closed

noncomputable def highPrimes (w b : ℝ) (closed : Bool) : Finset ℕ :=
  (sourcePrimes w b closed).filter (fun p => w^(2:ℝ)<(p:ℝ))

theorem availablePrimes_membership {a x : ℝ} (hx : 0 ≤ x) (closed : Bool) (p : ℕ) :
    p ∈ availablePrimes a x closed ↔ p.Prime ∧ a<(p:ℝ) ∧ (if closed then (p:ℝ) ≤ x else (p:ℝ)<x) := by
  simp only [availablePrimes,primesBetween,Finset.mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hx]
  cases closed
  · simp only [Bool.false_eq_true,false_or,ite_false]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,ha⟩,hx⟩
      exact ⟨hp,ha,hx⟩
    · rintro ⟨hp,ha,hx⟩
      exact ⟨⟨⟨hx.le,hp⟩,ha⟩,hx⟩
  · simp only [true_or,ite_true,and_true]
    tauto

theorem sourcePrimes_membership {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ sourcePrimes w b closed ↔ p.Prime ∧ 1<primeExponent w p ∧ capGuard closed b (primeExponent w p) := by
  rw [sourcePrimes,availablePrimes_membership (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le]
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · exact (lt_exponent_iff hw hp0).mpr (by simpa only [Real.rpow_one] using hlo)
    · cases closed with
      | false => exact (exponent_lt_iff hw hp0).mpr hhi
      | true => exact (exponent_le_iff hw hp0).mpr hhi
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · simpa only [Real.rpow_one] using (lt_exponent_iff hw hp0).mp hlo
    · cases closed with
      | false => exact (exponent_lt_iff hw hp0).mp hhi
      | true => exact (exponent_le_iff hw hp0).mp hhi

theorem highPrimes_membership {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ highPrimes w b closed ↔ p.Prime ∧ 2<primeExponent w p ∧ capGuard closed b (primeExponent w p) := by
  rw [highPrimes,Finset.mem_filter,sourcePrimes_membership hw]
  constructor
  · rintro ⟨⟨hp,_hlo,hcap⟩,hhi⟩
    exact ⟨hp,(lt_exponent_iff hw (by exact_mod_cast hp.pos)).mpr hhi,hcap⟩
  · rintro ⟨hp,hhi,hcap⟩
    exact ⟨⟨hp,by linarith,hcap⟩,(lt_exponent_iff hw (by exact_mod_cast hp.pos)).mp hhi⟩

end OAI.Erdos970.NumberTheoryLean.ReferenceSourcePrimeSets
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def boundaryProductError (w : ℝ) (z : Node) : ℝ :=
  (referenceProduct w 2 true-normalization w/2)*(benchmark z.side (z.gap/2)-1)

noncomputable def parentProductError (w : ℝ) (z : Node) : ℝ :=
  (referenceProduct w z.cutoff z.closed-normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)

noncomputable def primeProductError (w : ℝ) (z : Node) : ℝ :=
  ∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
    (referenceProduct w (primeExponent w p) false-normalization w/primeExponent w p)*
    (benchmark z.side.flip (childRatio w z.gap p)-1)

noncomputable def quadratureError (w : ℝ) (z : Node) : ℝ :=
  (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
    (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p)-
  ∫ x in highInterval z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2

theorem actual_continuous_zero (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 2 ≤ z.cutoff) (hdom : BoundaryDomain z.side z.gap) :
    (normalization w/2)*(benchmark z.side (z.gap/2)-1)-
      (normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)-
      normalization w*(∫ x in highInterval z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2)=0 := by
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hd : ParentDomain z.side (z.gap/z.cutoff) := by rw [← hr]; exact valid_parent_domain hs
  have hc := continuous_reference_cancellation z.side hb hd
  rw [boundary_parent_eq z.side hdom,← hr] at hc
  rw [highInterval_integral hb]
  have hm := congrArg (fun t : ℝ => normalization w*t) hc
  convert! hm using 1 <;> ring

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceWeightDomination ReferenceResidualErrors
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem finite_product_error_bounds {c C w : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w)
    (hP : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/t)*primeError c w t)
    {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z) (hb : 2 ≤ z.cutoff) :
    |boundaryProductError w z| ≤ 2*C*weight z.side z.ratio*primeError c w 2 ∧
    |parentProductError w z| ≤ 2*C*weight z.side z.ratio*primeError c w 2 ∧
    |primeProductError w z| ≤ (2*C*weight z.side z.ratio*primeError c w 2)*
      (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹) := by
  have hφ := weight_pos hs
  have hE := primeError_pos c w 2
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hD := residual_deviations_bound z.side hb hs' ⟨hb,le_rfl⟩
  rw [← hr] at hD
  have hparent : |parentBenchmark z.side z.ratio-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (benchmark z.side (z.gap/2)-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hboundary : |benchmark z.side (z.gap/2)-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hscale : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/2)*primeError c w 2 := by
    intro t ht closed
    exact (hP t ht closed).trans (divided_error_bound hc hC hw ht)
  constructor
  · unfold boundaryProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale 2 le_rfl true) hboundary (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  constructor
  · unfold parentProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale z.cutoff hb z.closed) hparent (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  · unfold primeProductError
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_hprime,hxp,hcap⟩ := (highPrimes_membership hw z.cutoff z.closed p).mp hp
    have hxb : primeExponent w p ≤ z.cutoff := by
      cases hcl : z.closed with
      | false => have h : primeExponent w p < z.cutoff := by simpa [capGuard,hcl] using hcap
                 exact h.le
      | true => simpa [capGuard,hcl] using hcap
    have hchild0 := residual_deviations_bound z.side hb hs' ⟨hxp.le,hxb⟩
    rw [← hr] at hchild0
    have hchild : |benchmark z.side.flip (childRatio w z.gap p)-1| ≤ 4*weight z.side z.ratio := by
      unfold childRatio
      linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (benchmark z.side (z.gap/2)-1)]
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
    have hleft := mul_le_mul_of_nonneg_left (hscale (primeExponent w p) hxp.le false)
      (inv_nonneg.mpr (Nat.cast_nonneg p))
    have h := mul_le_mul hleft hchild (abs_nonneg _) (by positivity)
    convert! h using 1
    ring

end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrorBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeTiltGeometry ReferenceAdmission ReferencePruning
open ReferenceSourcePrimeSets ReferenceEulerRecurrence ReferenceMertens ReferenceDifferentiation
open ReferenceBenchmarkDecay ReferenceCancellation BoundaryAnomaly
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def sourceResidual (w : ℝ) (z : Node) : ℝ :=
  referenceProduct w 2 true*(benchmark z.side (z.gap/2)-1)-
    referenceProduct w z.cutoff z.closed*(parentBenchmark z.side z.ratio-1)-
    ∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
      (benchmark z.side.flip (childRatio w z.gap p)-1)

end OAI.Erdos970.NumberTheoryLean.ReferenceLocalResidual
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
open _root_.Finset _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry ActualBoundaryDomain
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem residual_error_identity (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 2 ≤ z.cutoff) (hdom : BoundaryDomain z.side z.gap) :
    sourceResidual w z=boundaryProductError w z-parentProductError w z-primeProductError w z-
      normalization w*quadratureError w z := by
  have hc := actual_continuous_zero w hs hz hb hdom
  have hp : (∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
        (benchmark z.side.flip (childRatio w z.gap p)-1))=
      primeProductError w z+normalization w*(∑ p ∈ highPrimes w z.cutoff z.closed,(p:ℝ)⁻¹*
        (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p) := by
    rw [primeProductError,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _hp
    ring
  unfold sourceResidual boundaryProductError parentProductError quadratureError
  rw [hp]
  nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceResidualQuadrature ReferenceHighIntervals
open scoped Classical
theorem residual_abs_triangle (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    (hb : 2 ≤ z.cutoff) (hdom : BoundaryDomain z.side z.gap) :
    |sourceResidual w z| ≤ |boundaryProductError w z|+|parentProductError w z|+
      |primeProductError w z|+|normalization w*quadratureError w z| := by
  rw [residual_error_identity w hs hz hb hdom]
  have h1 := abs_sub (boundaryProductError w z-parentProductError w z-primeProductError w z)
    (normalization w*quadratureError w z)
  have h2 := abs_sub (boundaryProductError w z-parentProductError w z) (primeProductError w z)
  have h3 := abs_sub (boundaryProductError w z) (parentProductError w z)
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
open _root_.Filter
open scoped Topology
open ReferenceProductsBasics ReferenceMertens
open scoped Classical
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem normalization_eventually_bounded : ∀ᶠ w : ℝ in atTop,1/2 ≤ normalization w ∧ normalization w ≤ 2 := by
  obtain ⟨c,C,W,hc,hC,hW,he⟩ := ErdosPrimeInputs.MertensStrong.prime_product_strong
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc)).const_mul C
  have hsmall := ht.eventually (Iio_mem_nhds (show C * 0 < 1/2 by simp))
  filter_upwards [hsmall,eventually_ge_atTop W] with w hw hW'
  simp only [Function.comp_apply] at hw
  have h := he w hW'
  let q := ErdosPrimeInputs.MertensStrong.primeProduct w / (Real.exp (-Real.eulerMascheroniConstant)/Real.log w)
  have hq : |q-1| < 1/2 := h.trans_lt (by simpa only [neg_mul] using hw)
  have hlims := abs_lt.mp hq
  have hpos : 0 < q := by linarith
  have hn : normalization w = 1/q := by unfold normalization q; field_simp
  rw [hn]
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_le_iff₀ hpos).mpr (by linarith)⟩

theorem reference_product_absolute : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → 1/2 ≤ normalization w ∧ normalization w ≤ 2 ∧
      ∀ b : ℝ,2 ≤ b → ∀ closed : Bool,
        |referenceProduct w b closed-normalization w/b| ≤
          (C/b)*Real.exp (-c*Real.sqrt (b*Real.log w)) := by
  obtain ⟨c,C,wM,hc,hC,hwM,h⟩ := reference_product_strong
  obtain ⟨wN,hwN⟩ := eventually_atTop.mp normalization_eventually_bounded
  refine ⟨c,2*C,max wM wN,hc,by positivity,hwM.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hwm : wM ≤ w := (le_max_left _ _).trans hw
  have hwn := hwN w ((le_max_right _ _).trans hw)
  refine ⟨hwn.1,hwn.2,?_⟩
  intro b hb closed
  have hw1 : 1 < w := hwM.trans_le hwm
  have hb0 : 0 < b := by linarith
  have hD : 0 < normalization w/b := div_pos (normalization_pos hw1) hb0
  have hh := h w hwm b hb closed
  rw [div_sub_one (ne_of_gt hD),abs_div,abs_of_pos hD] at hh
  have hm := (div_le_iff₀ hD).mp hh
  calc
    _ ≤ (C*Real.exp (-c*Real.sqrt (b*Real.log w)))*(normalization w/b) := hm
    _ ≤ (C*Real.exp (-c*Real.sqrt (b*Real.log w)))*(2/b) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwn.2 hb0.le) (by positivity)
    _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.ReferenceProductErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
theorem highPrimes_eq_filter {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) :
    highPrimes w b closed=(Nat.primesLE ⌊w^b⌋₊).filter (fun p => primeExponent w p ∈ highInterval b closed) := by
  ext p
  rw [highPrimes_membership hw,Finset.mem_filter]
  constructor
  · rintro ⟨hp,hlo,hcap⟩
    have hup : primeExponent w p ≤ b := by
      cases closed
      · exact hcap.le
      · exact hcap
    have hpx := (exponent_le_iff hw (by exact_mod_cast hp.pos)).mp hup
    have hfloor := (Nat.le_floor_iff (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le).mpr hpx
    exact ⟨Nat.mem_primesLE.mpr ⟨hfloor,hp⟩,hlo,hcap⟩
  · rintro ⟨hp,hlo,hcap⟩
    exact ⟨(Nat.mem_primesLE.mp hp).2,hlo,hcap⟩

theorem highPrime_sum {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (F : ℕ → ℝ) :
    (∑ p ∈ highPrimes w b closed,F p)=
      ∑ p ∈ Nat.primesLE ⌊w^b⌋₊,if primeExponent w p ∈ highInterval b closed then F p else 0 := by
  rw [highPrimes_eq_filter hw,Finset.sum_filter]

theorem highPrime_mass_eq {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) :
    (∑ p ∈ highPrimes w b closed,(p:ℝ)⁻¹)=harmonicMass w false closed 2 b := by
  rw [highPrime_sum hw,harmonicMass]
  apply Finset.sum_congr rfl
  intro p _hp
  simp only [highInterval,capGuard,intervalGuard,Bool.false_eq_true,ite_false,Set.mem_ofPred_eq]
  split_ifs <;> rfl

end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeTiltGeometry ReferenceSourcePrimeSets ReferenceMertens
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem highPrime_mass_bound : ∃ C w₀ : ℝ,0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ b : ℝ,2 ≤ b → ∀ closed : Bool,
      (∑ p ∈ highPrimes w b closed,(p:ℝ)⁻¹) ≤ C*(1+Real.log b) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := harmonic_prime_measure
  refine ⟨C+1,w₀,by positivity,hw₀,?_⟩
  intro w hw b hb closed
  have hw1 : 1 < w := hw₀.trans_le hw
  rw [highPrime_mass_eq hw1]
  have hh := h w hw 2 b (by norm_num) hb false closed
  have he : Real.exp (-c*Real.sqrt (2*Real.log w)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
  have hu := (abs_le.mp hh).2
  have hlog : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left he hC.le]

end OAI.Erdos970.NumberTheoryLean.ReferenceHighIntervals
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceResidualErrors ReferenceProductErrorBounds ReferenceHighIntervals
open ReferenceWeightedQuadrature
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem actual_quadrature_error : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z → 2 ≤ z.cutoff →
      |quadratureError w z| ≤ (C*weight z.side z.ratio/2)*primeError c w 2 := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := source_weighted_quadrature
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw z hs hz hb
  have hw1 : 1 < w := hw₀.trans_le hw
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hh := h w hw 2 z.cutoff z.cutoff z.gap le_rfl hb le_rfl z.side hs'
    (highInterval z.cutoff z.closed) (highInterval_orderConnected _ _) (highInterval_subset _ _)
  rw [← hr] at hh
  unfold quadratureError
  rw [highPrime_sum hw1]
  simpa only [childRatio,primeError] using hh

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceResidualQuadrature ReferenceHighIntervals
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem source_residual_pointwise : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z → 2 ≤ z.cutoff →
      BoundaryDomain z.side z.gap →
      |sourceResidual w z| ≤ C*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError c w 2 := by
  obtain ⟨cP,CP,wP,hcP,hCP,hwP,hP⟩ := reference_product_absolute
  obtain ⟨cQ,CQ,wQ,hcQ,hCQ,hwQ,hQ⟩ := actual_quadrature_error
  obtain ⟨CH,wH,hCH,_hwH,hH⟩ := highPrime_mass_bound
  let c := min cP cQ
  let C := 4*CP+2*CP*CH+CQ
  have hc : 0 < c := lt_min hcP hcQ
  refine ⟨c,C,max wP (max wQ wH),hc,by dsimp [C]; positivity,
    hwP.trans_le (le_max_left _ _),?_⟩
  intro w hw z hs hz hb hdom
  have hwp : wP ≤ w := (le_max_left _ _).trans hw
  have hwq : wQ ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hwh : wH ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hw1 : 1 < w := hwP.trans_le hwp
  obtain ⟨_hNlo,hNhi,hProd⟩ := hP w hwp
  have hP' : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (CP/t)*primeError c w t := by
    intro t ht closed
    have he := exp_error_mono_rate (t:=t*Real.log w) (min_le_left cP cQ)
    exact (hProd t ht closed).trans (mul_le_mul_of_nonneg_left he (div_nonneg hCP.le (by linarith)))
  obtain ⟨hB,hPar,hPrime⟩ := finite_product_error_bounds hc.le hCP.le hw1 hP' hs hz hb
  have hφ := weight_pos hs
  have hQ' : |quadratureError w z| ≤ (CQ*weight z.side z.ratio/2)*primeError c w 2 := by
    have he := exp_error_mono_rate (t:=2*Real.log w) (min_le_right cP cQ)
    exact (hQ w hwq z hs hz hb).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hN : |normalization w| ≤ 2 := by rw [abs_of_pos (normalization_pos hw1)]; exact hNhi
  have hNQ : |normalization w*quadratureError w z| ≤ CQ*weight z.side z.ratio*primeError c w 2 := by
    rw [abs_mul]
    have hh := mul_le_mul hN hQ' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    convert! hh using 1
    ring
  have hMass := hH w hwh z.cutoff hb z.closed
  have hE := primeError_pos c w 2
  have hPrime' : |primeProductError w z| ≤
      (2*CP*weight z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)) :=
    hPrime.trans (mul_le_mul_of_nonneg_left hMass (by positivity))
  have htri := residual_abs_triangle w hs hz hb hdom
  have hL : 1 ≤ 1+Real.log z.cutoff := by have hh := Real.log_nonneg (show 1 ≤ z.cutoff by linarith); linarith
  have hpay : (4*CP+CQ)*weight z.side z.ratio*primeError c w 2 ≤
      (4*CP+CQ)*weight z.side z.ratio*primeError c w 2*(1+Real.log z.cutoff) :=
    le_mul_of_one_le_right (by positivity) hL
  calc
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w 2+
      (2*CP*weight z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)) := by
        nlinarith only [htri,hB,hPar,hPrime',hNQ]
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w 2*(1+Real.log z.cutoff)+
      (2*CP*weight z.side z.ratio*primeError c w 2)*(CH*(1+Real.log z.cutoff)) :=
        add_le_add_left hpay _
    _ = _ := by dsimp [C]; ring

end OAI.Erdos970.NumberTheoryLean.ReferenceResidualPointwise
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeTiltGeometry PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceLocalResidual ReferenceHighIntervals ReferenceResidualErrors
open ReferenceBenchmarkDecay ReferenceDifferentiation
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def intervalPrimes (w a b : ℝ) (closed : Bool) : Finset ℕ :=
  (highPrimes w b closed).filter (fun p => a<primeExponent w p)

noncomputable def intervalResidual (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  referenceProduct w a true*(parentBenchmark z.side (z.gap/a)-1)-
    referenceProduct w z.cutoff z.closed*(parentBenchmark z.side z.ratio-1)-
    ∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
      (benchmark z.side.flip (childRatio w z.gap p)-1)

theorem intervalPrimes_eq_filter {w a : ℝ} (hw : 1 < w) (ha : 2 ≤ a) (b : ℝ) (closed : Bool) :
    intervalPrimes w a b closed=(Nat.primesLE ⌊w^b⌋₊).filter (fun p => primeExponent w p ∈ primeInterval a b closed) := by
  rw [intervalPrimes,highPrimes_eq_filter hw,Finset.filter_filter]
  apply Finset.filter_congr
  intro p _hp
  simp only [highInterval,primeInterval,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_h2,hcap⟩,haP⟩
    exact ⟨haP,hcap⟩
  · rintro ⟨haP,hcap⟩
    exact ⟨⟨ha.trans_lt haP,hcap⟩,haP⟩

theorem intervalPrime_sum {w a : ℝ} (hw : 1 < w) (ha : 2 ≤ a) (b : ℝ) (closed : Bool) (F : ℕ → ℝ) :
    (∑ p ∈ intervalPrimes w a b closed,F p)=
      ∑ p ∈ Nat.primesLE ⌊w^b⌋₊,if primeExponent w p ∈ primeInterval a b closed then F p else 0 := by
  rw [intervalPrimes_eq_filter hw ha,Finset.sum_filter]

theorem lowerHigh_subset {w a b : ℝ} (hw : 1 < w) (hab : a < b) (closed : Bool) :
    highPrimes w a true ⊆ highPrimes w b closed := by
  intro p hp
  obtain ⟨hpP,h2,ha⟩ := (highPrimes_membership hw a true p).mp hp
  have ha' : primeExponent w p ≤ a := ha
  apply (highPrimes_membership hw b closed p).mpr
  refine ⟨hpP,h2,?_⟩
  cases closed
  · exact ha'.trans_lt hab
  · exact ha'.trans hab.le

theorem highPrimes_split {w a b : ℝ} (hw : 1 < w) (hab : a < b) (closed : Bool) :
    highPrimes w b closed=highPrimes w a true ∪ intervalPrimes w a b closed := by
  ext p
  constructor
  · intro hp
    by_cases hx : a<primeExponent w p
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,hx⟩))
    · obtain ⟨hpP,h2,_hcap⟩ := (highPrimes_membership hw b closed p).mp hp
      exact Finset.mem_union.mpr (Or.inl ((highPrimes_membership hw a true p).mpr ⟨hpP,h2,le_of_not_gt hx⟩))
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact lowerHigh_subset hw hab closed hp
    · exact (Finset.mem_filter.mp hp).1

theorem highPrimes_split_disjoint {w a b : ℝ} (hw : 1 < w) (closed : Bool) :
    Disjoint (highPrimes w a true) (intervalPrimes w a b closed) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hlow : primeExponent w p ≤ a := ((highPrimes_membership hw a true p).mp hp).2.2
  have hhigh := (Finset.mem_filter.mp hq).2
  exact (not_lt_of_ge hlow) hhigh

theorem highPrime_sum_split {w a b : ℝ} (hw : 1 < w) (hab : a < b) (closed : Bool) (F : ℕ → ℝ) :
    (∑ p ∈ highPrimes w b closed,F p)=
      (∑ p ∈ highPrimes w a true,F p)+(∑ p ∈ intervalPrimes w a b closed,F p) := by
  rw [highPrimes_split hw hab,Finset.sum_union (highPrimes_split_disjoint hw closed)]

theorem residual_split {w : ℝ} (hw : 1 < w) (z : Node) {a : ℝ} (hab : a < z.cutoff) :
    sourceResidual w z=sourceResidual w (rebase z a)+intervalResidual w z a := by
  unfold sourceResidual intervalResidual
  simp only [rebase]
  rw [highPrime_sum_split hw hab z.closed]
  ring

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalCutoff
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
open _root_.Finset _root_.Set _root_.MeasureTheory
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceCancellation ReferenceWeightDomination
open ReferenceMertens ReferenceResidualErrors ReferenceIntervalCutoff
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
noncomputable def lowerProductError (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  (referenceProduct w a true-normalization w/a)*(parentBenchmark z.side (z.gap/a)-1)

noncomputable def intervalPrimeError (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  ∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*
    (referenceProduct w (primeExponent w p) false-normalization w/primeExponent w p)*
    (benchmark z.side.flip (childRatio w z.gap p)-1)

noncomputable def intervalQuadratureError (w : ℝ) (z : Node) (a : ℝ) : ℝ :=
  (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*
    (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p)-
  ∫ x in primeInterval a z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2

theorem normalized_interval_zero (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    (normalization w/a)*(parentBenchmark z.side (z.gap/a)-1)-
      (normalization w/z.cutoff)*(parentBenchmark z.side z.ratio-1)-
      normalization w*(∫ x in primeInterval a z.cutoff z.closed,(benchmark z.side.flip (z.gap/x-1)-1)/x^2)=0 := by
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hd : ParentDomain z.side (z.gap/z.cutoff) := by rw [← hr]; exact valid_parent_domain hs
  have hc := continuous_interval_cancellation z.side ha hab hd
  rw [← hr] at hc
  rw [primeInterval_integral hab]
  have hm := congrArg (fun t : ℝ => normalization w*t) hc
  convert! hm using 1 <;> ring

theorem interval_error_identity (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    intervalResidual w z a=lowerProductError w z a-parentProductError w z-intervalPrimeError w z a-
      normalization w*intervalQuadratureError w z a := by
  have hc := normalized_interval_zero w hs hz ha hab
  have hp : (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*referenceProduct w (primeExponent w p) false*
      (benchmark z.side.flip (childRatio w z.gap p)-1))=
    intervalPrimeError w z a+normalization w*(∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹*
      (benchmark z.side.flip (childRatio w z.gap p)-1)/primeExponent w p) := by
    rw [intervalPrimeError,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _hp
    ring
  unfold intervalResidual lowerProductError parentProductError intervalQuadratureError
  rw [hp]
  nlinarith

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalErrors
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceMertens ReferenceSourcePrimeSets ReferenceBenchmarkDecay ReferenceDifferentiation
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors ReferenceParentMonotonicity
open ErdosPrimeInputs.HarmonicPrimeMeasure
open scoped Classical
theorem finite_interval_product_bounds {c C w : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hw : 1 < w)
    (hP : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/t)*primeError c w t)
    {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z) {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    |lowerProductError w z a| ≤ 2*C*weight z.side z.ratio*primeError c w a ∧
    |parentProductError w z| ≤ 2*C*weight z.side z.ratio*primeError c w a ∧
    |intervalPrimeError w z a| ≤ (2*C*weight z.side z.ratio*primeError c w a)*
      (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹) := by
  have hφ := weight_pos hs
  have hE := primeError_pos c w a
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hD := interval_deviations_bound z.side ha hab hs' ⟨hab,le_rfl⟩
  rw [← hr] at hD
  have hparent : |parentBenchmark z.side z.ratio-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (parentBenchmark z.side (z.gap/a)-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hlower : |parentBenchmark z.side (z.gap/a)-1| ≤ 4*weight z.side z.ratio := by
    linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (benchmark z.side.flip (z.ratio-1)-1)]
  have hscale : ∀ t : ℝ,a ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (C/2)*primeError c w a := by
    intro t ht closed
    apply (hP t (ha.trans ht) closed).trans
    exact mul_le_mul (div_le_div_of_nonneg_left hC (by norm_num) (ha.trans ht))
      (primeError_antitone hc hw ht) (primeError_pos _ _ _).le (by positivity)
  constructor
  · unfold lowerProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale a le_rfl true) hlower (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  constructor
  · unfold parentProductError
    rw [abs_mul]
    have h := mul_le_mul (hscale z.cutoff hab z.closed) hparent (abs_nonneg _) (by positivity)
    convert! h using 1
    ring
  · unfold intervalPrimeError
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpH := (Finset.mem_filter.mp hp).1
    have hxa : a ≤ primeExponent w p := (Finset.mem_filter.mp hp).2.le
    obtain ⟨_hprime,_hxp,hcap⟩ := (highPrimes_membership hw z.cutoff z.closed p).mp hpH
    have hxb : primeExponent w p ≤ z.cutoff := by
      cases hcl : z.closed with
      | false => have h : primeExponent w p < z.cutoff := by simpa [capGuard,hcl] using hcap
                 exact h.le
      | true => simpa [capGuard,hcl] using hcap
    have hchild0 := interval_deviations_bound z.side ha hab hs' ⟨hxa,hxb⟩
    rw [← hr] at hchild0
    have hchild : |benchmark z.side.flip (childRatio w z.gap p)-1| ≤ 4*weight z.side z.ratio := by
      unfold childRatio
      linarith [abs_nonneg (parentBenchmark z.side z.ratio-1),abs_nonneg (parentBenchmark z.side (z.gap/a)-1)]
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p))]
    have hleft := mul_le_mul_of_nonneg_left (hscale (primeExponent w p) hxa false)
      (inv_nonneg.mpr (Nat.cast_nonneg p))
    have h := mul_le_mul hleft hchild (abs_nonneg _) (by positivity)
    convert! h using 1
    ring

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalProductBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
open FinitePathGeometry PrimeHistories PrimeBinMembership PrimeTiltGeometry
open ReferenceProductErrorBounds ReferenceResidualErrors ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceWeightedQuadrature
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
theorem actual_interval_quadrature : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
      ∀ a : ℝ,2 ≤ a → a ≤ z.cutoff →
      |intervalQuadratureError w z a| ≤ (C*weight z.side z.ratio/2)*primeError c w a := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := source_weighted_quadrature
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw z hs hz a ha hab
  have hw1 : 1 < w := hw₀.trans_le hw
  have hr := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hs' : Valid z.side (z.gap/z.cutoff) := by rwa [← hr]
  have hh := h w hw a z.cutoff z.cutoff z.gap ha hab le_rfl z.side hs'
    (primeInterval a z.cutoff z.closed) (primeInterval_orderConnected _ _ _) (primeInterval_subset _ _ _)
  rw [← hr] at hh
  have hφ := weight_pos hs
  have hl : C*weight z.side z.ratio/a ≤ C*weight z.side z.ratio/2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ha
  unfold intervalQuadratureError
  rw [intervalPrime_sum hw1 ha]
  apply le_trans (by simpa only [childRatio] using hh)
  exact mul_le_mul_of_nonneg_right hl (primeError_pos _ _ _).le

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalQuadrature
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual ReferenceHighIntervals
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceIntervalProductBounds ReferenceIntervalQuadrature
open scoped Classical
theorem interval_abs_triangle (w : ℝ) {z : Node} (hs : Valid z.side z.ratio) (hz : Consistent z)
    {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ z.cutoff) :
    |intervalResidual w z a| ≤ |lowerProductError w z a|+|parentProductError w z|+
      |intervalPrimeError w z a|+|normalization w*intervalQuadratureError w z a| := by
  rw [interval_error_identity w hs hz ha hab]
  have h1 := abs_sub (lowerProductError w z a-parentProductError w z-intervalPrimeError w z a)
    (normalization w*intervalQuadratureError w z a)
  have h2 := abs_sub (lowerProductError w z a-parentProductError w z) (intervalPrimeError w z a)
  have h3 := abs_sub (lowerProductError w z a) (parentProductError w z)
  linarith

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
open _root_.Finset
open FinitePathGeometry PrimeHistories PrimeBinMembership
open ReferenceSourcePrimeSets ReferenceMertens ReferenceProductErrors ReferenceLocalResidual ReferenceHighIntervals
open ReferenceResidualErrors ReferenceProductErrorBounds ReferenceIntervalCutoff ReferenceIntervalErrors
open ReferenceIntervalProductBounds ReferenceIntervalQuadrature
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem actual_interval_residual_bound : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
      ∀ a : ℝ,2 ≤ a → a ≤ z.cutoff →
      |intervalResidual w z a| ≤ C*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError c w a := by
  obtain ⟨cP,CP,wP,hcP,hCP,hwP,hP⟩ := reference_product_absolute
  obtain ⟨cQ,CQ,wQ,hcQ,hCQ,_hwQ,hQ⟩ := actual_interval_quadrature
  obtain ⟨CH,wH,hCH,_hwH,hH⟩ := highPrime_mass_bound
  let c := min cP cQ
  let C := 4*CP+2*CP*CH+CQ
  have hc : 0 < c := lt_min hcP hcQ
  refine ⟨c,C,max wP (max wQ wH),hc,by dsimp [C]; positivity,hwP.trans_le (le_max_left _ _),?_⟩
  intro w hw z hs hz a ha hab
  have hwp : wP ≤ w := (le_max_left _ _).trans hw
  have hwq : wQ ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hwh : wH ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hw1 : 1 < w := hwP.trans_le hwp
  obtain ⟨_hNlo,hNhi,hProd⟩ := hP w hwp
  have hP' : ∀ t : ℝ,2 ≤ t → ∀ closed : Bool,
      |referenceProduct w t closed-normalization w/t| ≤ (CP/t)*primeError c w t := by
    intro t ht closed
    exact (hProd t ht closed).trans (mul_le_mul_of_nonneg_left
      (exp_error_mono_rate (t:=t*Real.log w) (min_le_left cP cQ)) (by positivity))
  obtain ⟨hLow,hPar,hPrime⟩ := finite_interval_product_bounds hc.le hCP.le hw1 hP' hs hz ha hab
  have hφ := weight_pos hs
  have hE := primeError_pos c w a
  have hQ' : |intervalQuadratureError w z a| ≤ (CQ*weight z.side z.ratio/2)*primeError c w a := by
    exact (hQ w hwq z hs hz a ha hab).trans (mul_le_mul_of_nonneg_left
      (exp_error_mono_rate (t:=a*Real.log w) (min_le_right cP cQ)) (by positivity))
  have hN : |normalization w| ≤ 2 := by rw [abs_of_pos (normalization_pos hw1)]; exact hNhi
  have hNQ : |normalization w*intervalQuadratureError w z a| ≤ CQ*weight z.side z.ratio*primeError c w a := by
    rw [abs_mul]
    have hh := mul_le_mul hN hQ' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    convert! hh using 1
    ring
  have hMass : (∑ p ∈ intervalPrimes w a z.cutoff z.closed,(p:ℝ)⁻¹) ≤ CH*(1+Real.log z.cutoff) := by
    apply le_trans _ (hH w hwh z.cutoff (ha.trans hab) z.closed)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => by positivity)
  have hPrime' : |intervalPrimeError w z a| ≤
      (2*CP*weight z.side z.ratio*primeError c w a)*(CH*(1+Real.log z.cutoff)) :=
    hPrime.trans (mul_le_mul_of_nonneg_left hMass (by positivity))
  have htri := interval_abs_triangle w hs hz ha hab
  have hL : 1 ≤ 1+Real.log z.cutoff := by
    have hh := Real.log_nonneg (show 1 ≤ z.cutoff by linarith)
    linarith
  have hpay : (4*CP+CQ)*weight z.side z.ratio*primeError c w a ≤
      (4*CP+CQ)*weight z.side z.ratio*primeError c w a*(1+Real.log z.cutoff) :=
    le_mul_of_one_le_right (by positivity) hL
  calc
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w a+
      (2*CP*weight z.side z.ratio*primeError c w a)*(CH*(1+Real.log z.cutoff)) := by
        nlinarith only [htri,hLow,hPar,hPrime',hNQ]
    _ ≤ (4*CP+CQ)*weight z.side z.ratio*primeError c w a*(1+Real.log z.cutoff)+
      (2*CP*weight z.side z.ratio*primeError c w a)*(CH*(1+Real.log z.cutoff)) := add_le_add_left hpay _
    _ = _ := by dsimp [C]; ring

theorem source_residual_split_bound : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
      ∀ a : ℝ,2 ≤ a → a < z.cutoff →
      |sourceResidual w z| ≤ |sourceResidual w (rebase z a)|+
        C*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError c w a := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := actual_interval_residual_bound
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw z hs hz a ha hab
  rw [residual_split (hw₀.trans_le hw) z hab]
  exact (abs_add_le _ _).trans (add_le_add_right (h w hw z hs hz a ha hab.le) _)

end OAI.Erdos970.NumberTheoryLean.ReferenceIntervalBound
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits
open DerivativeWeights WeightFutureIntegrals
open scoped Classical
theorem deficits_le_gap {s : ℝ} (hs : 1 ≤ s) :
    lowerDeficit s ≤ gap s ∧ upperDeficit s ≤ gap s := by
  have h := deficit_sum s
  obtain ⟨ha, hc⟩ := deficits_pos hs
  constructor <;> linarith

theorem weights_dickman_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ s : ℝ, 2 ≤ s →
      (c * Dickman.rho (s - 2) ≤ phiEven s ∧ phiEven s ≤ C * Dickman.rho (s - 2)) ∧
      (c * Dickman.rho (s - 2) ≤ phiOdd s ∧ phiOdd s ≤ C * Dickman.rho (s - 2)) := by
  obtain ⟨δ, hδ, _, hcomp⟩ := deficits_uniform_comparison
  refine ⟨δ * sieveA, 3 * sieveA, mul_pos hδ sieveA_pos,
    mul_pos (by norm_num) sieveA_pos, ?_⟩
  intro s hs
  have hs1 : 1 ≤ s := by linarith
  have hp1 : 1 ≤ s - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hg : 0 < gap (s - 1) := gap_pos hp1
  have hgprev : (s - 1) * gap (s - 1) = sieveA * Dickman.rho (s - 2) := by
    rw [gap_eq_rho hp1, show s - 1 - 1 = s - 2 by ring]
    field_simp
  have hgcur : s * gap s = sieveA * Dickman.rho (s - 1) := by
    rw [gap_eq_rho hs1]
    field_simp
  have hlow : (δ * sieveA) * Dickman.rho (s - 2) ≤ s * (δ * gap (s - 1)) := by
    calc
      _ = δ * ((s - 1) * gap (s - 1)) := by rw [hgprev]; ring
      _ = (s - 1) * (δ * gap (s - 1)) := by ring
      _ ≤ s * (δ * gap (s - 1)) := mul_le_mul_of_nonneg_right (by linarith) (mul_pos hδ hg).le
  have hlowE : s * (δ * gap (s - 1)) ≤ phiEven s := by
    rw [phiEven_eq_deficits hs]
    apply mul_le_mul_of_nonneg_left _ hs0.le
    have hc := (hcomp (s - 1) hp1).2.2.1
    have ha := (deficits_pos hs1).1
    linarith
  have hlowO : s * (δ * gap (s - 1)) ≤ phiOdd s := by
    rw [phiOdd_eq_deficits hs1]
    apply mul_le_mul_of_nonneg_left _ hs0.le
    have ha := (hcomp (s - 1) hp1).1
    have hc := (deficits_pos hs1).2
    linarith
  have huppE : phiEven s ≤ s * (gap s + gap (s - 1)) := by
    rw [phiEven_eq_deficits hs]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (deficits_le_gap hs1).1 (deficits_le_gap hp1).2) hs0.le
  have huppO : phiOdd s ≤ s * (gap s + gap (s - 1)) := by
    rw [phiOdd_eq_deficits hs1]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (deficits_le_gap hs1).2 (deficits_le_gap hp1).1) hs0.le
  have hupp : s * (gap s + gap (s - 1)) ≤ (3 * sieveA) * Dickman.rho (s - 2) := by
    have h1 : sieveA * Dickman.rho (s - 1) ≤ sieveA * Dickman.rho (s - 2) :=
      mul_le_mul_of_nonneg_left (Dickman.rho_antitone (by linarith)) sieveA_pos.le
    have h2 : s * gap (s - 1) ≤ 2 * ((s - 1) * gap (s - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_right (show s ≤ 2 * (s - 1) by linarith) hg.le]
    rw [hgprev] at h2
    rw [mul_add, hgcur]
    nlinarith
  exact ⟨⟨le_trans hlow hlowE, le_trans huppE hupp⟩,
    ⟨le_trans hlow hlowO, le_trans huppO hupp⟩⟩

end OAI.Erdos970.NumberTheoryLean.WeightDickmanComparison
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
open FinitePathGeometry DerivativeWeights WeightDickmanComparison TwoStepDensityBounds
open Dickman DickmanDecay DickmanFiniteDecay
open scoped Classical
theorem sided_rho_bounds : ∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ i : Side,∀ s : ℝ,2 ≤ s →
    c*rho (s-2) ≤ weight i s ∧ weight i s ≤ C*rho (s-2) := by
  obtain ⟨c,C,hc,hC,h⟩ := weights_dickman_bounds
  refine ⟨c,C,hc,hC,?_⟩
  intro i s hs
  cases i with
  | even => exact (h s hs).1
  | odd => exact (h s hs).2

theorem weight_exponential_majorant (rate : ℝ) : ∃ C T : ℝ,0 < C ∧ 4 ≤ T ∧
    ∀ i : Side,∀ t : ℝ,T ≤ t → weight i t ≤ C*Real.exp (-rate*t) := by
  obtain ⟨_c,C₀,_hc,hC₀,hρ⟩ := sided_rho_bounds
  obtain ⟨A,hA,T,hT,h⟩ := rho_exponential_majorant rate
  refine ⟨C₀*A*Real.exp (2*rate),T+2,by positivity,by linarith,?_⟩
  intro i t ht
  have hr := h (t-2) (by linarith)
  calc
    _ ≤ C₀*rho (t-2) := (hρ i t (by linarith)).2
    _ ≤ C₀*(A*Real.exp (-rate*(t-2))) := mul_le_mul_of_nonneg_left hr hC₀.le
    _ = _ := by rw [show -rate*(t-2)=2*rate+(-rate*t) by ring,Real.exp_add]; ring

end OAI.Erdos970.NumberTheoryLean.WeightDistantDecay
end
section
namespace OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
open FinitePathGeometry WeightDistantDecay GlobalResidualScale
open scoped Classical
theorem weight_power_at_ratio {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    ∃ C T : ℝ,0 < C ∧ 0 < T ∧ ∀ B : ℝ,T ≤ Real.log B → ∀ i : Side,∀ t : ℝ,
      Real.log B/(2*K) ≤ t → weight i t ≤ C*powerDecay M B := by
  obtain ⟨C,T,hC,hT,h⟩ := weight_exponential_majorant (2*K*M)
  refine ⟨C,2*K*T,hC,mul_pos (by positivity) (by linarith),?_⟩
  intro B hB i t ht
  have hTt : T ≤ t := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2*K)).mp ht
    nlinarith
  have hpay : M*Real.log B ≤ (2*K*M)*t := by
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < 2*K)).mp ht) hM.le
    nlinarith only [hh]
  apply (h i t hTt).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  change Real.exp (-(2*K*M)*t) ≤ Real.exp (-M*Real.log B)
  exact Real.exp_le_exp.mpr (by linarith)

end OAI.Erdos970.NumberTheoryLean.WeightPowerBounds
end
section
namespace OAI.Erdos970.NumberTheoryLean.HighGapResidual
open FinitePathGeometry PrimeHistories PrimeBinMembership ActualBoundaryDomain
open ReferenceLocalResidual ReferenceResidualErrors ReferenceResidualPointwise ReferenceProductErrorBounds
open ReferenceIntervalCutoff ReferenceIntervalBound ReferenceResidualSum GlobalResidualScale WeightPowerBounds
open scoped Classical
variable [hprime : Fact (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7)]
variable [hprod : Fact (OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7)]
theorem high_gap_residual_power (d M : ℝ) (hd : 0 < d) (hM : 0 < M) :
    ∃ C T w₀ : ℝ,0 < C ∧ 2 ≤ T ∧ 1 < w₀ ∧ ∀ B w : ℝ,0 < B → T ≤ Real.log B → w₀ ≤ w →
      Real.log B ≤ d*Real.log w → ∀ z : Node,Valid z.side z.ratio → Consistent z →
        BoundaryDomain z.side z.gap → 2 ≤ z.cutoff → z.cutoff ≤ B → (Real.log B)^2/2 ≤ z.gap →
        |sourceResidual w z| ≤ C*(1+Real.log B)*powerDecay M B := by
  obtain ⟨cP,CP,wP,hcP,hCP,hwP,hP⟩ := source_residual_pointwise
  obtain ⟨cI,CI,wI,hcI,hCI,_hwI,hI⟩ := source_residual_split_bound
  obtain ⟨K,hK,hSave⟩ := linear_log_cutoff_saving hcI hd hM
  have hKpos : 0 < K := by linarith
  obtain ⟨CA,TA,hCA,_hTA,hAbs⟩ := weight_power_at_ratio hKpos hM
  obtain ⟨W,hW,hWeight⟩ := uniform_weight_bound
  let T := max 2 TA
  refine ⟨CP*CA+CI*W,T,max wP wI,by positivity,le_max_left _ _,hwP.trans_le (le_max_left _ _),?_⟩
  intro B w hB hBT hw hcomp z hs hz hdom hb hcap hgap
  have hL2 : 2 ≤ Real.log B := (le_max_left _ _).trans hBT
  have hL : 0 ≤ Real.log B := by linarith
  have hLA : TA ≤ Real.log B := (le_max_right _ _).trans hBT
  have hB1 : 1 ≤ B := (Real.log_nonneg_iff hB).mp hL
  have hwp : wP ≤ w := (le_max_left _ _).trans hw
  have hwi : wI ≤ w := (le_max_right _ _).trans hw
  have hw1 : 1 < w := hwP.trans_le hwp
  let a := K*Real.log B
  have ha : 2 ≤ a := by dsimp [a]; nlinarith
  have hr : 0 < z.gap := by nlinarith
  have hφ := weight_pos hs
  have hRat := ratio_eq_gap_div_cutoff hs hz (by linarith)
  have hLogB : Real.log z.cutoff ≤ Real.log B := Real.log_le_log (by linarith) hcap
  have hLb : 0 ≤ 1+Real.log z.cutoff := by have hh := Real.log_nonneg (show 1 ≤ z.cutoff by linarith); linarith
  have hLB : 0 ≤ 1+Real.log B := by linarith
  have hPow := powerDecay_pos M B
  have hE2pos := primeError_pos cP w 2
  have hEApos := primeError_pos cI w a
  have hE2 := primeError_le_one hcP.le w 2
  have hEA := hSave B w hB1 hw1 hcomp
  by_cases hba : z.cutoff ≤ a
  · have hRatio := gap_over_linear_cutoff hKpos hL (by linarith : 0 < z.cutoff) hba hgap
    rw [← hRat] at hRatio
    have hWt := hAbs B hLA z.side z.ratio hRatio
    have hpoint := hP w hwp z hs hz hb hdom
    have hBase : |sourceResidual w z| ≤ CP*CA*(1+Real.log B)*powerDecay M B := by
      calc
        _ ≤ CP*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError cP w 2 := hpoint
        _ ≤ CP*(CA*powerDecay M B)*(1+Real.log B)*1 := by gcongr
        _ = _ := by ring
    apply hBase.trans
    apply mul_le_mul_of_nonneg_right _ hPow.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hCI.le hW.le)) hLB
  · have hab : a < z.cutoff := lt_of_not_ge hba
    obtain ⟨hvs,hzs⟩ := rebase_invariants hs hr hz (by linarith : 0 < a) hab.le
    have hφa := weight_pos hvs
    have hRatio := gap_over_linear_cutoff hKpos hL (by linarith : 0 < a) (le_refl a) hgap
    have hWt := hAbs B hLA z.side (z.gap/a) hRatio
    have hLogA : Real.log a ≤ Real.log B := Real.log_le_log (by linarith) (hab.le.trans hcap)
    have hLa : 0 ≤ 1+Real.log a := by have hh := Real.log_nonneg (show 1 ≤ a by linarith); linarith
    have hLow : |sourceResidual w (rebase z a)| ≤ CP*CA*(1+Real.log B)*powerDecay M B := by
      have hpoint := hP w hwp (rebase z a) hvs hzs ha hdom
      calc
        _ ≤ CP*weight z.side (z.gap/a)*(1+Real.log a)*primeError cP w 2 := hpoint
        _ ≤ CP*(CA*powerDecay M B)*(1+Real.log B)*1 := by gcongr
        _ = _ := by ring
    have hWsource := hWeight _ _ hs
    have hHigh : CI*weight z.side z.ratio*(1+Real.log z.cutoff)*primeError cI w a ≤
        CI*W*(1+Real.log B)*powerDecay M B := by gcongr
    have hh := hI w hwi z hs hz a ha hab
    calc
      _ ≤ CP*CA*(1+Real.log B)*powerDecay M B+CI*W*(1+Real.log B)*powerDecay M B :=
        hh.trans (add_le_add hLow hHigh)
      _ = _ := by ring

end OAI.Erdos970.NumberTheoryLean.HighGapResidual
end
section
namespace OAI.Erdos970.NumberTheoryLean.ExponentialMesh
open _root_.Set _root_.Filter
open scoped Topology
open scoped Classical
theorem log_pow_sqrt (n : ℕ) {w : ℝ} (hw : 0 ≤ Real.log w) :
    (Real.sqrt (Real.log w))^(2*n) = (Real.log w)^n := by
  rw [pow_mul,Real.sq_sqrt hw]

theorem log_power_exp_tendsto (C : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ => C*(Real.log w)^n*Real.exp (-c*Real.sqrt (Real.log w))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => C*x^(2*n)*Real.exp (-c*x)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2*n:ℕ):ℝ) c hc).const_mul C
    simpa only [Real.rpow_natCast,mul_zero,mul_assoc] using h
  apply Tendsto.congr' _ (hbase.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0:ℝ))] with w hw
  simp only [Function.comp_apply,log_pow_sqrt n hw]

end OAI.Erdos970.NumberTheoryLean.ExponentialMesh
end
section
namespace OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
open _root_.Filter
open scoped Topology
open ReferenceProductErrorBounds ExponentialMesh
open scoped Classical
theorem log_power_primeError_tendsto (C : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ => C*(Real.log w)^n*primeError c w 2) atTop (𝓝 0) := by
  have h := log_power_exp_tendsto C n (mul_pos hc (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))
  simpa only [primeError_two_eq] using h

end OAI.Erdos970.NumberTheoryLean.ReferenceLogScale
end
open OAI.Erdos970.NumberTheoryLean
open ReferenceDifferentiation ReferenceBenchmarkDecay LinearSieveFunctions BuchstabBridge
open FinitePathGeometry PrimeHistories ActualBoundaryDomain ReferenceProductErrorBounds ReferenceLogScale
open ReferenceResidualPointwise HighGapResidual GlobalResidualScale WeightPowerBounds ReferenceLocalResidual PrimeBinMembership ReferenceResidualSum
open Filter Real Finset
open scoped Topology Classical
namespace SourceResidualSum


theorem finite_low_high {α : Type*} (T : Finset α) (mass cost gap : α → ℝ)
    {B X u v A D : ℝ} (mpos : ∀ j ∈ T, 0 ≤ mass j)
    (hlow : B^2*(∑ j ∈ T.filter (fun j => gap j ≤ X), mass j) ≤ A)
    (hall : ∑ j ∈ T,mass j ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (lo : ∀ j ∈ T,gap j ≤ X → |cost j| ≤ u)
    (hi : ∀ j ∈ T,X < gap j → |cost j| ≤ v) :
    B^2*(∑ j ∈ T,mass j*|cost j|) ≤ A*u + B^2*D*v := by
  let U := T.filter (fun j => gap j ≤ X)
  let V := T.filter (fun j => ¬gap j ≤ X)
  have hV : ∑ j ∈ V,mass j ≤ D := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _ => mpos j hj)).trans hall
  have limb {E : Finset α} {c : ℝ} (es : E ⊆ T) (he : ∀ j ∈ E, |cost j| ≤ c) :
      (∑ j ∈ E, mass j*|cost j|) ≤ (∑ j ∈ E,mass j)*c := by
    rw [sum_mul]
    exact sum_le_sum (fun j h => mul_le_mul_of_nonneg_left (he j h) (mpos j (es h)))
  have a := limb (E:=U) (filter_subset _ _) (fun j h => lo j (mem_filter.mp h).1 (mem_filter.mp h).2)
  have b := limb (E:=V) (filter_subset _ _) (fun j h => hi j (mem_filter.mp h).1 (lt_of_not_ge (mem_filter.mp h).2))
  have eqv : ∑ j ∈ T,mass j*|cost j| = (∑ j ∈ U,mass j*|cost j|)+(∑ j ∈ V,mass j*|cost j|) :=
    (sum_filter_add_sum_filter_not ..).symm
  rw [eqv,mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left a (sq_nonneg B)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlow hu))
    ((mul_le_mul_of_nonneg_left b (sq_nonneg B)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (sq_nonneg B)) hv))

theorem aggregate {α : Type*} (T : ℝ → Finset α) (weight val : ℝ → α → ℝ)
    (node : ℝ → α → Node) (B w : ℝ → ℝ)
    (hw : Tendsto w atTop atTop) (hB : Tendsto B atTop atTop)
    (hcomp : ∀ᶠ z in atTop, log (B z) ≤ 2*log (w z))
    (geom : ∀ᶠ z in atTop, ∀ j ∈ T z,
      Valid (node z j).side (node z j).ratio ∧ Consistent (node z j) ∧ BoundaryDomain (node z j).side (node z j).gap ∧
      2 ≤ (node z j).cutoff ∧ (node z j).cutoff ≤ B z ∧ 0 ≤ weight z j ∧ |val z j| ≤ weight z j)
    (mass : ∃ A : ℝ, 0 < A ∧ ∀ᶠ z in atTop, ∑ j ∈ T z,weight z j ≤ A*B z)
    (low : ∃ D : ℝ, 0 < D ∧ ∀ᶠ z in atTop, B z^2 * (∑ j ∈ (T z).filter
      (fun j => (node z j).gap ≤ (log (B z))^2/2), weight z j) ≤ D*(1+log (B z))^8)
    [Fact OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.PrimeInput7]
    [Fact OAI.Erdos970.ErdosPrimeInputs.MertensStrong.ProductInput7] :
    Tendsto (fun z => B z^2 * ∑ j ∈ T z,val z j*sourceResidual (w z) (node z j)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hall⟩ := mass
  obtain ⟨D,hD,hlow⟩ := low
  obtain ⟨c,P,w₀,hc,hP,hw₀,hp⟩ := source_residual_pointwise
  obtain ⟨M,hM,hm⟩ := uniform_weight_bound
  obtain ⟨Q,U,V,hQ,_,_,hh⟩ := high_gap_residual_power 2 10 (by norm_num) (by norm_num)
  let L := fun z => log (B z)
  have est : ∀ᶠ z : ℝ in atTop, |B z^2 * ∑ j ∈ T z,val z j*sourceResidual (w z) (node z j)| ≤
      (D*(P*M)*3^9)*(log (w z))^9*primeError c (w z) 2 +
      (A*Q)*(B z)^3*(1+L z)*powerDecay 10 (B z) := by
    filter_upwards [hall,hlow,geom,hcomp,hB.eventually_ge_atTop 2,
      (tendsto_log_atTop.comp hB).eventually_ge_atTop U,hw.eventually_ge_atTop (max V w₀),
      (tendsto_log_atTop.comp hw).eventually_ge_atTop 1] with z hall hlo hg hhB hz hL hwp hwlog
    have zp : 0 < B z := by linarith
    have lp : 0 ≤ L z := log_nonneg (by linarith)
    have Ep := primeError_pos c (w z) 2
    have Bp := powerDecay_pos 10 (B z)
    let up := P*M*(1+L z)*primeError c (w z) 2
    let vp := Q*(1+L z)*powerDecay 10 (B z)
    have hu : 0 ≤ up := by dsimp [up]; positivity
    have hv : 0 ≤ vp := by dsimp [vp]; positivity
    have terml (j) (hj : j ∈ T z) (_ : (node z j).gap ≤ (log (B z))^2/2) :
        |sourceResidual (w z) (node z j)| ≤ up := by
      obtain ⟨g1,g2,g3,g4,g5,_,_⟩ := hg j hj
      have h := hp _ ((le_max_right _ _).trans hwp) _ g1 g2 g4 g3
      apply h.trans
      dsimp [up,L]
      have hn : 0 ≤ 1+log (node z j).cutoff := by linarith [log_nonneg (show 1 ≤ (node z j).cutoff by linarith)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hm _ _ g1) hP.le) (add_le_add le_rfl (log_le_log (by linarith) g5)) hn (mul_nonneg hP.le hM.le)) Ep.le
    have termh (j) (hj : j ∈ T z) (hhg : (log (B z))^2/2 < (node z j).gap) :
        |sourceResidual (w z) (node z j)| ≤ vp := by
      obtain ⟨g1,g2,g3,g4,g5,_,_⟩ := hg j hj
      exact hh _ _ zp hL ((le_max_left _ _).trans hwp) hhB _ g1 g2 g3 g4 g5 hhg.le
    have hs := finite_low_high (T z) (weight z) (fun j => sourceResidual (w z) (node z j)) (fun j => (node z j).gap)
      (fun j h => (hg j h).2.2.2.2.2.1) hlo hall hu hv terml termh
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have triangle : |∑ j ∈ T z,val z j*sourceResidual (w z) (node z j)| ≤ ∑ j ∈ T z,weight z j*|sourceResidual (w z) (node z j)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hg j hj).2.2.2.2.2.2 (abs_nonneg _)
    apply ((mul_le_mul_of_nonneg_left triangle (sq_nonneg _)).trans hs).trans
    change 1 ≤ log (w z) at hwlog
    change L z ≤ 2*log (w z) at hhB
    have hpow : (1+L z)^9 ≤ (3*log (w z))^9 := pow_le_pow_left₀ (by linarith) (by linarith only [hhB,hwlog]) 9
    apply add_le_add
    · calc
        _ = D*(P*M)*(1+L z)^9 * primeError c (w z) 2 := by dsimp [up,L]; ring
        _ ≤ D*(P*M)*(3*log (w z))^9 * primeError c (w z) 2 := by gcongr
        _ = _ := by ring
    · dsimp [vp]; ring_nf; rfl
  have small := (log_power_primeError_tendsto (D*(P*M)*3^9) 9 hc).comp hw
  have large : Tendsto (fun z => (A*Q)*(B z)^3*(1+L z)*powerDecay 10 (B z)) atTop (𝓝 0) := by
    have hz := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 7 (by norm_num)).add
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) 7 (by norm_num))
    have hz' := (hz.const_mul (A*Q)).comp (tendsto_log_atTop.comp hB)
    have hh : Tendsto (fun z => A*Q*(L z*exp (-(7*L z))+exp (-(7*L z)))) atTop (𝓝 0) := by simpa [Function.comp_def,L] using hz'
    apply hh.congr'
    filter_upwards [hB.eventually_gt_atTop 0] with z h
    have hx : (B z)^3 = exp (3*L z) := by simpa only [L,Real.exp_log h,Nat.cast_ofNat] using (Real.exp_nat_mul (log (B z)) 3).symm
    rw [hx]
    unfold powerDecay
    change _ = A*Q*exp (3*L z)*(1+L z)*exp (-(10:ℝ)*L z)
    rw [show -(7*L z) = 3*L z + -(10:ℝ)*L z by ring,Real.exp_add]
    ring
  exact squeeze_zero_norm' est (by simpa only [Function.comp_apply,zero_add,add_zero] using small.add large)

end SourceResidualSum
end
section
open Finset Real Filter
open scoped Classical Topology
namespace SourceBandCancellation

noncomputable def A (e : ℕ → ℝ) (k : ℕ) (r : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, let t := s.filter (p ≤ ·)
    (k+t.card)%2 = 0 → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q

noncomputable def W (s : Finset ℕ) : ℝ := (-1:ℝ)^s.card / ∏ p ∈ s,(p:ℝ)

noncomputable def T (e : ℕ → ℝ) (k : ℕ) (r : ℝ) (P : Finset ℕ)
    (v : ℕ → ℝ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset.filter (A e k r), W s*v (k+s.card) (r-∑ q ∈ s,e q)

private theorem sep_disjoint {H L : Finset ℕ} (h : ∀ x ∈ H, ∀ y ∈ L,y<x) :
    Disjoint H L := Finset.disjoint_left.mpr fun x hx hy => (lt_irrefl x) (h x hx x hy)

theorem joint_gate (e : ℕ → ℝ) (k : ℕ) (r : ℝ) {u v : Finset ℕ}
    (h : ∀ x ∈ u,∀ y ∈ v,y<x) :
    A e k r (u ∪ v) ↔ A e k r u ∧ A e (k+u.card) (r-∑ x ∈ u,e x) v := by
  have hh (p : ℕ) (hp : p ∈ u) :
      (u ∪ v).filter (p ≤ ·) = u.filter (p ≤ ·) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hx,hpx⟩
      · exact ⟨hx,hpx⟩
      · exact False.elim ((not_lt_of_ge hpx) (h p hp x hx))
    · exact fun hx => ⟨Or.inl hx.1,hx.2⟩
  have hl (p : ℕ) (hp : p ∈ v) :
      (u ∪ v).filter (p ≤ ·) = u ∪ v.filter (p ≤ ·) := by
    ext x
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hx,hpx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx,hpx⟩
    · rintro (hx|⟨hx,hpx⟩)
      · exact ⟨Or.inl hx,(h x hx p hp).le⟩
      · exact ⟨Or.inr hx,hpx⟩
  have hd (p : ℕ) : Disjoint u (v.filter (p ≤ ·)) :=
    (sep_disjoint h).mono_right (filter_subset _ _)
  constructor
  · intro a
    constructor
    · intro p hp
      simpa only [hh p hp] using a p (mem_union_left v hp)
    · intro p hp
      simpa only [hl p hp,card_union_of_disjoint (hd p),sum_union (hd p),Nat.add_assoc,sub_sub] using
        a p (mem_union_right u hp)
  · rintro ⟨ah,al⟩ p hp
    rcases mem_union.mp hp with hp | hp
    · simpa only [hh p hp] using ah p hp
    · simpa only [hl p hp,card_union_of_disjoint (hd p),sum_union (hd p),Nat.add_assoc,sub_sub] using al p hp

private theorem ps_union_sum (H L : Finset ℕ) (hd : Disjoint H L) (f : Finset ℕ → ℝ) :
    (∑ s ∈ (H ∪ L).powerset, f s) = ∑ u ∈ H.powerset,∑ v ∈ L.powerset,f (u ∪ v) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => x.1 ∪ x.2)
  · intro x hx
    obtain ⟨a,b⟩ := mem_product.mp hx
    exact mem_powerset.mpr (Finset.union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · intro x hx y hy he
    obtain ⟨ah,al⟩ := mem_product.mp hx
    obtain ⟨bh,bl⟩ := mem_product.mp hy
    have huv {u v : Finset ℕ} (hu : u ⊆ H) (hv : v ⊆ L) :
        (u ∪ v) ∩ H = u ∧ (u ∪ v) ∩ L = v := by
      constructor <;> ext n <;> simp only [mem_union,mem_inter]
      · constructor
        · rintro ⟨a|b,c⟩
          · exact a
          · exact False.elim (Finset.disjoint_left.mp hd c (hv b))
        · exact fun a => ⟨Or.inl a,hu a⟩
      · constructor
        · rintro ⟨a|b,c⟩
          · exact False.elim (Finset.disjoint_left.mp hd (hu a) c)
          · exact b
        · exact fun b => ⟨Or.inr b,hv b⟩
    have hx' := huv (mem_powerset.mp ah) (mem_powerset.mp al)
    have hy' := huv (mem_powerset.mp bh) (mem_powerset.mp bl)
    rw [he] at hx'
    exact Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2)
  · intro s hs
    refine ⟨(s ∩ H,s ∩ L),mem_product.mpr ⟨mem_powerset.mpr (inter_subset_right),
      mem_powerset.mpr (inter_subset_right)⟩,?_⟩
    exact (Finset.inter_union_distrib_left _ _ _).symm.trans (Finset.inter_eq_left.mpr (mem_powerset.mp hs))
  · intro _ _
    rfl

theorem band_transport (e : ℕ → ℝ) (k : ℕ) (r : ℝ) (H L : Finset ℕ)
    (sep : ∀ x ∈ H,∀ y ∈ L,y<x) (v : ℕ → ℝ → ℝ) :
    T e k r (H ∪ L) v = T e k r H (fun i g => T e i g L v) := by
  classical
  unfold T
  simp only [Finset.sum_filter]
  rw [ps_union_sum H L (sep_disjoint sep)]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hA : A e k r a
  · rw [if_pos hA,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hsep := fun x hx y hy => sep x (mem_powerset.mp ha hx) y (mem_powerset.mp hb hy)
    have hd := sep_disjoint hsep
    simp only [joint_gate _ _ _ hsep,hA,true_and]
    by_cases hB : A e (k+a.card) (r-∑ x ∈ a,e x) b
    · rw [if_pos hB,if_pos hB]
      simp only [W,card_union_of_disjoint hd,sum_union hd,prod_union hd,pow_add,Nat.add_assoc,sub_sub]
      ring
    · simp [hB]
  · rw [if_neg hA]
    apply Finset.sum_eq_zero
    intro b hb
    have hsep := fun x hx y hy => sep x (mem_powerset.mp ha hx) y (mem_powerset.mp hb hy)
    simp [joint_gate _ _ _ hsep,hA]


noncomputable def realGate (w Y : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, let t : Finset ℝ := s.filter fun q => (p:ℝ) ≤ q
    Even t.card → max (2*(log (p:ℝ)/log w)) (log (p:ℝ)/log w+2) ≤
      log (Y/∏ q ∈ t,q)/log w+2-1/100

private lemma cast_suffix (s : Finset ℕ) (p : ℕ) :
    (s.filter (fun q : ℝ => (p:ℝ) ≤ q)) =
      (s.filter (p ≤ ·)).image (fun n : ℕ => (n:ℝ)) := by
  change ((s.sup fun n => ({(n:ℝ)} : Finset ℝ)).filter (fun q => (p:ℝ) ≤ q)) = _
  rw [Finset.sup_eq_biUnion,Finset.biUnion_singleton,Finset.filter_image]
  simp

private lemma log_diff (w Y : ℝ) (hY : Y ≠ 0) (s : Finset ℕ) (hp : ∀ q ∈ s, 0 < q) :
    log Y / log w + 2 - 1/100 - (∑ q ∈ s, log (q:ℝ)/log w) =
      log (Y / ∏ q ∈ s,(q:ℝ))/log w+2-1/100 := by
  have hn (q : ℕ) (hq : q ∈ s) : (q:ℝ) ≠ 0 := by exact_mod_cast (hp q hq).ne'
  rw [log_div hY (prod_ne_zero_iff.mpr hn),log_prod hn,sub_div,sum_div]
  ring

private lemma gate_eq (w Y : ℝ) (hY : Y ≠ 0) (s : Finset ℕ) (hp : ∀ q ∈ s, 0 < q) :
    A (fun p => log (p:ℝ)/log w) 0 (log Y/log w+2-1/100) s ↔ realGate w Y s := by
  unfold A realGate
  have hinj : Function.Injective (fun n : ℕ => (n:ℝ)) := Nat.cast_injective
  simp only [cast_suffix,card_image_of_injective _ hinj,prod_image hinj.injOn,Nat.even_iff,zero_add]
  constructor <;> intro h p hps he
  · rw [← log_diff w Y hY _ (fun q hq => hp q (mem_filter.mp hq).1)]
    exact h p hps he
  · rw [log_diff w Y hY _ (fun q hq => hp q (mem_filter.mp hq).1)]
    exact h p hps he

noncomputable def rootSum (w Y : ℝ) (P : Finset ℕ) (v : Bool → ℝ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset.filter (realGate w Y),
    W s*v (decide (Odd s.card)) (log (Y/∏ q ∈ s,(q:ℝ))/log w+2-1/100)

theorem root_sum_eq (w Y : ℝ) (hY : Y ≠ 0) (P : Finset ℕ) (hp : ∀ q ∈ P,0<q)
    (v : Bool → ℝ → ℝ) :
    rootSum w Y P v = T (fun p => log (p:ℝ)/log w) 0 (log Y/log w+2-1/100) P
      (fun k g => v (decide (Odd k)) g) := by
  unfold rootSum T
  apply sum_congr
  · apply filter_congr
    intro s hs
    exact (gate_eq w Y hY s (fun q h => hp q (mem_powerset.mp hs h))).symm
  · intro s hs
    have hsp := mem_powerset.mp (mem_filter.mp hs).1
    rw [Nat.zero_add,log_diff w Y hY s (fun q h => hp q (hsp h))]

noncomputable def lowPoly (e : ℕ → ℝ) (L : Finset ℕ) (i : Bool) (r : ℝ) : ℝ :=
    ∑ s ∈ L.powerset.filter (fun s => ∀ p ∈ s, let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q), W s

private lemma low_poly (e : ℕ → ℝ) (L : Finset ℕ) (k : ℕ) (r : ℝ) :
    lowPoly e L (decide (Odd k)) r = T e k r L (fun _ _ => 1) := by
  unfold lowPoly T
  simp only [mul_one]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro s _
  unfold A
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  dsimp only
  by_cases hk : Odd k
  · simp only [hk,decide_true,ite_true,Nat.odd_iff]
    rw [Nat.odd_iff] at hk
    have hpar (n : ℕ) : n%2=1 ↔ (k+n)%2=0 := by omega
    rw [hpar]
  · simp only [hk,decide_false,Bool.false_eq_true,ite_false,Nat.even_iff]
    rw [Nat.odd_iff] at hk
    have hpar (n : ℕ) : n%2=0 ↔ (k+n)%2=0 := by omega
    rw [hpar]

theorem band_cancellation (w Y c : ℝ) (hY : Y ≠ 0) (H L : Finset ℕ)
    (sep : ∀ x ∈ H, ∀ y ∈ L,y<x) (hp : ∀ q ∈ H ∪ L,0<q)
    (m : Bool → ℝ → ℝ) :
    rootSum w Y (H ∪ L) (fun _ _ => 1) -
      rootSum w Y H (fun i r => lowPoly (fun p => log (p:ℝ)/log w) L i r-c*m i r) =
      c*rootSum w Y H m := by
  have hpH := fun q (h : q ∈ H) => hp q (mem_union_left L h)
  rw [root_sum_eq _ _ hY _ hp,root_sum_eq _ _ hY _ hpH,root_sum_eq _ _ hY _ hpH,
    band_transport _ _ _ _ _ sep]
  unfold T
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only
  rw [low_poly]
  unfold T
  ring

noncomputable def P (a b : ℝ) : Finset ℕ := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
noncomputable def V (s : Finset ℕ) : ℝ := ∏ p ∈ s,(1-(p:ℝ)⁻¹)

private theorem primeBands {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) :
    P a t = P b t ∪ P a b ∧ ∀ x ∈ P b t,∀ y ∈ P a b,y<x := by
  have haf := Nat.floor_mono hab
  have hbf := Nat.floor_mono hbt
  constructor
  · ext p
    simp only [P,mem_filter,mem_union,mem_Icc]
    by_cases hpr : p.Prime
    · simp only [hpr,and_true]; omega
    · simp [hpr]
  · intro x hx y hy
    simp only [P,mem_filter,mem_Icc] at hx hy
    omega

theorem root_residual_factor (w Y z B main : ℝ) (hw : w ≤ w^2) (hz : w^2 ≤ z)
    (hy : Y ≠ 0) (m : Bool → ℝ → ℝ) :
    B^2 * rootSum w Y (P w z) (fun _ _ => 1) - (B * V (P w z)) * (B * main) -
      B^2 * rootSum w Y (P (w^2) z)
        (fun i r => lowPoly (fun p => log (p:ℝ)/log w) (P w (w^2)) i r -
          V (P w (w^2))*m i r) =
    V (P w (w^2)) * (B^2 * (rootSum w Y (P (w^2) z) m - V (P (w^2) z)*main)) := by
  obtain ⟨hP,hsep⟩ := primeBands hw hz
  have hp : ∀ q ∈ P (w^2) z ∪ P w (w^2),0<q := by
    rw [← hP]
    exact fun q hq => (mem_filter.mp hq).2.pos
  have hf := band_cancellation w Y (V (P w (w^2))) hy _ _ hsep hp m
  have he : V (P w z) = V (P (w^2) z) * V (P w (w^2)) := by
    rw [hP,V,Finset.prod_union (sep_disjoint hsep)]
    rfl
  rw [he,hP]
  linear_combination B^2 * hf


noncomputable def wZ (z : ℝ) := log z/(log (log z))^2
noncomputable def yZ (z : ℝ) : ℕ := ⌊z^2/(log z)^2⌋₊
noncomputable def bZ (z : ℝ) := log z/log (wZ z)

private theorem root_band_eventually :
    ∀ᶠ z : ℝ in atTop, wZ z ≤ (wZ z)^2 ∧ (wZ z)^2 ≤ z ∧ (yZ z:ℝ) ≠ 0 := by
  have hlog : ∀ᶠ z : ℝ in atTop, (log z)^2 ≤ z := by
    have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with z hz hz1
    simpa only [Real.rpow_ofNat,rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log z)),
      abs_of_nonneg (zero_le_one.trans hz1.le),one_mul] using hz
  filter_upwards [hlog,tendsto_log_atTop.eventually hlog,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)))]
    with z h1 h2 hz hl
  have hpos : 0 < log z := Real.log_pos hz
  have hd : 0 < (log (log z))^2 := sq_pos_of_pos (by linarith)
  have hw : 1 ≤ wZ z := by simpa only [wZ,le_div_iff₀ hd,one_mul] using h2
  have hw' : wZ z ≤ log z := div_le_self hpos.le (by nlinarith : 1 ≤ (log (log z))^2)
  have hsq : wZ z ^ 2 ≤ (log z)^2 := by nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ wZ z) hw']
  have hY : 1 ≤ z^2/(log z)^2 := (one_le_div₀ (sq_pos_of_pos hpos)).mpr (by nlinarith)
  exact ⟨by nlinarith [sq_nonneg (wZ z-1)],hsq.trans h1,by exact_mod_cast (Nat.floor_pos.mpr hY).ne'⟩

noncomputable def raw (m : Bool → ℝ → ℝ) (main : ℝ → ℝ) (z : ℝ) :=
  let w := wZ z
  let y : ℝ := yZ z
  let B := bZ z
  B^2 * rootSum w y (P w z) (fun _ _ => 1) - (B * V (P w z)) * (B * main z) -
    B^2 * rootSum w y (P (w^2) z) (fun i r =>
      lowPoly (fun p => log (p:ℝ)/log w) (P w (w^2)) i r-V (P w (w^2))*m i r)


open MeasureTheory
noncomputable def m0 (i : Bool) (r : ℝ) : ℝ :=
  let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
    (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
  let A := 2*exp eulerMascheroniConstant
  let s := r/2
  if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
  else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)

noncomputable def main0 (z : ℝ) :=
  let r := (log (yZ z:ℝ)/log (wZ z)+2-1/100)/bZ z
  2*exp eulerMascheroniConstant*log (r-1)/r

def HarmonicInput : Prop :=
  ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := Real.log p / Real.log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p : ℝ)⁻¹ else 0) - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))
def ProductInput : Prop :=
  ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - (1:ℝ) / p)) /
      (Real.exp (-Real.eulerMascheroniConstant) / Real.log x) - 1| ≤
      C * Real.exp (-c * Real.sqrt (Real.log x))


def Residual : Prop :=
  HarmonicInput → ProductInput → Tendsto (raw m0 main0) atTop (𝓝 0)


end SourceBandCancellation


section
open Filter Finset MeasureTheory Real
open scoped Classical Topology ENNReal
namespace SourceBandCancellation.Staged
def H3 : Prop :=
(∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p/log w
    if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
    then (p:ℝ)⁻¹ else 0)-(log v-log u)| ≤
    C*exp (-c*sqrt (u*log w))) →
  (∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    |(∏ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1-(1:ℝ)/p)) /
    (exp (-eulerMascheroniConstant)/log x)-1| ≤
    C*exp (-c*sqrt (log x))) →
  Tendsto (fun z : ℝ =>
    let L := log z
    let w := L/(log L)^2
    let Y := ⌊z^2/L^2⌋₊
    let B := L/log w
    let P (a b : ℝ) := (Finset.Icc (⌊a⌋₊+1) ⌊b⌋₊).filter Nat.Prime
    let e (p : ℕ) := log p/log w
    let G (s : Finset ℕ) := log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
    let T (a : ℝ) (v : Bool → ℝ → ℝ) :=
      let A := (P a z).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
        Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
      ∑ s ∈ A, (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))*v (decide (Odd s.card)) (G s)
    let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
    let A := 2*exp eulerMascheroniConstant
    let m (i : Bool) (s : ℝ) := if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
      else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
    let u := P w (w^2)
    let b (i : Bool) (r : ℝ) := (∑ s ∈ u.powerset.filter (fun s => ∀ p ∈ s,
      let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q),
      (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) -
      (∏ p ∈ u,(1-(p:ℝ)⁻¹))*m i (r/2)
    let r := (log (Y:ℝ)/log w+2-1/100)/B
    B^2*T w (fun _ _ => 1)-(B*(∏ p ∈ P w z,(1-(p:ℝ)⁻¹)))*(B*(A*log (r-1)/r))-(B^2*T (w^2) b)) atTop (𝓝 0)
end SourceBandCancellation.Staged
theorem SourceBandCancellation.staged_residual_eq : SourceBandCancellation.Staged.H3 = SourceBandCancellation.Residual := by
  unfold SourceBandCancellation.Staged.H3 SourceBandCancellation.Residual
  congr! 4
  dsimp only [SourceBandCancellation.raw, SourceBandCancellation.m0,SourceBandCancellation.main0,SourceBandCancellation.P,SourceBandCancellation.V,SourceBandCancellation.W,SourceBandCancellation.rootSum,SourceBandCancellation.realGate,SourceBandCancellation.lowPoly,SourceBandCancellation.wZ,SourceBandCancellation.bZ,SourceBandCancellation.yZ]
  congr! 12
end


namespace SourceBandCancellation

open Finset

noncomputable def forest (e : ℕ → ℝ) (r : ℝ) (h : Finset ℕ) :=
  h.powerset.filter (A e 0 r)

noncomputable def children (F : Finset (Finset ℕ)) (H s : Finset ℕ) :=
  H.filter (fun p => (∀ q ∈ s, p < q) ∧ insert p s ∈ F)

private theorem drop_min {e : ℕ → ℝ} {r : ℝ} {H s : Finset ℕ} (h : s ∈ forest e r H)
    (hs : s.Nonempty) : s.erase (s.min' hs) ∈ forest e r H := by
  obtain ⟨hH,ha⟩ := mem_filter.mp h
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hH)),?_⟩
  let m := s.min' hs
  have hcut : ∀ p ∈ s.erase m, (s.erase m).filter (p ≤ ·) = s.filter (p ≤ ·) := by
    intro p hp
    have hlt := s.min'_lt_of_mem_erase_min' hs hp
    ext q
    simp only [mem_filter,mem_erase]
    constructor
    · exact fun h => ⟨h.1.2,h.2⟩
    · exact fun h => ⟨⟨(lt_of_lt_of_le hlt h.2).ne',h.1⟩,h.2⟩
  intro p hp
  dsimp only
  change ((0+((s.erase m).filter (p≤·)).card)%2=0 → _)
  rw [show (s.erase m).filter (p ≤ ·) = s.filter (p ≤ ·) from hcut p hp]
  exact ha p (mem_of_mem_erase hp)

private theorem inserted_min {s : Finset ℕ} {p : ℕ} (h : ∀ q ∈ s, p < q) :
    (insert p s).min' (insert_nonempty _ _) = p :=
  le_antisymm ((insert p s).min'_le _ (mem_insert_self _ _))
    ((insert p s).le_min' _ _ (by
      intro q hq
      rcases mem_insert.mp hq with rfl|hh
      · rfl
      · exact (h q hh).le))

theorem forest_edges (e : ℕ → ℝ) (r : ℝ) (H : Finset ℕ) (g : Finset ℕ → ℝ) :
    ∑ a ∈ forest e r H, ∑ p ∈ children (forest e r H) H a, g (insert p a) =
      ∑ a ∈ (forest e r H).erase ∅, g a := by
  classical
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun t _ => insert t.2 t.1)
  · intro t ht
    obtain ⟨_, ht'⟩ := mem_sigma.mp ht
    exact mem_erase.mpr ⟨(insert_nonempty _ _).ne_empty,(mem_filter.mp ht').2.2⟩
  · rintro ⟨a,p⟩ ha ⟨b,q⟩ hb he
    obtain ⟨hpa,ha'⟩ := (mem_filter.mp (mem_sigma.mp ha).2).2
    obtain ⟨hqb,hb'⟩ := (mem_filter.mp (mem_sigma.mp hb).2).2
    dsimp only at he hpa hqb
    have hp : p=q := by
      rw [← inserted_min hpa,← inserted_min hqb]
      simp [he]
    subst q
    have hna : p ∉ a := fun h => (lt_irrefl p) (hpa p h)
    have hnb : p ∉ b := fun h => (lt_irrefl p) (hqb p h)
    have hab := congrArg (fun t : Finset ℕ => t.erase p) he
    simp only [erase_insert hna,erase_insert hnb] at hab
    cases hab
    rfl
  · intro s hs
    have hne := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
    let p := s.min' hne
    let a := s.erase p
    have hp : p∈s := s.min'_mem hne
    have he : insert p a = s := insert_erase hp
    have hF := (mem_erase.mp hs).2
    have hH := mem_powerset.mp (mem_filter.mp hF).1 hp
    refine ⟨⟨a,p⟩,mem_sigma.mpr ⟨drop_min hF hne,mem_filter.mpr ⟨hH,?_,he ▸ hF⟩⟩,he⟩
    exact fun q hq => s.min'_lt_of_mem_erase_min' hne hq
  · intro _ _
    rfl

theorem W_insert_min {s : Finset ℕ} {p : ℕ} (h : ∀ q ∈ s,p < q) :
    W (insert p s) = -W s*(p:ℝ)⁻¹ := by
  have hn : p ∉ s := fun hp => (lt_irrefl p) (h p hp)
  simp [W,card_insert_of_notMem hn,prod_insert hn,pow_succ,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem residual_telescoping (e : ℕ → ℝ) (r : ℝ) (H : Finset ℕ)
    (m U : Finset ℕ → ℝ) :
    (∑ s ∈ forest e r H, W s*m s)-U ∅ =
      ∑ s ∈ forest e r H, W s*(m s-U s-
        ∑ p ∈ children (forest e r H) H s,(p:ℝ)⁻¹*U (insert p s)) := by
  have h0 : ∅ ∈ forest e r H := by simp [forest,A]
  have hE := forest_edges e r H (fun t => W t*U t)
  have hS : (∑ s ∈ forest e r H, ∑ p ∈ children (forest e r H) H s, W (insert p s)*U (insert p s)) =
      -∑ s ∈ forest e r H, W s*∑ p ∈ children (forest e r H) H s,(p:ℝ)⁻¹*U (insert p s) := by
    simp_rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro p hp
    rw [W_insert_min (mem_filter.mp hp).2.1]
    ring
  have hErase := sum_erase_add (s := forest e r H) (fun s => W s*U s) h0
  simp only [W,card_empty,prod_empty,pow_zero,div_one,one_mul] at hErase
  change (∑ a ∈ (forest e r H).erase ∅, W a*U a)+U ∅ = ∑ s ∈ forest e r H,W s*U s at hErase
  rw [← hE,hS] at hErase
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  linarith
end SourceBandCancellation

namespace SourceBandCancellation

def below (H s : Finset ℕ) := H.filter (fun p => ∀ q ∈ s,p<q)

noncomputable def gapS (e : ℕ → ℝ) (r : ℝ) (s : Finset ℕ) := r-∑ q ∈ s,e q

theorem below_insert {H s : Finset ℕ} {p : ℕ} (hp : p ∈ below H s) :
    below H (insert p s) = H.filter (·<p) := by
  have hh := (mem_filter.mp hp).2
  ext q
  simp only [below,mem_filter,forall_mem_insert]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · exact fun h => ⟨h.1,h.2,(fun t ht => h.2.trans (hh t ht))⟩

theorem gapS_insert {H s : Finset ℕ} (e : ℕ → ℝ) (r : ℝ) {p : ℕ} (hp : p ∈ below H s) :
    gapS e r (insert p s) = gapS e r s - e p := by
  have hn : p∉s := fun hh => (lt_irrefl p) ((mem_filter.mp hp).2 p hh)
  simp [gapS,Finset.sum_insert hn,sub_sub,add_comm]

theorem local_admission {H s : Finset ℕ} (e : ℕ → ℝ) (r : ℝ) (hs : s ∈ forest e r H)
    {p : ℕ} (hp : p ∈ below H s) :
    insert p s ∈ forest e r H ↔ ((s.card+1)%2 = 0 →
      max (2*e p) (e p+2) ≤ gapS e r s-e p) := by
  obtain ⟨hpH,hps⟩ := mem_filter.mp hp
  obtain ⟨hsH,hA⟩ := mem_filter.mp hs
  have hj := joint_gate e 0 r (u := s) (v := {p})
    (fun x hx y hy => by simpa only [mem_singleton.mp hy] using hps x hx)
  have hsub := insert_subset hpH (mem_powerset.mp hsH)
  simp only [forest,mem_filter,mem_powerset,hsub,true_and]
  rw [show insert p s = s∪{p} by exact (union_singleton _ _).symm,hj,and_iff_right hA]
  have hsing : ({p} : Finset ℕ).filter (p ≤ ·) = {p} := by ext q; simp; aesop
  simp [A,gapS,hsing]

theorem euler_below (H : Finset ℕ) :
    V H + (∑ p ∈ H, (p:ℝ)⁻¹ * V (H.filter (·<p))) = 1 := by
  classical
  induction H using Finset.induction_on_max with
  | empty => simp [V]
  | insert a H ha ih =>
    have han : a ∉ H := fun hh => (lt_irrefl a) (ha _ hh)
    have hh : (insert a H).filter (· < a) = H := by ext q; simp_all; aesop
    have hk (q : ℕ) (hq : q∈H) : (insert a H).filter (· < q) = H.filter (· < q) := by
      rw [Finset.filter_insert,if_neg (not_lt_of_ge (ha q hq).le)]
    rw [Finset.sum_insert han,hh]
    simp_rw [Finset.sum_congr rfl (fun q hq => by rw [hk q hq] : ∀ q ∈ H,
      (q:ℝ)⁻¹*V ((insert a H).filter (· < q)) = (q:ℝ)⁻¹*V (H.filter (· < q)))]
    have hv : V (insert a H) = (1-(a:ℝ)⁻¹)*V H := by simp [V,han]
    rw [hv]
    linarith only [ih]

theorem expanded_local_defect (H s : Finset ℕ) (F : Finset (Finset ℕ))
    (c m M : ℝ) (b : ℕ → ℝ)
    (hzero : ∀ p ∈ below H s, insert p s ∉ F → b p = 0) :
    c*m-(c*V (below H s))*M-
      ∑ p ∈ children F H s, (p:ℝ)⁻¹*(c*V (H.filter (· < p)))*b p =
    c*(m-1)-(c*V (below H s))*(M-1)-
      ∑ p ∈ below H s, (p:ℝ)⁻¹*(c*V (H.filter (· < p)))*(b p-1) := by
  classical
  have hs : children F H s = (below H s).filter (fun p => insert p s ∈ F) := by
    ext
    simp [children,below,and_assoc]
  have h1 : (∑ p ∈ children F H s, (p:ℝ)⁻¹*(c*V (H.filter (·<p)))*b p) =
      ∑ p ∈ below H s, (p:ℝ)⁻¹*(c*V (H.filter (·<p)))*b p := by
    rw [hs,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : insert p s ∈ F <;> simp [h,hzero p hp]
  have h2 := euler_below (below H s)
  have hf (p : ℕ) (hp : p ∈ below H s) : (below H s).filter (· < p) = H.filter (· < p) := by
    have hh := (mem_filter.mp hp).2
    ext q
    simp only [mem_filter,below]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun t ht => h.2.trans (hh t ht)⟩,h.2⟩⟩
  rw [Finset.sum_congr rfl (fun (p : ℕ) hp => congrArg (fun t => (p:ℝ)⁻¹*V t) (hf p hp))] at h2
  rw [h1]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  have h3 : (∑ p ∈ below H s,(p:ℝ)⁻¹*(c*V (H.filter (· < p)))) =
      c * ∑ p ∈ below H s, (p:ℝ)⁻¹*V (H.filter (· < p)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h3]
  linear_combination -c*h2

end SourceBandCancellation

namespace SourceBandCancellation
open Finset

theorem finite_raw_expansion (w Y z B main : ℝ) (hw : w≤w^2) (hz : w^2≤z)
    (hy : Y ≠ 0) (m : Bool → ℝ → ℝ) (a : Finset ℕ → ℝ) (hroot : a ∅ = main) :
    let e := fun p : ℕ => Real.log (p:ℝ)/Real.log w
    let r := Real.log Y/Real.log w+2-1/100
    let H := P (w^2) z
    let L := P w (w^2)
    let F := forest e r H
    ( ∀ s ∈ F, ∀ p ∈ below H s, insert p s ∉ F → a (insert p s) = 0) →
    B^2*rootSum w Y (P w z) (fun _ _ => 1)-(B*V (P w z))*(B*main)-
      B^2*rootSum w Y H (fun i g => lowPoly e L i g-V L*m i g) =
    B^2 * ∑ s ∈ F, W s * (
      V L*(m (decide (Odd s.card)) (gapS e r s)-1) -
      (V L*V (below H s))*(a s-1) -
      ∑ p ∈ below H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*(a (insert p s)-1)) := by
  intro e r H L F ha
  have hp : ∀ q ∈ H, 0 < q := fun q h => (mem_filter.mp h).2.pos
  rw [root_residual_factor w Y z B main hw hz hy m,root_sum_eq w Y hy _ hp]
  let U := fun s => (V L*V (below H s))*a s
  have hU : U ∅=(V L*V H)*main := by simp [U,below,hroot]
  let f := fun s : Finset ℕ => V L * m (decide (Odd s.card)) (gapS e r s)
  have htel := residual_telescoping e r H f U
  rw [hU] at htel
  have hsum : (∑ s ∈ F,W s*f s) =
      V L*T e 0 r H (fun k g => m (decide (Odd k)) g) := by
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [f,Nat.zero_add,gapS]
    ring
  rw [hsum] at htel
  change V L * (B^2*(T e 0 r H (fun k g => m (decide (Odd k)) g)-V H*main)) = _
  have hsum' : (∑ s ∈ F, W s*(f s-U s-∑ p ∈ children F H s,(p:ℝ)⁻¹*U (insert p s))) =
      ∑ s ∈ F, W s*(V L*(m (decide (Odd s.card)) (gapS e r s)-1)-
      (V L*V (below H s))*(a s-1)-
      ∑ p ∈ below H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*(a (insert p s)-1)) := by
    apply Finset.sum_congr rfl
    intro s hs
    apply congrArg
    have hsub (p : ℕ) (hp : p∈children F H s) : p∈below H s :=
      mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    have hid : (∑ p ∈ children F H s, (p:ℝ)⁻¹*U (insert p s)) =
        ∑ p ∈ children F H s,(p:ℝ)⁻¹*(V L*V (H.filter (· < p)))*a (insert p s) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [U,below_insert (hsub p hp),mul_assoc]
    rw [hid]
    exact expanded_local_defect H s F (V L) _ _ _ (ha s hs)
  rw [hsum'] at htel
  linear_combination B^2*htel
end SourceBandCancellation

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real

def paritySide (n : ℕ) : Side := if Odd n then .odd else .even

noncomputable def cutPrime (z : ℝ) (s : Finset ℕ) : ℝ :=
  if hs : s.Nonempty then s.min' hs else z

noncomputable def state (w R z : ℝ) (s : Finset ℕ) : Node :=
  let v := log (cutPrime z s)/log w
  let g := gapS (primeExponent w) R s
  ⟨paritySide s.card, g/v, g, v, decide (s=∅)⟩

theorem mem_P {a z : ℝ} (ha : 0≤a) (hz : 0≤z) (p : ℕ) :
    p∈P a z ↔ p.Prime ∧ a < (p:ℝ) ∧ (p:ℝ) ≤ z := by
  rw [P,mem_filter,mem_Icc, Nat.succ_le_iff, Nat.floor_lt ha,Nat.le_floor_iff hz]
  tauto

theorem pow_cut {w t : ℝ} (hw : 1<w) (ht : 0<t) :
    w^(log t/log w) = t := by
  rw [rpow_def_of_pos (zero_lt_one.trans hw)]
  field_simp [ne_of_gt (log_pos hw)]
  rw [exp_log ht]

theorem cutPrime_bounds {z w : ℝ} (hz : w^2≤z) (s : Finset ℕ) (hs : s⊆P (w^2) z) :
    w^2 ≤ cutPrime z s ∧ cutPrime z s ≤ z := by
  unfold cutPrime
  split_ifs with hn
  · have h := (mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))
    exact ⟨h.2.1.le,h.2.2⟩
  · exact ⟨hz,le_rfl⟩

theorem below_iff {w z : ℝ} (hz : w^2 ≤ z) {s : Finset ℕ} (hs : s ⊆ P (w^2) z) (q : ℕ) :
    q ∈ below (P (w^2) z) s ↔ q.Prime ∧ w^2 < q ∧
      (if s=∅ then (q:ℝ) ≤ cutPrime z s else (q:ℝ)<cutPrime z s) := by
  by_cases hn : s.Nonempty
  · simp only [below,mem_filter,mem_P (sq_nonneg w) ((sq_nonneg w).trans hz),hn.ne_empty,
      if_false,cutPrime,dif_pos hn,Nat.cast_lt]
    constructor
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2 _ (s.min'_mem hn)⟩
    · rintro ⟨h₁,h₂,h₃⟩
      have hz' := (mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))
      refine ⟨⟨h₁,h₂,le_trans (by exact_mod_cast h₃.le) hz'.2.2⟩,fun p hp => h₃.trans_le (s.min'_le p hp)⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    subst s
    simp [below,cutPrime,mem_P (sq_nonneg w) ((sq_nonneg w).trans hz)]

theorem product_and_high {w z R : ℝ} (hw : 1<w) (hz : w^2 ≤ z) {s : Finset ℕ}
    (hs : s⊆P (w^2) z) :
    referenceProduct w (state w R z s).cutoff (state w R z s).closed =
      V (P w (w^2))*V (below (P (w^2) z) s) ∧
    highPrimes w (state w R z s).cutoff (state w R z s).closed = below (P (w^2) z) s := by
  have hw' := zero_lt_one.trans hw
  have hbound := cutPrime_bounds hz s hs
  have ht := (sq_pos_of_pos hw').trans_le hbound.1
  have hw2 : w ≤ w^2 := by nlinarith
  let t := cutPrime z s
  let closed := decide (s=∅)
  have hcap : w^(state w R z s).cutoff = t := pow_cut hw ht
  have hc : (state w R z s).closed = closed := rfl
  have hcond {q : ℕ} : (if closed then (q:ℝ) ≤ t else (q:ℝ)<t) ↔
      (if s=∅ then (q:ℝ)≤t else (q:ℝ)<t) := by by_cases hh : s=∅ <;> simp [closed,hh]
  have ha : availablePrimes w t closed = P w (w^2) ∪ below (P (w^2) z) s := by
    ext q
    rw [availablePrimes_membership ht.le,mem_union,mem_P hw'.le (sq_nonneg w),below_iff hz hs,hcond]
    by_cases hq : (q:ℝ) ≤ w^2
    · have hg : if s=∅ then (q:ℝ) ≤ t else (q:ℝ)<t := by
        split_ifs with hh
        · exact hq.trans hbound.1
        · have hn := Finset.nonempty_iff_ne_empty.mpr hh
          have hm := ((mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) _).mp (hs (s.min'_mem hn))).2.1
          exact hq.trans_lt (by simpa [t,cutPrime,hn] using hm)
      have hh : ¬ (w^2 < (q:ℝ)) := not_lt.mpr hq
      tauto
    · have hq' := lt_of_not_ge hq
      have hqw : w < (q:ℝ) := hw2.trans_lt hq'
      tauto
  have hd : Disjoint (P w (w^2)) (below (P (w^2) z) s) := by
    apply disjoint_left.mpr
    intro q hq hn
    exact (not_lt_of_ge ((mem_P hw'.le (sq_nonneg w) q).mp hq).2.2)
      ((below_iff hz hs q).mp hn).2.1
  constructor
  · unfold referenceProduct availableProduct
    rw [hcap,hc,ha]
    exact Finset.prod_union hd
  · unfold highPrimes sourcePrimes
    rw [hcap,hc,ha,Real.rpow_ofNat]
    ext q
    rw [mem_filter,mem_union]
    have h₁ := (mem_P hw'.le (sq_nonneg w) q).mp
    have h₂ := (below_iff hz hs q).mp
    constructor
    · rintro ⟨h|h,hq⟩
      · exact False.elim ((not_lt_of_ge (h₁ h).2.2) hq)
      · exact h
    · exact fun h => ⟨Or.inr h,(h₂ h).2.1⟩

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeTiltGeometry PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real

theorem product_boundary {w : ℝ} (hw : 1<w) : referenceProduct w 2 true = V (P w (w^2)) := by
  unfold referenceProduct availableProduct
  rw [Real.rpow_ofNat]
  have he : availablePrimes w (w^2) true = P w (w^2) := by
    ext p
    rw [availablePrimes_membership (sq_nonneg _) true p,mem_P (zero_lt_one.trans hw).le (sq_nonneg _)]
    rfl
  rw [he]
  rfl

theorem below_product {w z : ℝ} (hw : 1<w) (hz : w^2≤z) {p : ℕ} (hp : p ∈ P (w^2) z) :
    referenceProduct w (primeExponent w p) false =
      V (P w (w^2))*V ((P (w^2) z).filter (· < p)) := by
  have h := (product_and_high (R := 0) hw hz (s := {p}) (singleton_subset_iff.mpr hp)).1
  simpa [state,cutPrime,primeExponent,below] using h

noncomputable def reward (w z R : ℝ) (s : Finset ℕ) :=
  let n := state w R z s
  if s=∅ then parentBenchmark n.side n.ratio else benchmark n.side n.ratio

theorem e_high {w z : ℝ} (hw : 1<w) (hz : w^2≤z) {p : ℕ} (hp : p ∈ P (w^2) z) :
    2 < primeExponent w p := by
  obtain ⟨hpr,he,_⟩ := (mem_P (sq_nonneg w) ((sq_nonneg w).trans hz) p).mp hp
  exact (lt_exponent_iff hw (by exact_mod_cast hpr.pos)).mpr (by simpa only [Real.rpow_ofNat] using he)

theorem reward_child {w z R : ℝ} (hw : 1<w) {s : Finset ℕ} {p : ℕ} (hp : p∈below (P (w^2) z) s) :
    reward w z R (insert p s) =
      benchmark (state w R z s).side.flip (childRatio w (state w R z s).gap p) := by
  have hp' := (mem_filter.mp hp).2
  have hn : p ∉ s := fun hh => (lt_irrefl p) (hp' p hh)
  have hsd : paritySide (s.card+1)=(paritySide s.card).flip := by
    by_cases ho : Odd s.card <;> simp [paritySide,Nat.odd_add_one,ho,Side.flip]
  simp only [reward,state,Finset.insert_ne_empty,if_false,card_insert_of_notMem hn,hsd,
    cutPrime,dif_pos (insert_nonempty _ _),inserted_min hp',gapS_insert (primeExponent w) R hp,childRatio]
  have he : log (p:ℝ)/log w ≠ 0 := div_ne_zero (ne_of_gt (log_pos (by
    exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.one_lt))) (ne_of_gt (log_pos hw))
  congr 1
  dsimp only [primeExponent]
  rw [sub_div,div_self he]

theorem reward_current {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Finset ℕ}
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) :
    reward w z R s = parentBenchmark (state w R z s).side (state w R z s).ratio := by
  by_cases hne : s=∅
  · simp [reward,hne]
  · have hn := nonempty_iff_ne_empty.mpr hne
    by_cases hodd : Odd s.card
    · simp [reward,hne,state,paritySide,hodd,parentBenchmark,benchmark]
    · let p := s.min' hn
      have hp : p ∈ s := s.min'_mem hn
      have hfil : s.filter (p ≤ ·) = s := filter_eq_self.mpr fun q hq => s.min'_le q hq
      have hEven := Nat.not_odd_iff_even.mp hodd
      have hi := (mem_filter.mp hs).2 p hp
      simp only [hfil,zero_add, Nat.even_iff.mp hEven,forall_true_left] at hi
      have he : 2 < primeExponent w p := e_high hw hz (mem_powerset.mp (mem_filter.mp hs).1 hp)
      have hratio : 2 ≤ (state w R z s).ratio := by
        change 2 ≤ (gapS (primeExponent w) R s)/(log (cutPrime z s)/log w)
        simp only [cutPrime,dif_pos hn]
        exact (le_div_iff₀ (by linarith : 0 < primeExponent w p)).mpr
          ((le_max_left _ _).trans hi)
      have hside : (state w R z s).side=.even := by simp [state,paritySide,hodd]
      simp only [reward,if_neg hne,hside]
      exact (parent_even_eq_ordinary hratio).symm

theorem rejected {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Finset ℕ}
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) {p : ℕ}
    (hp : p∈below (P (w^2) z) s) (hn : insert p s ∉ forest (primeExponent w) R (P (w^2) z)) :
    reward w z R (insert p s) = 0 := by
  have ha := mt ((local_admission (primeExponent w) R hs hp).mpr) hn
  push Not at ha
  rw [reward_child hw hp]
  have hos : Odd s.card := by
    apply Nat.odd_iff.mpr
    omega
  have he := e_high hw hz (mem_filter.mp hp).1
  have hmax : max (2*primeExponent w p) (primeExponent w p+2) = 2*primeExponent w p :=
    max_eq_left (by linarith)
  rw [hmax] at ha
  have hratio : childRatio w (state w R z s).gap p ≤ 2 := by
    change gapS (primeExponent w) R s/primeExponent w p-1 ≤ 2
    have hh := (div_le_iff₀ (by linarith : 0<primeExponent w p)).mpr
      (by linarith [ha.2] : gapS (primeExponent w) R s ≤ 3*primeExponent w p)
    linarith
  change benchmark (paritySide s.card).flip _=0
  simp [paritySide,hos,Side.flip,benchmark,LinearSieveFunctions.f,hratio]

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeTiltGeometry PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceMertens ReferenceProductsBasics ReferenceLocalResidual
open Finset Real

theorem weighted_residual (w Y z B : ℝ) (hw : 1<w) (hz : w^2≤z)
    (hy : Y ≠ 0) (m : Bool → ℝ → ℝ) (main : ℝ) :
    let r := log Y/log w+2-1/100
    let e := primeExponent w
    let H := P (w^2) z
    let L := P w (w^2)
    (∀ n : ℕ, ∀ g, m (decide (Odd n)) g = benchmark (paritySide n) (g/2)) →
    (parentBenchmark (state w r z ∅).side (state w r z ∅).ratio = main) →
    B^2*rootSum w Y (P w z) (fun _ _ => 1)-(B*V (P w z))*(B*main)-
      B^2*rootSum w Y H (fun i g => lowPoly e L i g-V L*m i g) =
      B^2 * ∑ s ∈ forest e r H, W s*sourceResidual w (state w r z s) := by
  intro r e H L hm hmain
  have hroot : reward w z r ∅=main := by simpa [reward] using hmain
  have ht := finite_raw_expansion w Y z B main (by nlinarith) hz hy m (reward w z r) hroot
    (fun _ hs _ hp hn => rejected hw hz hs hp hn)
  apply ht.trans
  apply congrArg
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  have hl := product_boundary hw
  obtain ⟨hpr,hh⟩ := product_and_high (R := r) hw hz hsub
  apply congrArg
  unfold sourceResidual
  rw [hl,hpr,hh,reward_current hw hz hs,hm s.card]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [reward_child hw hp,below_product hw hz (mem_filter.mp hp).1]
end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open PrimeBinMembership ActualBoundaryDomain
open Finset Real

private theorem ratio_even {w z R : ℝ} (hw : 1<w) (hz : w^2≤z) {s : Finset ℕ} (hn : s.Nonempty)
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) (he : Even s.card) :
    2*(state w R z s).cutoff ≤ (state w R z s).gap := by
  let p := s.min' hn
  have hp : p ∈ s := s.min'_mem hn
  have he' : 2<primeExponent w p := e_high hw hz (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hfil : s.filter (p ≤ ·) = s := filter_eq_self.mpr fun q hq => s.min'_le q hq
  have ht := (mem_filter.mp hs).2 p hp
  simp only [hfil,zero_add,Nat.even_iff.mp he,forall_true_left] at ht
  simpa [state,cutPrime,hn,primeExponent,gapS,p] using ((le_max_left _ _).trans ht : 2*primeExponent w p ≤ _)

theorem geometry {w z R B : ℝ} (hw : 1<w) (hz : w^2≤z) (hB : B=log z/log w)
    (hB4 : 4≤B) (hR : (199/100)*B≤R) {s : Finset ℕ}
    (hs : s∈forest (primeExponent w) R (P (w^2) z)) :
    let n := state w R z s
    Valid n.side n.ratio ∧ Consistent n ∧ BoundaryDomain n.side n.gap ∧ 2≤n.cutoff ∧ n.cutoff≤B := by
  intro n
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  obtain ⟨hl,hr⟩ := cutPrime_bounds hz s hsub
  have hw' := zero_lt_one.trans hw
  have hz' := (sq_pos_of_pos hw').trans_le hz
  have hlow : 2 ≤ n.cutoff := by
    change 2 ≤ log (cutPrime z s)/log w
    rw [le_div_iff₀ (log_pos hw)]
    simpa only [Real.log_pow,Nat.cast_ofNat] using log_le_log (sq_pos_of_pos hw') hl
  have hhigh : n.cutoff ≤ B := by
    rw [hB]
    exact div_le_div_of_nonneg_right (log_le_log ((sq_pos_of_pos hw').trans_le hl) hr) (log_pos hw).le
  have heven : n.side=.even → (198/100)*n.cutoff ≤ n.gap ∧ 4 ≤ n.gap := by
    intro he
    by_cases hne : s.Nonempty
    · have hpar : Even s.card := Nat.not_odd_iff_even.mp (by intro h; simp [n,state,paritySide,h] at he)
      have hf := ratio_even hw hz hne hs hpar
      change 2*n.cutoff ≤ n.gap at hf
      constructor <;> linarith
    · have hs0 := not_nonempty_iff_eq_empty.mp hne
      subst s
      change (198/100)*(log (cutPrime z ∅)/log w) ≤ gapS (primeExponent w) R ∅ ∧ 4 ≤ gapS (primeExponent w) R ∅
      simp only [cutPrime,dif_neg (Finset.not_nonempty_empty),←hB,gapS,sum_empty,sub_zero]
      constructor <;> linarith
  have hodd : n.side=.odd → (95/100)*n.cutoff ≤ n.gap ∧ 2 ≤ n.gap := by
    intro ho
    have hne : s.Nonempty := by
      by_contra! he
      simp [he,n,state,paritySide] at ho
    let p := s.min' hne
    let t := s.erase p
    have hp : p∈s := s.min'_mem hne
    have ht : t∈forest (primeExponent w) R (P (w^2) z) := drop_min hs hne
    have hp' : p∈below (P (w^2) z) t := mem_filter.mpr ⟨hsub hp, fun q hq => s.min'_lt_of_mem_erase_min' hne hq⟩
    have hie : insert p t = s := insert_erase hp
    have hpn : p ∉ t := notMem_erase _ _
    have heg : Even t.card := by
      have hcard : s.card = t.card+1 := by rw [←hie,card_insert_of_notMem hpn]
      have hsodd : Odd s.card := by by_contra h; simp [n,state,paritySide,h] at ho
      rw [hcard,Nat.odd_add_one] at hsodd
      exact Nat.not_odd_iff_even.mp hsodd
    have hgap : n.gap = (state w R z t).gap-n.cutoff := by
      have hh := gapS_insert (primeExponent w) R hp'
      rw [hie] at hh
      simpa [n,state,cutPrime,hne,p,primeExponent] using hh
    by_cases hn : t.Nonempty
    · have hprior := ratio_even hw hz hn ht heg
      have hcut : n.cutoff ≤ (state w R z t).cutoff := by
        have hlt := (mem_filter.mp hp').2 (t.min' hn) (t.min'_mem hn)
        change log (cutPrime z s)/log w ≤ log (cutPrime z t)/log w
        simp only [cutPrime,dif_pos hne,dif_pos hn]
        exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast (mem_filter.mp (hsub hp)).2.pos)
          (by exact_mod_cast hlt.le)) (log_pos hw).le
      constructor <;> linarith
    · have h0 := not_nonempty_iff_eq_empty.mp hn
      have hgap' : n.gap = R-n.cutoff := by simpa [h0,state,gapS] using hgap
      constructor <;> linarith
  have hrat : n.ratio=n.gap/n.cutoff := rfl
  have hpc : 0<n.cutoff := by linarith
  have hcons (hpg : 0<n.gap) : Consistent n := by
    unfold Consistent
    rw [hrat]
    field_simp
  rcases he : n.side with _|_
  · obtain ⟨hg,hd⟩ := heven he
    exact ⟨by change 198/100 ≤ n.ratio; rw [hrat]; exact (le_div_iff₀ hpc).mpr hg,
      hcons (by linarith),hd,hlow,hhigh⟩
  · obtain ⟨hg,hd⟩ := hodd he
    exact ⟨by change 95/100 ≤ n.ratio; rw [hrat]; exact (le_div_iff₀ hpc).mpr hg,
      hcons (by linarith),hd,hlow,hhigh⟩

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open ReferenceHighIntervals ReferenceSourcePrimeSets
open Finset Real

theorem forest_majorant (e : ℕ → ℝ) (r : ℝ) (H : Finset ℕ) :
    (∑ s ∈ forest e r H, |W s|) ≤ exp (∑ p ∈ H, (p:ℝ)⁻¹) := by
  have hW (s : Finset ℕ) : |W s| = ∏ p ∈ s,(p:ℝ)⁻¹ := by
    rw [W,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Finset.prod_nonneg (fun (p : ℕ) _ => Nat.cast_nonneg (α:=ℝ) p))]
    simp [Finset.prod_inv_distrib]
  simp_rw [hW]
  trans ∑ s ∈ H.powerset, ∏ p ∈ s, (p:ℝ)⁻¹
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  rw [←Finset.prod_one_add,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => by
    simpa only [add_comm] using Real.add_one_le_exp ((p:ℝ)⁻¹))

theorem total_prime_mass (HH : PrimeInput7) :
    ∃ K w₀ : ℝ, 0<K ∧ 1<w₀ ∧ ∀ w z B r : ℝ, w₀ ≤ w → w^2≤z →
      B=log z/log w → 2≤B →
      (∑ s ∈ forest (primeExponent w) r (P (w^2) z), |W s|) ≤ K*B := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,hh⟩ := HH
  refine ⟨exp C,w₀,exp_pos _,hw₀,?_⟩
  intro w z B r hw hz hb hB
  have hw' := hw₀.trans_le hw
  have hroot := (product_and_high (s:=∅) (R:=r) hw' hz (empty_subset _)).2
  have hset : highPrimes w B true = P (w^2) z := by
    simpa [state,cutPrime,below,hb] using hroot
  have hmass := (highPrime_mass_eq hw' B true).trans_le (by
    have h := (abs_le.mp (hh w hw 2 B (by norm_num) hB false true)).2
    have he : exp (-c*sqrt (2*log w)) ≤ 1 := (exp_le_one_iff).mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sqrt_nonneg _))
    have hl2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    exact (show harmonicMass w false true 2 B ≤ C+log B by
      linarith only [h,mul_le_mul_of_nonneg_left he hC.le,hl2]))
  apply (forest_majorant _ _ _).trans
  rw [← hset,← exp_log (by linarith : 0<B),← exp_add]
  exact exp_le_exp.mpr (by simpa only [exp_log (by linarith : 0<B)] using hmass)

end SourceBandCancellation.NodeBridge

namespace SourceBandCancellation.NodeBridge
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeHistories FinitePathGeometry ReferenceBenchmarkDecay ReferenceDifferentiation ReferenceSourcePrimeSets
open ReferenceLocalResidual
open Finset Real

theorem literal_lookup (n : ℕ) (g : ℝ) :
    m0 (decide (Odd n)) g = benchmark (paritySide n) (g/2) := by
  have hh (c : ℝ) (k : ℕ) : Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ f v => 1+c*∫ t in (1:ℝ)..max 1 v, f (t-1)/max 1 t) k =
      DelayConstruction.stepApprox c k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [DelayConstruction.stepApprox,ih]; rfl
  by_cases ho : Odd n <;>
    simp only [m0,paritySide,ho,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,
      benchmark,LinearSieveFunctions.F,LinearSieveFunctions.f,LinearSieveFunctions.plus,
      Dickman.rho,DelayConstruction.delay,BuchstabBridge.sieveA,hh]

theorem weighted_frozen (z : ℝ) (hw : 1<wZ z) (hz : (wZ z)^2≤z)
    (hy : (yZ z : ℝ)≠0) (hr :
      (log (yZ z:ℝ)/log (wZ z)+2-1/100)/bZ z ≤ 4) :
    let w := wZ z
    let r := log (yZ z:ℝ)/log w+2-1/100
    raw m0 main0 z = (bZ z)^2 * ∑ s ∈ forest (primeExponent w) r (P (w^2) z),
      W s * sourceResidual w (state w r z s) := by
  intro w r
  have hm : parentBenchmark (state w r z ∅).side (state w r z ∅).ratio = main0 z := by
    have hratio : (state w r z ∅).ratio = r/bZ z := by simp [state,gapS,cutPrime,bZ,w]
    have hside : (state w r z ∅).side=.even := by simp [state,paritySide]
    rw [hside,hratio,parentBenchmark]
    split_ifs with h
    · rfl
    · rw [← LinearSieveFunctions.startingExtension_eq_f _ (le_of_lt (lt_of_not_ge h)) hr]
      rfl
  exact weighted_residual w (yZ z) z (bZ z) hw hz hy m0 (main0 z) literal_lookup hm

end SourceBandCancellation.NodeBridge
end

namespace H3MoveH2

open Filter Finset Real Asymptotics
open scoped Classical Topology
open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
open OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.MertensStrong
open SourceBandCancellation SourceBandCancellation.NodeBridge
open ReferenceMertens ReferenceProductsBasics ReferenceProductErrors ReferenceSourcePrimeSets
open ReferenceProductErrorBounds ReferenceLogScale ReferenceResidualPointwise
open ReferenceResidualSum ReferenceDifferentiation ReferenceLocalResidual
open FinitePathGeometry ActualBoundaryDomain PrimeBinMembership

lemma prime_fact_of_hyp
    (hh : ∃ c A W : ℝ, 0 < c ∧ 0 < A ∧ 1 < W ∧ ∀ w : ℝ, W ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ l h : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p / log w
        if (if l then u ≤ t else u < t) ∧ (if h then t ≤ v else t < v) then (p : ℝ)⁻¹ else 0) - (log v - log u)|
        ≤ A * exp (-c * sqrt (u * log w))) :
    PrimeInput7 := by
  obtain ⟨c, A, W, hc, hA, hW, h⟩ := hh
  refine ⟨c, A, W, hc, hA, hW, ?_⟩
  intro w hw u v hu huv l k
  convert h w hw u v hu huv l k using 1
  unfold harmonicMass OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints.intervalGuard primeExponent
  congr! 5

lemma reference_product_lower [Fact ProductInput7] :
    ∃ w₀ : ℝ, 1 < w₀ ∧ ∀ w : ℝ, w₀ ≤ w →
      ∀ b : ℝ, 2 ≤ b → ∀ closed : Bool, 1 / (4 * b) ≤ referenceProduct w b closed := by
  obtain ⟨c, C, wP, hc, hC, hwP, hP⟩ := reference_product_strong
  have hdec : Tendsto (fun w => C * primeError c w 2) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_one] using log_power_primeError_tendsto C 0 hc
  obtain ⟨wE, hwE⟩ := eventually_atTop.mp (hdec.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨wN, hwN⟩ := eventually_atTop.mp normalization_eventually_bounded
  refine ⟨max wP (max wE wN), hwP.trans_le (le_max_left _ _), ?_⟩
  intro w hw b hb closed
  have hwp : wP ≤ w := (le_max_left _ _).trans hw
  have hwe : wE ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hwn : wN ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have hw1 : 1 < w := hwP.trans_le hwp
  have hb0 : 0 < b := by linarith
  have hD : 0 < normalization w / b := div_pos (normalization_pos hw1) hb0
  have herr : |referenceProduct w b closed / (normalization w / b) - 1| ≤ 1 / 2 := by
    apply (hP w hwp b hb closed).trans
    apply le_trans (mul_le_mul_of_nonneg_left (primeError_antitone hc.le hw1 hb) hC.le)
    exact hwE w hwe
  have hratio : (1 / 2 : ℝ) ≤ referenceProduct w b closed / (normalization w / b) := by
    linarith [(abs_le.mp herr).1]
  have hm := (le_div_iff₀ hD).mp hratio
  have hn := (hwN w hwn).1
  calc
    1 / (4 * b) = ((1 / 2 : ℝ) / b) / 2 := by ring
    _ ≤ (normalization w / b) / 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hn hb0.le) (by norm_num)
    _ ≤ referenceProduct w b closed := by linarith

lemma log_square_le_base {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ w : ℝ in atTop, K * (Real.log w) ^ 2 ≤ w := by
  have h : (fun w : ℝ => K * (Real.log w) ^ 2) =o[atTop] (fun w => w) := by
    simpa only [Real.rpow_ofNat, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) (by norm_num)).const_mul_left K
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (0 : ℝ)] with w hw hw0
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (sq_nonneg _)),
    abs_of_nonneg hw0, one_mul] using hw

lemma main_shift_le {s s' : ℝ} (hs : 2 ≤ s) (hss' : s ≤ s') :
    2 * exp eulerMascheroniConstant * log (s' - 1) / s' -
      2 * exp eulerMascheroniConstant * log (s - 1) / s ≤
    exp eulerMascheroniConstant * (s' - s) := by
  have hs0 : 0 < s := by linarith
  have hs'0 : 0 < s' := by linarith
  have hs1 : 1 ≤ s - 1 := by linarith
  have hs'1 : 1 ≤ s' - 1 := by linarith
  have hlog' : 0 ≤ log (s' - 1) := log_nonneg hs'1
  have hdiv : log (s' - 1) / s' ≤ log (s' - 1) / s :=
    div_le_div_of_nonneg_left hlog' hs0 hss'
  have hdiff : log (s' - 1) - log (s - 1) ≤ (s' - s) / (s - 1) := by
    rw [← log_div (by linarith) (by linarith)]
    have h1 := log_le_sub_one_of_pos (div_pos (by linarith : 0 < s' - 1) (by linarith : 0 < s - 1))
    have h2 : (s' - 1) / (s - 1) - 1 = (s' - s) / (s - 1) := by
      field_simp [(show s - 1 ≠ 0 by linarith)]; ring
    linarith
  have hquot : log (s' - 1) / s' - log (s - 1) / s ≤ (s' - s) / 2 := by
    have h1 : (log (s' - 1) - log (s - 1)) / s ≤ ((s' - s) / (s - 1)) / s :=
      div_le_div_of_nonneg_right hdiff hs0.le
    have h2 : ((s' - s) / (s - 1)) / s = (s' - s) / (s * (s - 1)) := by
      rw [div_div, mul_comm (s - 1) s]
    have h3 : (s' - s) / (s * (s - 1)) ≤ (s' - s) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by nlinarith)
    have h4 : log (s' - 1) / s - log (s - 1) / s = (log (s' - 1) - log (s - 1)) / s := by ring
    linarith
  have hm := mul_le_mul_of_nonneg_left hquot (show 0 ≤ 2 * exp eulerMascheroniConstant by positivity)
  have hL : 2 * exp eulerMascheroniConstant * log (s' - 1) / s' -
      2 * exp eulerMascheroniConstant * log (s - 1) / s =
      2 * exp eulerMascheroniConstant * (log (s' - 1) / s' - log (s - 1) / s) := by ring
  have hR : 2 * exp eulerMascheroniConstant * ((s' - s) / 2) =
      exp eulerMascheroniConstant * (s' - s) := by ring
  linarith

lemma m0_eq_f {i : Bool} {t : ℝ} (ht : t ≠ 0) :
    let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1 + c * ∫ x in (1 : ℝ)..max 1 v, g (x - 1) / max 1 x) ⌈u⌉₊ u
    m0 i t = exp eulerMascheroniConstant / (t / 2) *
      (if i then d 1 (t / 2 - 1) + d (-1) (t / 2 - 1)
       else if t / 2 ≤ 2 then 0 else d 1 (t / 2 - 1) - d (-1) (t / 2 - 1)) := by
  intro d
  unfold m0
  dsimp only
  have hmul : ∀ X : ℝ, (2 * exp eulerMascheroniConstant) * X / (2 * (t / 2)) =
      exp eulerMascheroniConstant / (t / 2) * X := by
    intro X
    have ht2 : t / 2 ≠ 0 := by intro h; apply ht; linarith
    field_simp [ht2]
  cases i
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs
    · ring
    · exact hmul _
  · simp only [ite_true]
    exact hmul _

lemma referenceProduct_eq_V {w z b' : ℝ} (hw : 1 < w) (hz : w ^ 2 ≤ z) (hb' : b' = log z / log w) :
    referenceProduct w b' true = V (P w z) := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := (sq_pos_of_pos hw0).trans_le hz
  have hpow : w ^ b' = z := by rw [hb']; exact pow_cut hw hz0
  unfold referenceProduct availableProduct V
  rw [hpow]
  congr 1
  ext p
  rw [availablePrimes_membership hz0.le true p, mem_P hw0.le hz0.le p]
  simp only [ite_true]

lemma residual_sum_bound {cR CR Wu KM w z b' r : ℝ}
    (hCR : 0 < CR) (hWu : 0 < Wu)
    (hw1 : 1 < w) (hz : w ^ 2 ≤ z) (hb' : b' = log z / log w) (hb'4 : 4 ≤ b')
    (hr_lo' : 199 / 100 * b' ≤ r)
    (hRes : ∀ n : PrimeHistories.Node, Valid n.side n.ratio → Consistent n → 2 ≤ n.cutoff →
      BoundaryDomain n.side n.gap →
      |sourceResidual w n| ≤ CR * weight n.side n.ratio * (1 + log n.cutoff) * primeError cR w 2)
    (hW_le : ∀ i s, Valid i s → weight i s ≤ Wu)
    (hMass : ∑ s ∈ forest (primeExponent w) r (P (w ^ 2) z), |W s| ≤ KM * b') :
    |∑ s ∈ forest (primeExponent w) r (P (w ^ 2) z), W s * sourceResidual w (state w r z s)| ≤
      (KM * b') * (CR * Wu * (1 + log b') * primeError cR w 2) := by
  have hE := primeError_pos cR w 2
  have hlogb'_nn : 0 ≤ 1 + log b' := by linarith [log_nonneg (show 1 ≤ b' by linarith)]
  have hpt : ∀ s ∈ forest (primeExponent w) r (P (w ^ 2) z),
      |W s * sourceResidual w (state w r z s)| ≤
        |W s| * (CR * Wu * (1 + log b') * primeError cR w 2) := by
    intro s hs
    obtain ⟨hval, hcons, hdom, hcut2, hcutb'⟩ := geometry hw1 hz hb' hb'4 hr_lo' hs
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 := hRes (state w r z s) hval hcons hcut2 hdom
    have h2 := hW_le _ _ hval
    have h3 : 1 + log (state w r z s).cutoff ≤ 1 + log b' := by
      linarith [log_le_log (by linarith) hcutb']
    have h4 : 0 ≤ 1 + log (state w r z s).cutoff := by
      linarith [log_nonneg (show 1 ≤ (state w r z s).cutoff by linarith)]
    have hwt_nn : 0 ≤ weight (state w r z s).side (state w r z s).ratio := (weight_pos hval).le
    calc
      |sourceResidual w (state w r z s)|
          ≤ CR * weight (state w r z s).side (state w r z s).ratio *
            (1 + log (state w r z s).cutoff) * primeError cR w 2 := h1
      _ ≤ CR * Wu * (1 + log b') * primeError cR w 2 := by gcongr
  calc
    |∑ s ∈ forest (primeExponent w) r (P (w ^ 2) z), W s * sourceResidual w (state w r z s)|
        ≤ ∑ s ∈ forest (primeExponent w) r (P (w ^ 2) z), |W s * sourceResidual w (state w r z s)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ forest (primeExponent w) r (P (w ^ 2) z),
          |W s| * (CR * Wu * (1 + log b') * primeError cR w 2) := Finset.sum_le_sum hpt
    _ = (∑ s ∈ forest (primeExponent w) r (P (w ^ 2) z), |W s|) *
          (CR * Wu * (1 + log b') * primeError cR w 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ (KM * b') * (CR * Wu * (1 + log b') * primeError cR w 2) :=
      mul_le_mul_of_nonneg_right hMass (by positivity)

lemma boundary_sum_match {w z b' r CB : ℝ}
    (hw1 : 1 < w) (hz : w ^ 2 ≤ z) (hb' : b' = log z / log w) (hb'4 : 4 ≤ b')
    (hr_lo' : 199 / 100 * b' ≤ r)
    (Y : ℝ) (hY_ne : Y ≠ 0) (hr_Y : log Y / log w + 2 - 1 / 100 = r)
    (hbnd_raw :
      let e := fun p : ℕ => log p / log w
      let P_b := (Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ => w ^ 2 < (p : ℝ) ∧ (true = true ∨ (p : ℝ) < w ^ b')
      let L := (Icc (⌊w⌋₊ + 1) ⌊w ^ 2⌋₊).filter Nat.Prime
      let F (P : Finset ℕ) (i : Bool) (v : ℝ) := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter (p ≤ ·)
        (if i then Odd t.card else Even t.card) → max (2 * e p) (e p + 2) ≤ v - ∑ q ∈ t, e q
      let a := fun s : Finset ℕ => (-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))
      let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
        (fun _ g v => 1 + c * ∫ t in (1 : ℝ)..max 1 v, g (t - 1) / max 1 t) ⌈u⌉₊ u
      let f (i : Bool) (s : ℝ) := exp eulerMascheroniConstant / s *
        (if i then d 1 (s - 1) + d (-1) (s - 1) else if s ≤ 2 then 0 else d 1 (s - 1) - d (-1) (s - 1))
      |∑ u ∈ F P_b false r, a u * (let t := r - ∑ q ∈ u, e q; let i := decide (Odd u.card)
        (∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2))| ≤ CB / b' ^ 2) :
    |rootSum w Y (P (w ^ 2) z)
      (fun i g => lowPoly (primeExponent w) (P w (w ^ 2)) i g - V (P w (w ^ 2)) * m0 i g)| ≤
      CB / b' ^ 2 := by
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := (sq_pos_of_pos hw0).trans_le hz
  have hwb' : w ^ b' = z := by rw [hb']; exact pow_cut hw1 hz0
  have hH_eq : P (w ^ 2) z =
      (Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ => w ^ 2 < (p : ℝ) ∧ (true = true ∨ (p : ℝ) < w ^ b') := by
    ext p
    rw [hwb', mem_P (sq_nonneg w) hz0.le p]
    simp only [mem_filter, Nat.mem_primesLE, true_or, and_true]
    rw [Nat.le_floor_iff hz0.le]
    tauto
  have hsum_eq : rootSum w Y (P (w ^ 2) z)
      (fun i g => lowPoly (primeExponent w) (P w (w ^ 2)) i g - V (P w (w ^ 2)) * m0 i g) =
      let e := fun p : ℕ => log p / log w
      let P_b := (Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ => w ^ 2 < (p : ℝ) ∧ (true = true ∨ (p : ℝ) < w ^ b')
      let L := (Icc (⌊w⌋₊ + 1) ⌊w ^ 2⌋₊).filter Nat.Prime
      let F (P : Finset ℕ) (i : Bool) (v : ℝ) := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter (p ≤ ·)
        (if i then Odd t.card else Even t.card) → max (2 * e p) (e p + 2) ≤ v - ∑ q ∈ t, e q
      let a := fun s : Finset ℕ => (-1 : ℝ) ^ s.card / (∏ p ∈ s, (p : ℝ))
      let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
        (fun _ g v => 1 + c * ∫ t in (1 : ℝ)..max 1 v, g (t - 1) / max 1 t) ⌈u⌉₊ u
      let f (i : Bool) (s : ℝ) := exp eulerMascheroniConstant / s *
        (if i then d 1 (s - 1) + d (-1) (s - 1) else if s ≤ 2 then 0 else d 1 (s - 1) - d (-1) (s - 1))
      ∑ u ∈ F P_b false r, a u * (let t := r - ∑ q ∈ u, e q; let i := decide (Odd u.card)
        (∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2)) := by
    rw [root_sum_eq w Y hY_ne (P (w ^ 2) z) (fun q hq => (mem_filter.mp hq).2.pos), hr_Y]
    unfold T
    dsimp only
    have hset_eq : (P (w ^ 2) z).powerset.filter (A (fun p : ℕ => log (p : ℝ) / log w) 0 r) =
        ((Nat.primesLE ⌊w ^ b'⌋₊).filter fun p : ℕ => w ^ 2 < (p : ℝ) ∧ (true = true ∨ (p : ℝ) < w ^ b')).powerset.filter
          (fun s : Finset ℕ => ∀ p : ℕ, p ∈ s → let t := s.filter (p ≤ ·)
            (if false then Odd t.card else Even t.card) →
              max (2 * (log (p : ℝ) / log w)) (log (p : ℝ) / log w + 2) ≤ r - ∑ q ∈ t, log (q : ℝ) / log w) := by
      rw [← hH_eq]
      ext s
      simp only [mem_filter, A, zero_add, Bool.false_eq_true, ite_false]
      apply and_congr_right; intro _
      refine forall_congr' fun (p : ℕ) => forall_congr' fun _ => ?_
      simp only [Nat.even_iff]
    apply Finset.sum_congr hset_eq
    intro u hu
    have hu_for : u ∈ forest (primeExponent w) r (P (w ^ 2) z) := by
      rw [forest, show primeExponent w = (fun p : ℕ => log (p : ℝ) / log w) from rfl, hset_eq]
      exact hu
    have hgeom := geometry hw1 hz hb' hb'4 hr_lo' hu_for
    have hdom := hgeom.2.2.1
    have hgap2 : 2 ≤ (state w r z u).gap := by
      cases hs : (state w r z u).side <;> simp only [hs, BoundaryDomain] at hdom <;> linarith
    have ht_ne : r - ∑ q ∈ u, log (q : ℝ) / log w ≠ 0 := by
      change (state w r z u).gap ≠ 0; linarith
    simp only [zero_add]
    apply congrArg (W u * ·)
    apply congrArg₂ (· - ·)
    · unfold lowPoly
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s; simp [primeExponent, P]
    · exact congrArg (V (P w (w ^ 2)) * ·) (m0_eq_f ht_ne)
  rw [hsum_eq]
  exact hbnd_raw

lemma moving_err_combine {S Vval b b' r w K η CB KM CR Wu E : ℝ}
    (hη : 0 < η) (hCB : 0 < CB) (hKM : 0 < KM) (hCR : 0 < CR) (hWu : 0 < Wu) (hE : 0 < E)
    (hlogw1 : 1 ≤ log w) (hb10 : 10 ≤ b) (hbCB : 24 * CB / η ≤ b)
    (hbExp : 9 * exp eulerMascheroniConstant / η ≤ b)
    (hb'_le_b : b' ≤ b) (hb_sub_b' : b - b' ≤ 1 / b) (hb'_half : b / 2 ≤ b')
    (hb'_4 : 4 ≤ b') (hlogb' : log b' ≤ log w) (hb_hi : b ≤ K * (log w) ^ 2)
    (hr_lo : 2 ≤ r / b) (hr_hi : r / b ≤ 11 / 5)
    (hV_low : 1 / (4 * b') ≤ Vval)
    (hpoly_le : 8 * KM * CR * Wu * K ^ 2 * (log w) ^ 5 * E ≤ η / 3)
    (hsum_upper : S ≤ Vval * (2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b')) +
      CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E)) :
    S ≤ (2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b) + η) * Vval := by
  have hb0 : 0 < b := by linarith only [hb10]
  have hb'_pos : 0 < b' := by linarith only [hb'_4]
  have hV_pos : 0 < Vval := lt_of_lt_of_le (by positivity) hV_low
  have h1_le_4bV : 1 ≤ 4 * b' * Vval := by
    have := (div_le_iff₀ (by positivity : 0 < 4 * b')).mp hV_low
    linarith only [this]
  have herr1 : 4 * CB / b' ≤ η / 3 := by
    have h1 : 4 * CB / b' ≤ 8 * CB / b := by
      rw [div_le_div_iff₀ hb'_pos hb0]; nlinarith only [hb'_half, hCB]
    have h2 : 8 * CB / b ≤ η / 3 := by
      rw [div_le_iff₀ hb0]
      have := (div_le_iff₀ hη).mp hbCB
      linarith only [this]
    linarith only [h1, h2]
  have herr2 : 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E)) ≤ η / 3 := by
    have hb'sq : b' ^ 2 ≤ K ^ 2 * (log w) ^ 4 := by
      have h1 : b' ≤ K * (log w) ^ 2 := hb'_le_b.trans hb_hi
      nlinarith only [mul_self_le_mul_self hb'_pos.le h1]
    have hL : 1 + log b' ≤ 2 * log w := by linarith only [hlogb', hlogw1]
    have hpoly : 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E)) ≤
        8 * KM * CR * Wu * K ^ 2 * (log w) ^ 5 * E := by
      have h1 : b' ^ 2 * (1 + log b') ≤ (K ^ 2 * (log w) ^ 4) * (2 * log w) := by
        calc
          b' ^ 2 * (1 + log b') ≤ b' ^ 2 * (2 * log w) := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
          _ ≤ (K ^ 2 * (log w) ^ 4) * (2 * log w) := mul_le_mul_of_nonneg_right hb'sq (by positivity)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * KM * CR * Wu by positivity)) hE.le
      linarith only [h2]
    exact hpoly.trans hpoly_le
  have herr3 : 2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b') -
      2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b) ≤ η / 3 := by
    have hr0 : 0 ≤ r := by
      have := (le_div_iff₀ hb0).mp hr_lo
      linarith only [this, hb0]
    have hs_le : r / b ≤ r / b' := div_le_div_of_nonneg_left hr0 hb'_pos hb'_le_b
    have hshift := main_shift_le hr_lo hs_le
    have hs_diff : r / b' - r / b ≤ 3 / b := by
      have heq : r / b' - r / b = (r / b) * ((b - b') / b') := by
        field_simp [hb0.ne', hb'_pos.ne']
      have h1 : (b - b') / b' ≤ (1 / b) / (b / 2) := by
        calc
          (b - b') / b' ≤ (1 / b) / b' := div_le_div_of_nonneg_right hb_sub_b' hb'_pos.le
          _ ≤ (1 / b) / (b / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hb'_half
      have h2 : (1 / b) / (b / 2) = 2 / b ^ 2 := by field_simp [hb0.ne']
      have h3 : (r / b) * ((b - b') / b') ≤ (11 / 5) * (2 / b ^ 2) := by
        apply mul_le_mul hr_hi (by linarith only [h1, h2]) (div_nonneg (by linarith only [hb'_le_b]) hb'_pos.le) (by norm_num)
      have h4 : (11 / 5 : ℝ) * (2 / b ^ 2) ≤ 3 / b := by
        rw [show (11 / 5 : ℝ) * (2 / b ^ 2) = 22 / (5 * b ^ 2) by ring,
          div_le_div_iff₀ (by positivity) hb0]
        nlinarith only [hb10]
      linarith only [heq, h3, h4]
    have h3exp : exp eulerMascheroniConstant * (3 / b) ≤ η / 3 := by
      rw [show exp eulerMascheroniConstant * (3 / b) = 3 * exp eulerMascheroniConstant / b by ring,
        div_le_iff₀ hb0]
      have := (div_le_iff₀ hη).mp hbExp
      linarith only [this]
    calc
      2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b') -
          2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b)
          ≤ exp eulerMascheroniConstant * (r / b' - r / b) := hshift
      _ ≤ exp eulerMascheroniConstant * (3 / b) :=
        mul_le_mul_of_nonneg_left hs_diff (exp_pos _).le
      _ ≤ η / 3 := h3exp
  have hmul_err : CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E) ≤
      (4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval := by
    have hnn : 0 ≤ CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E) := by
      have hL : 0 ≤ 1 + log b' := by linarith only [log_nonneg (show 1 ≤ b' by linarith only [hb'_4])]
      positivity
    have hstep := mul_le_mul_of_nonneg_left h1_le_4bV hnn
    have heq : (CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * E)) * (4 * b' * Vval) =
        (4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval := by
      field_simp [hb'_pos.ne']
    linarith only [hstep, heq]
  calc
    S ≤ Vval * (2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b')) +
        (4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval := by
      linarith only [hsum_upper, hmul_err]
    _ = (2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b') +
        4 * CB / b' + 4 * b' * ((KM * b') * (CR * Wu * (1 + log b') * E))) * Vval := by ring
    _ ≤ (2 * exp eulerMascheroniConstant * log (r / b - 1) / (r / b) + η) * Vval := by
      apply mul_le_mul_of_nonneg_right _ hV_pos.le
      linarith only [herr1, herr2, herr3]

end H3MoveH2

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  open Filter Finset Real OAI.Erdos970 OAI.Erdos970.NumberTheoryLean
    OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
    OAI.Erdos970.ErdosPrimeInputs.MertensStrong
    SourceBandCancellation SourceBandCancellation.NodeBridge
    ReferenceMertens ReferenceProductsBasics ReferenceProductErrors ReferenceSourcePrimeSets
    ReferenceProductErrorBounds ReferenceLogScale ReferenceResidualPointwise
    ReferenceResidualSum ReferenceDifferentiation ReferenceLocalResidual
    FinitePathGeometry ActualBoundaryDomain in
  intro hHarm hProd hBnd K η hK hη
  have : Fact PrimeInput7 := ⟨H3MoveH2.prime_fact_of_hyp hHarm⟩
  have : Fact ProductInput7 := ⟨hProd⟩
  obtain ⟨CB, NB, WB, hCB, hBnd'⟩ := hBnd
  obtain ⟨cR, CR, wR, hcR, hCR, hwR, hRes⟩ := source_residual_pointwise
  obtain ⟨Wu, hWu, hW_le⟩ := uniform_weight_bound
  obtain ⟨KM, wM, hKM, hwM, hMass⟩ := total_prime_mass (H3MoveH2.prime_fact_of_hyp hHarm)
  obtain ⟨wV, hwV, hV_lo⟩ := H3MoveH2.reference_product_lower
  obtain ⟨wS, hwS⟩ := eventually_atTop.mp (H3MoveH2.log_square_le_base hK.le)
  have hdec := log_power_primeError_tendsto (8 * KM * CR * Wu * K ^ 2) 5 hcR
  obtain ⟨wE, hwE⟩ := eventually_atTop.mp
    (hdec.eventually (eventually_le_nhds (show (0 : ℝ) < η / 3 by linarith)))
  let N0 : ℝ := max (max (max (NB + 1) 10) (24 * CB / η)) (9 * exp eulerMascheroniConstant / η)
  let W0 : ℝ := max (max (max WB (max wR wM)) (max wV (max wS wE))) (exp 1)
  refine ⟨N0, W0, ?_⟩
  intro w hw m hm_pr b hb_lo hb_hi r hr_lo hr_hi P_target e_target F_target
  have hwB : WB ≤ w := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hw
  have hwR' : wR ≤ w := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hw
  have hwM' : wM ≤ w := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hw
  have hwV' : wV ≤ w := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hw
  have hwS' : wS ≤ w := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hw
  have hwE' : wE ≤ w := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hw
  have hwExp : exp 1 ≤ w := le_trans (le_max_right _ _) hw
  have hlogw1 : 1 ≤ log w := by simpa only [log_exp] using log_le_log (exp_pos 1) hwExp
  have hw1 : 1 < w := lt_of_lt_of_le (by linarith [add_one_le_exp (1 : ℝ)]) hwExp
  have hw0 : 0 < w := by linarith
  have hlogw : 0 < log w := by linarith
  have hbNB : NB + 1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hb_lo
  have hb10 : 10 ≤ b := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hb_lo
  have hbCB : 24 * CB / η ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb_lo
  have hbExp : 9 * exp eulerMascheroniConstant / η ≤ b := le_trans (le_max_right _ _) hb_lo
  have hb0 : 0 < b := by linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pr.pos
  have hlogm_ge_b : b ≤ log (m : ℝ) := by
    have heq : log (m : ℝ) = b * log w := by
      dsimp [b]; exact (div_mul_cancel₀ _ hlogw.ne').symm
    nlinarith
  have hm_ge_b1 : b + 1 ≤ (m : ℝ) := by
    have h1 := exp_le_exp.mpr hlogm_ge_b
    rw [exp_log hm_pos] at h1
    linarith [add_one_le_exp b]
  let z : ℝ := ((m - 1 : ℕ) : ℝ)
  have hz_eq : z = (m : ℝ) - 1 := by
    dsimp [z]; rw [Nat.cast_sub hm_pr.one_le, Nat.cast_one]
  have hz_ge_b : b ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hfloor_z : ⌊z⌋₊ = m - 1 := by
    dsimp [z]; exact Nat.floor_natCast (m - 1)
  let b' : ℝ := log z / log w
  have hb'_le_b : b' ≤ b := by
    dsimp [b', b]
    exact div_le_div_of_nonneg_right (log_le_log hz0 (by linarith)) hlogw.le
  have hb_sub_b' : b - b' ≤ 1 / b := by
    have hdiff : b - b' = log ((m : ℝ) / z) / log w := by
      dsimp [b, b']
      rw [← sub_div, ← log_div hm_pos.ne' hz0.ne']
    have hlog_le : log ((m : ℝ) / z) ≤ 1 / z := by
      have h1 := log_le_sub_one_of_pos (div_pos hm_pos hz0)
      have h2 : (m : ℝ) / z - 1 = 1 / z := by
        rw [hz_eq]; field_simp [(show (m : ℝ) - 1 ≠ 0 by linarith)]; ring
      linarith
    have h1 : log ((m : ℝ) / z) / log w ≤ (1 / z) / log w :=
      div_le_div_of_nonneg_right hlog_le hlogw.le
    have h2 : (1 / z) / log w ≤ 1 / z := div_le_self (by positivity) hlogw1
    have h3 : 1 / z ≤ 1 / b := one_div_le_one_div_of_le hb0 hz_ge_b
    linarith
  have hb'_ge_sub1 : b - 1 ≤ b' := by
    have : 1 / b ≤ 1 := (div_le_one hb0).mpr (by linarith)
    linarith
  have hb'_NB : NB ≤ b' := by linarith
  have hb'_4 : 4 ≤ b' := by linarith
  have hb'_pos : 0 < b' := by linarith
  have hb'_half : b / 2 ≤ b' := by linarith
  have hb_le_w : b ≤ w := hb_hi.trans (hwS w hwS')
  have hlogb'_le_logw : log b' ≤ log w := log_le_log hb'_pos (hb'_le_b.trans hb_le_w)
  have hr_ge_2b : 2 * b ≤ r := (le_div_iff₀ hb0).mp hr_lo
  have hr_le_115b : r ≤ (11 / 5 : ℝ) * b := (div_le_iff₀ hb0).mp hr_hi
  have hr_lo' : 199 / 100 * b' ≤ r := by linarith
  have hr_hi' : r ≤ 23 / 10 * b' := by
    have hinv : 1 / b ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hb10
    have h22 : 22 * b ≤ 23 * b' := by linarith
    linarith
  have hz_ge_w2 : w ^ 2 ≤ z := by
    have h1 : w ^ (2 : ℝ) ≤ w ^ b' := Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith)
    rw [Real.rpow_two, pow_cut hw1 hz0] at h1
    exact h1
  let Y : ℝ := exp ((r - 2 + 1 / 100) * log w)
  have hY_ne : Y ≠ 0 := (exp_pos _).ne'
  have hr_Y : log Y / log w + 2 - 1 / 100 = r := by
    dsimp [Y]
    rw [log_exp, mul_div_cancel_right₀ _ hlogw.ne']
    ring
  let main : ℝ := 2 * exp eulerMascheroniConstant * log (r / b' - 1) / (r / b')
  have hmain_eq : parentBenchmark (state w r z ∅).side (state w r z ∅).ratio = main := by
    have hratio : (state w r z ∅).ratio = r / b' := by simp [state, gapS, cutPrime, b']
    have hside : (state w r z ∅).side = .even := by simp [state, paritySide]
    rw [hside, hratio, parentBenchmark]
    have hle4 : r / b' ≤ 4 := (div_le_iff₀ hb'_pos).mpr (by linarith)
    split_ifs with h
    · rfl
    · rw [← LinearSieveFunctions.startingExtension_eq_f _ (le_of_lt (lt_of_not_ge h)) hle4]
      rfl
  have hwr := weighted_residual w Y z 1 hw1 hz_ge_w2 hY_ne m0 main literal_lookup (by
    simpa only [hr_Y] using hmain_eq)
  simp only [one_pow, one_mul, hr_Y] at hwr
  have hPwz_eq : P w z = P_target := by
    ext p
    rw [mem_P hw0.le hz0.le p]
    simp only [P_target, mem_filter, Nat.mem_primesLE]
    rw [← Nat.le_floor_iff hz0.le, hfloor_z]
    tauto
  have hroot_target : rootSum w Y (P w z) (fun _ _ => 1) =
      ∑ s ∈ F_target, (-1 : ℝ) ^ s.card / ∏ p ∈ s, (p : ℝ) := by
    rw [root_sum_eq w Y hY_ne (P w z) (fun q hq => (mem_filter.mp hq).2.pos), hr_Y]
    simp only [T, mul_one, hPwz_eq]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [mem_filter, A, F_target, e_target, zero_add]
    apply and_congr_right; intro _
    refine forall_congr' fun p => forall_congr' fun _ => ?_
    simp only [Nat.even_iff]
  have hbnd_est := H3MoveH2.boundary_sum_match hw1 hz_ge_w2 rfl hb'_4 hr_lo' Y hY_ne hr_Y
    (hBnd' w b' r true hwB hb'_NB hlogb'_le_logw hr_lo' hr_hi')
  have hres_est := H3MoveH2.residual_sum_bound hCR hWu hw1 hz_ge_w2 rfl hb'_4 hr_lo'
    (hRes w hwR') hW_le (hMass w z b' r hwM' hz_ge_w2 rfl (by linarith only [hb'_4]))
  have hV_low : 1 / (4 * b') ≤ V (P w z) := by
    rw [← H3MoveH2.referenceProduct_eq_V hw1 hz_ge_w2 rfl]
    exact hV_lo w hwV' b' (by linarith only [hb'_4]) true
  have hsum_upper : ∑ s ∈ F_target, (-1 : ℝ) ^ s.card / ∏ p ∈ s, (p : ℝ) ≤
      V (P w z) * main + CB / b' ^ 2 + (KM * b') * (CR * Wu * (1 + log b') * primeError cR w 2) := by
    have h1 := (abs_le.mp hbnd_est).2
    have h2 := (abs_le.mp hres_est).2
    rw [← hroot_target]
    linarith only [hwr, h1, h2]
  have hV_target : V (P w z) = ∏ p ∈ P_target, (1 - (p : ℝ)⁻¹) := by
    rw [hPwz_eq]; rfl
  rw [← hV_target]
  exact H3MoveH2.moving_err_combine hη hCB hKM hCR hWu (primeError_pos cR w 2) hlogw1 hb10 hbCB hbExp
    hb'_le_b hb_sub_b' hb'_half hb'_4 hlogb'_le_logw hb_hi hr_lo hr_hi hV_low (hwE w hwE') hsum_upper
