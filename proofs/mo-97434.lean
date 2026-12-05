import OMAStatements.S_mo_97434
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace W102

lemma ae_eq_preimage_of_modif {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B B' : ℝ≥0 → Ω → ℝ) (h : ∀ t, B t =ᵐ[P] B' t) (A : Set (ℝ≥0 → ℝ))
    (hA : MeasurableSet A) :
    ((fun ω t => B t ω) ⁻¹' A : Set Ω) =ᵐ[P] ((fun ω t => B' t ω) ⁻¹' A : Set Ω) := by
  let m : MeasurableSpace (ℝ≥0 → ℝ) :=
    { MeasurableSet' := fun A =>
        ((fun ω t => B t ω) ⁻¹' A : Set Ω) =ᵐ[P] ((fun ω t => B' t ω) ⁻¹' A : Set Ω)
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs => by
        simpa [Set.preimage_compl] using hs.compl
      measurableSet_iUnion := fun f hf => by
        simpa [Set.preimage_iUnion] using Filter.EventuallyEq.countable_iUnion hf }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)) ≤ m := by
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨t, s, hs, rfl⟩
    show _ =ᵐ[P] _
    filter_upwards [h t] with ω hω
    show (B t ω ∈ s) = (B' t ω ∈ s)
    rw [hω]
  exact hle A hA

theorem main_meas {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (ε τ : ℝ≥0)
    (hτ0 : 0 < τ) (hτε : τ < ε)
    (A : Set (ℝ≥0 → ℝ)) (hA : MeasurableSet A) (hdep : OMA.S_mo_97434.DependsOnlyAfter ε A)
    (x : ℝ) :
    OMA.S_mo_97434.prob P B x A =
      ∫ y : ℝ, OMA.S_mo_97434.prob P B (x + y) (OMA.S_mo_97434.delayed τ A) *
        (Real.exp (-y ^ 2 / (2 * (τ : ℝ))) / Real.sqrt (2 * Real.pi * (τ : ℝ))) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let Bm : Ω → (ℝ≥0 → ℝ) := fun ω t => B t ω
  let Wm : Ω → (ℝ≥0 → ℝ) := fun ω t => B (τ + t) ω - B τ ω
  let Z : Ω → ℝ := B τ
  have mBm : Measurable Bm := measurable_pi_lambda _ hmeas
  have mWm : Measurable Wm := measurable_pi_lambda _ (fun t => (hmeas _).sub (hmeas _))
  have mZ : Measurable Z := hmeas τ
  have hlaw : P.map Wm = P.map Bm := by
    refine IsProjectiveLimit.unique (P := fun I => (P.map Bm).map I.restrict) ?_ (fun I => rfl)
    intro I
    show _ = (P.map Bm).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) mWm,
      Measure.map_map (Finset.measurable_restrict I) mBm]
    exact ((hB.shift τ).hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm
  have hind : IndepFun Z Wm P := by
    have h := hB.indepFun_shift τ
    have h2 : IndepFun Wm Z P :=
      h.comp measurable_id (measurable_pi_apply (⟨τ, le_refl τ⟩ : Set.Iic τ))
    exact h2.symm
  have hprod : P.map (fun ω => (Z ω, Wm ω)) = (P.map Z).prod (P.map Wm) :=
    (indepFun_iff_map_prod_eq_prod_map_map mZ.aemeasurable mWm.aemeasurable).1 hind
  have hZlaw : P.map Z = gaussianReal 0 τ := (hB.hasLaw_eval τ).map_eq
  let Φ : ℝ → (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun y w t => x + y + w (t - τ)
  let S : Set (ℝ × (ℝ≥0 → ℝ)) := {p | Φ p.1 p.2 ∈ A}
  have mΦ : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => Φ p.1 p.2) := by
    refine measurable_pi_lambda _ (fun t => ?_)
    exact (measurable_const.add measurable_fst).add
      ((measurable_pi_apply (t - τ)).comp measurable_snd)
  have mS : MeasurableSet S := mΦ hA
  have hL : {ω | (fun t => x + B t ω) ∈ A} = (fun ω => (Z ω, Wm ω)) ⁻¹' S := by
    ext ω
    show (fun t => x + B t ω) ∈ A ↔ (fun t => x + B τ ω + (B (τ + (t - τ)) ω - B τ ω)) ∈ A
    apply hdep
    intro t ht
    have : τ + (t - τ) = t := add_tsub_cancel_of_le (le_of_lt (hτε.trans ht))
    show x + B t ω = x + B τ ω + (B (τ + (t - τ)) ω - B τ ω)
    rw [this]; ring
  let g : ℝ → ℝ≥0∞ := fun y => P.map Bm (Prod.mk y ⁻¹' S)
  have mg : Measurable g := measurable_measure_prodMk_left mS
  have hLHS : P {ω | (fun t => x + B t ω) ∈ A} = ∫⁻ y, g y ∂(gaussianReal 0 τ) := by
    rw [hL, ← Measure.map_apply (mZ.prodMk mWm) mS, hprod, Measure.prod_apply mS, hZlaw, hlaw]
  have hg : ∀ y, OMA.S_mo_97434.prob P B (x + y) (OMA.S_mo_97434.delayed τ A) = (g y).toReal := by
    intro y
    unfold OMA.S_mo_97434.prob
    congr 1
    show _ = P.map Bm (Prod.mk y ⁻¹' S)
    rw [Measure.map_apply mBm (measurable_prodMk_left mS)]
    rfl
  simp_rw [hg]
  show (P {ω | (fun t => x + B t ω) ∈ A}).toReal = _
  rw [hLHS, ← integral_toReal mg.aemeasurable (ae_of_all _ (fun y => measure_lt_top _ _)),
    integral_gaussianReal_eq_integral_smul (ne_of_gt hτ0)]
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero]
  ring

end W102

theorem OMA.solution : type_of% @OMA.S_mo_97434.main := by
  intro Ω _ P B hB ε τ hτ0 hτε A hA hdep x
  let B' : ℝ≥0 → Ω → ℝ := fun t => (hB.aemeasurable t).mk (B t)
  have hBB' : ∀ t, B t =ᵐ[P] B' t := fun t => (hB.aemeasurable t).ae_eq_mk
  have hB' : IsPreBrownianReal B' P := hB.toIsPreBrownianReal.congr hBB'
  have hm : ∀ t, Measurable (B' t) := fun t => (hB.aemeasurable t).measurable_mk
  have hprob : ∀ (z : ℝ) (C : Set (ℝ≥0 → ℝ)), MeasurableSet C →
      OMA.S_mo_97434.prob P B z C = OMA.S_mo_97434.prob P B' z C := by
    intro z C hC
    unfold OMA.S_mo_97434.prob
    congr 1
    apply measure_congr
    have mz : Measurable (fun (w : ℝ≥0 → ℝ) (t : ℝ≥0) => z + w t) :=
      measurable_pi_lambda _ (fun t => measurable_const.add (measurable_pi_apply t))
    exact W102.ae_eq_preimage_of_modif P B B' hBB' _ (mz hC)
  have hdel : MeasurableSet (OMA.S_mo_97434.delayed τ A) := by
    have md : Measurable (fun (w : ℝ≥0 → ℝ) (t : ℝ≥0) => w (t - τ)) :=
      measurable_pi_lambda _ (fun t => measurable_pi_apply (t - τ))
    exact md hA
  rw [hprob x A hA, W102.main_meas P B' hB' hm ε τ hτ0 hτε A hA hdep x]
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  simp only [hprob (x + y) _ hdel]
