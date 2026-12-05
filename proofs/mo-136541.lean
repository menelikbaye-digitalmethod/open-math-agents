import OMAStatements.S_mo_136541
import Mathlib

open OMA.S_mo_136541 MeasureTheory Set
open scoped ENNReal NNReal

private lemma prop_meas {T : Type} [MeasurableSpace T] (μ ν : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : T → ℝ, Integrable f ν → (∫ x, f x ∂ν) = 0 → (∫ x, f x ∂μ) = 0) :
    ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν := by
  by_cases hz : ν univ = 0
  · have hμ := h (fun _ => 1) (integrable_const _) (by simp [Measure.real, hz])
    have hm : μ univ = 0 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (by simp)).mp
      (by simpa [Measure.real] using hμ)
    exact ⟨0, by simp [Measure.measure_univ_eq_zero.mp hm]⟩
  · have hν : (ν univ).toReal ≠ 0 := (ENNReal.toReal_pos hz (measure_ne_top ν _)).ne'
    refine ⟨⟨(μ univ).toReal / (ν univ).toReal,
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩, ?_⟩
    ext A hA
    rw [Measure.smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν _))).mp
    rw [ENNReal.toReal_mul]
    let d := (ν A).toReal / (ν univ).toReal
    let g (x : T) : ℝ := A.indicator (fun _ => 1) x - d
    have hf (ρ : Measure T) [IsFiniteMeasure ρ] :
        Integrable g ρ ∧ (∫ x, g x ∂ρ) = (ρ A).toReal - (ρ univ).toReal * d := by
      have hi : Integrable (A.indicator fun _ => (1 : ℝ)) ρ := (integrable_const _).indicator hA
      have hd : Integrable (fun _ : T => d) ρ := integrable_const _
      exact ⟨hi.sub hd, by
        simp [g, integral_sub hi hd, integral_indicator_const (1 : ℝ) hA, Measure.real, smul_eq_mul]⟩
    have hμ := h g (hf ν).1 (by rw [(hf ν).2]; dsimp [d]; field_simp; ring)
    rw [(hf μ).2] at hμ
    change (μ A).toReal = (μ univ).toReal / (ν univ).toReal * (ν A).toReal
    rw [sub_eq_zero.mp hμ]; dsimp [d]; ring

private lemma cent {T : Type} (p : PMF T) (t : T) (f : T → ℝ) :
    let _ : MeasurableSpace T := ⊤
    locallyHarmonic p t f ↔
      IntegrableOn (fun x => f x - f t) ({t}ᶜ : Set T) p.toMeasure ∧
      (∫ x in ({t}ᶜ : Set T), (f x - f t) ∂p.toMeasure) = 0 := by
  let _ : MeasurableSpace T := ⊤
  let U : Set T := {t}ᶜ
  have hU : MeasurableSet U := trivial
  let g (x : T) := f x - f t
  have he : U.indicator g = g := funext fun x => by by_cases hx : x = t <;> simp [U, g, hx]
  have hc : Integrable (fun _ : T => f t) p.toMeasure := integrable_const _
  change (Integrable f p.toMeasure ∧ (∫ x, f x ∂p.toMeasure) = f t) ↔
    IntegrableOn g U p.toMeasure ∧ (∫ x in U, g x ∂p.toMeasure) = 0
  rw [← integrable_indicator_iff hU, ← integral_indicator hU, he]
  refine ⟨fun ⟨hi, hv⟩ => ⟨hi.sub hc, by simp [g, integral_sub hi hc, hv]⟩, fun ⟨hi, hv⟩ => ?_⟩
  have hf : Integrable f p.toMeasure := (hi.add hc).congr (.of_forall fun x => sub_add_cancel _ _)
  rw [show (∫ x, g x ∂p.toMeasure) = (∫ x, f x ∂p.toMeasure) - f t by simp [g, integral_sub hf hc]] at hv
  exact ⟨hf, sub_eq_zero.mp hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_136541.main := by
  intro S T P Q φ
  have hpush (p : PMF S) (s : S) (f : T → ℝ) :
      locallyHarmonic (p.map φ) (φ s) f ↔ locallyHarmonic p s (f ∘ φ) := by
    let _ : MeasurableSpace S := ⊤; let _ : MeasurableSpace T := ⊤
    have hφ : Measurable φ := fun _ _ => trivial
    have hf : Measurable f := fun _ _ => trivial
    change (Integrable f (p.map φ).toMeasure ∧ (∫ x, f x ∂(p.map φ).toMeasure) = f (φ s)) ↔
      Integrable (f ∘ φ) p.toMeasure ∧ (∫ x, f (φ x) ∂p.toMeasure) = f (φ s)
    rw [← PMF.toMeasure_map φ p hφ, integrable_map_measure
      hf.stronglyMeasurable.aestronglyMeasurable hφ.aemeasurable,
      integral_map hφ.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
  have hsingle (p q : PMF T) (t : T) :
      (∀ f, locallyHarmonic q t f → locallyHarmonic p t f) ↔ proportionalAway p q t := by
    let _ : MeasurableSpace T := ⊤
    let U : Set T := {t}ᶜ
    have hU : MeasurableSet U := trivial
    let μ := p.toMeasure.restrict U; let ν := q.toMeasure.restrict U
    refine ⟨fun h => prop_meas μ ν fun g hg hn => ?_, fun ⟨c, hc⟩ f hf => ?_⟩
    · let f := U.indicator g
      have hft : f t = 0 := by simp [f, U]
      have hν : f =ᵐ[ν] g := indicator_ae_eq_restrict hU
      have hμ : f =ᵐ[μ] g := indicator_ae_eq_restrict hU
      have hq : locallyHarmonic q t f := (cent q t f).mpr <| by
        change Integrable (fun x => f x - f t) ν ∧ _ = 0
        simp only [hft, sub_zero]
        exact ⟨hg.congr hν.symm, (integral_congr_ae hν).trans hn⟩
      have hp := ((cent p t f).mp (h f hq)).2
      change (∫ x, (f x - f t) ∂μ) = 0 at hp
      simpa only [hft, sub_zero, integral_congr_ae hμ] using hp
    · obtain ⟨hi, hv⟩ := (cent q t f).mp hf
      refine (cent p t f).mpr ?_
      change Integrable (fun x => f x - f t) μ ∧ (∫ x, (f x - f t) ∂μ) = 0
      change Integrable (fun x => f x - f t) ν at hi
      change (∫ x, (f x - f t) ∂ν) = 0 at hv
      dsimp only [μ, ν, U] at hi hv ⊢
      rw [hc]; exact ⟨hi.smul_measure ENNReal.coe_ne_top, by rw [integral_smul_measure, hv, smul_zero]⟩
  exact ⟨fun h s => (hsingle _ _ _).mp fun f hf => (hpush _ _ _).mpr (h s f hf),
    fun h s f hf => (hpush _ _ _).mp ((hsingle _ _ _).mpr (h s) f hf)⟩
