import OMAStatements.S_mo_121964
import Mathlib
open MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121964.main) := by
  intro h
  let G := gaussianReal 0 1
  let f : ℝ → ℝ × ℝ := fun x => (x, x)
  let g : ℝ → ℝ × ℝ := fun x => (x, -x)
  let k : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have hf : Measurable f := measurable_id.prodMk measurable_id
  have hg : Measurable g := measurable_id.prodMk measurable_id.neg
  have hk : Measurable k := measurable_fst.add measurable_snd
  have hneg : G.map (fun x => -x) = G := by
    simpa [G] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have pf : (G.map f).map Prod.fst = G := by
    rw [Measure.map_map measurable_fst hf]
    simpa [f, Function.comp_def] using (Measure.map_id G)
  have ps : (G.map f).map Prod.snd = G := by
    rw [Measure.map_map measurable_snd hf]
    simpa [f, Function.comp_def] using (Measure.map_id G)
  have qf : (G.map g).map Prod.fst = G := by
    rw [Measure.map_map measurable_fst hg]
    simpa [g, Function.comp_def] using (Measure.map_id G)
  have qs : (G.map g).map Prod.snd = G := by
    rw [Measure.map_map measurable_snd hg]
    simpa [g, Function.comp_def] using hneg
  have he := h (G.map f) (G.map g) (Measure.isProbabilityMeasure_map hf.aemeasurable)
    (Measure.isProbabilityMeasure_map hg.aemeasurable) pf ps qf qs
  rw [Measure.map_map hk hf, Measure.map_map hk hg] at he
  have hleft : (G.map (k ∘ f)) {0} = 0 := by
    have hkf : Measurable (k ∘ f) := hk.comp hf
    rw [Measure.map_apply hkf (measurableSet_singleton 0)]
    have hp : (k ∘ f) ⁻¹' ({0} : Set ℝ) = {0} := by
      ext x
      simp only [Set.mem_preimage, Function.comp_apply, f, k, Set.mem_singleton_iff]
      constructor <;> intro hx <;> linarith
    rw [hp]
    change (gaussianReal 0 1) {0} = 0
    rw [gaussianReal_apply 0 (v := (1 : NNReal)) (by norm_num) {0}]
    simp
  have hright : (G.map (k ∘ g)) {0} = 1 := by
    simp [Function.comp_def, g, k, Measure.map_const, G]
  have hz := congrArg (fun M : Measure ℝ => M {0}) he
  rw [hleft, hright] at hz
  exact zero_ne_one hz
