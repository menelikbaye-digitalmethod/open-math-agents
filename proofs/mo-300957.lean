import OMAStatements.S_mo_300957
import Mathlib
open MeasureTheory Set OMA.S_mo_300957
open scoped NNReal
private noncomputable def D (a : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac a, inferInstance⟩
private theorem sat (a b : ℝ) (h : 1 ≤ dist a b) : rho (D a) (D b) = 1 := by
  unfold rho
  have h1 (μ ν : ProbabilityMeasure ℝ) (A B : Set ℝ) : (μ : Measure ℝ).real A ≤ (ν : Measure ℝ).real B + 1 := by linarith [measureReal_le_one (μ := (μ : Measure ℝ)) (s := A), measureReal_nonneg (μ := (ν : Measure ℝ)) (s := B)]
  have ok : 0 < (1:ℝ) ∧ ∀ A : Set ℝ, MeasurableSet A → ((D a : Measure ℝ).real A ≤ (D b : Measure ℝ).real {y | ∃ x ∈ A, dist x y < 1} + 1 ∧ (D b : Measure ℝ).real A ≤ (D a : Measure ℝ).real {y | ∃ x ∈ A, dist x y < 1} + 1) := ⟨zero_lt_one, fun _ _ => ⟨h1 _ _ _ _, h1 _ _ _ _⟩⟩
  apply le_antisymm
  · exact csInf_le ⟨0, fun e he => he.1.le⟩ ok
  · apply le_csInf ⟨1, ok⟩
    intro e he
    by_contra! hn
    have hh := (he.2 {a} (measurableSet_singleton a)).1
    have hn' : b ∉ {y | ∃ x ∈ ({a} : Set ℝ), dist x y < e} := by simpa using (not_lt_of_ge (hn.le.trans h))
    change ((Measure.dirac a) {a}).toReal ≤ ((Measure.dirac b) _).toReal + e at hh
    rw [Measure.dirac_apply_of_mem (mem_singleton a), Measure.dirac_apply, indicator_of_notMem hn'] at hh
    simp at hh
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300957.main) := by
  intro H
  let f : ℝ → ℝ := fun x => (1/2:ℝ)*x
  have hf : Measurable f := by dsimp [f]; fun_prop
  let Φ : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ := fun μ => μ.map hf.aemeasurable
  have hl : LipschitzWith (1/2 : ℝ≥0) f := by
    apply LipschitzWith.of_dist_le_mul; intro x y
    norm_num [f, Real.dist_eq, ← mul_sub, abs_mul]
  obtain ⟨c, hc, hc', hc''⟩ := H ℝ ℝ (D 0) (fun _ => f) (hf.comp measurable_snd) ⟨(1/2:ℝ≥0), by norm_num, fun _ => hl⟩ (fun x => integrable_const _) Φ (fun μ => by
    change Measure.map f (μ : Measure ℝ) = Measure.map (f ∘ Prod.snd) ((D 0 : Measure ℝ).prod (μ : Measure ℝ))
    rw [← Measure.map_map hf measurable_snd, Measure.map_snd_prod]; simp)
  have hd (a : ℝ) : Φ (D a) = D (f a) := by apply Subtype.ext; exact Measure.map_dirac a
  have hh := hc'' (D 0) (D 4)
  rw [hd, hd, sat _ _ (by norm_num [f, Real.dist_eq]), sat _ _ (by norm_num [Real.dist_eq]), mul_one] at hh
  linarith
