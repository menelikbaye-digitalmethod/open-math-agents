import OMAStatements.S_mo_298920

open MeasureTheory ProbabilityTheory OMA.S_mo_298920
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298920.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 1
  let P : Measure ℝ := gaussianReal 0 1
  have hlaw_id : HasLaw (id : ℝ → ℝ) P P :=
    ⟨aemeasurable_id, by simp⟩
  have hlaw_neg : HasLaw (fun x : ℝ => -x) P P := by
    refine ⟨measurable_neg.aemeasurable, ?_⟩
    simpa [P] using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 := hF ℝ P (fun _ => 0) (fun _ => 1) ![id, id]
    (fun i => by fin_cases i <;> exact hlaw_id)
  have h2 := hF ℝ P (fun _ => 0) (fun _ => 1) ![id, fun x => -x]
    (fun i => by fin_cases i; exact hlaw_id; exact hlaw_neg)
  have heq : (∫ ω, max ω ω ∂P) = ∫ ω, max ω (-ω) ∂P := by
    have := congrArg Prod.fst (h1.symm.trans h2)
    simpa [sampleMax] using this
  have hzero : ∫ ω, |ω| ∂P = 0 := by
    have hmax : (fun ω : ℝ => max ω (-ω)) = fun ω => |ω| := funext fun ω => rfl
    rw [← hmax, ← heq]
    simp [P, max_self, integral_id_gaussianReal]
  have hae : (fun ω : ℝ => |ω|) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg ω)
      ((IsGaussian.integrable_id (μ := P)).norm)).mp hzero
  have hae0 : (id : ℝ → ℝ) =ᵐ[P] fun _ => (0 : ℝ) :=
    hae.mono fun ω hω => abs_eq_zero.mp hω
  have hv0 : variance (id : ℝ → ℝ) P = 0 := by
    rw [variance_congr hae0]; exact variance_zero P
  have hv1 : variance (id : ℝ → ℝ) P = 1 := by
    simp [P, variance_id_gaussianReal]
  linarith
