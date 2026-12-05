import OMAStatements.S_mo_224759
import Mathlib
open MeasureTheory OMA.S_mo_224759

theorem OMA.solution : type_of% @OMA.S_mo_224759.main := by
  intro d s hd hs c hc P inst hI j
  dsimp only
  have hm : Measurable (block (d := d) s c) := by
    apply measurable_pi_lambda
    intro i
    exact (Finset.univ.measurable_fun_sum (fun u _ => measurable_pi_apply (site s i u))).const_mul _
  have h := integral_map (μ := P) hm.aemeasurable (measurable_pi_apply j).aestronglyMeasurable
  have h1 : c * (∫ τ : Spins d, τ j ∂Measure.map (block s c) P) = ((s : ℝ)^d)⁻¹ * ∑ u : Fin d → Fin s, ∫ σ : Spins d, σ (site s j u) ∂P := by
    rw [h]
    unfold block
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun u _ => hI (site s j u))]
    field_simp
  refine ⟨h1, ?_⟩
  intro hP x
  have he (y : Site d) : (∫ σ : Spins d, σ y ∂P) = ∫ σ : Spins d, σ x ∂P := by
    let t := y - x
    have ht : Measurable (fun (σ : Spins d) (z : Site d) => σ (z + t)) := measurable_pi_lambda _ (fun z => measurable_pi_apply _)
    have hh := integral_map (μ := P) ht.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
    rw [hP t] at hh
    simpa [t] using hh.symm
  rw [h1]
  simp_rw [he (site s j _)]
  simp [Fintype.card_fun, nsmul_eq_mul, ne_of_gt hs]
