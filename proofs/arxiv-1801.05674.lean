import OMAStatements.S_arxiv_1801_05674
import Mathlib

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_05674.main) := by
  intro h
  have h1 := h ℚ ℚ ⟨inferInstance, inferInstance⟩
  have hz : Limits.IsZero (ModuleCat.of ℚ ↥(Ring.jacobson ℚ)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    refine ⟨fun a b => Subtype.ext ?_⟩
    have hj : ∀ x : ℚ, x ∈ Ring.jacobson ℚ → x = 0 := fun x hx =>
      (Submodule.mem_bot ℚ).1 (IsSemisimpleRing.jacobson_eq_bot ℚ ▸ hx)
    exact (hj _ a.2).trans (hj _ b.2).symm
  rw [(injectiveDimension_eq_bot_iff _).2 hz] at h1
  have h2 : projectiveDimension (ModuleCat.of ℚ ℚ) ≤ OMA.S_arxiv_1801_05674.leftGlobalDimension ℚ :=
    le_iSup (fun M : ModuleCat.{0} ℚ => projectiveDimension M) _
  rw [← h1, le_bot_iff, projectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton] at h2
  exact not_subsingleton ℚ h2
