import OMAStatements.S_mo_177853
import Mathlib

open Set Metric NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_177853.main := by
  intro E _ _ _ hE C hdecr hclosed hconvex hR
  obtain ⟨R, hR⟩ := hR
  let D : ℕ → Set E := fun n => C n ∩ closedBall 0 R
  let toWeak := toWeakSpace ℝ E
  let W : ℕ → Set (WeakSpace ℝ E) := fun n => toWeak '' D n
  have hDc (n : ℕ) : IsClosed (D n) := (hclosed n).inter isClosed_closedBall
  have hDv (n : ℕ) : Convex ℝ (D n) := (hconvex n).inter (convex_closedBall 0 R)
  have hWc (n : ℕ) : IsClosed (W n) := by
    rw [← closure_eq_iff_isClosed, ← (hDv n).toWeakSpace_closure ℝ, (hDc n).closure_eq]
  have hW0 : IsCompact (W 0) := by
    rw [← (hWc 0).closure_eq]
    refine isCompact_closure_of_isBounded ℝ E (W 0) ?_ ?_
    · have hb : toWeak ⁻¹' W 0 = D 0 := toWeak.injective.preimage_image _
      rw [hb]
      exact Metric.isBounded_closedBall.subset inter_subset_right
    · intro x _
      obtain ⟨y, hy⟩ := hE (WeakDual.toStrongDual x)
      exact ⟨toWeak y, hy⟩
  have hWn (n : ℕ) : (W n).Nonempty := by
    obtain ⟨x, hx, hnorm⟩ := hR n
    exact ⟨toWeak x, x, ⟨hx, by simpa [mem_closedBall, dist_zero_right] using hnorm⟩, rfl⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    W (fun n => image_mono (inter_subset_inter_left _ (hdecr (Nat.le_succ n)))) hWn hW0 hWc
  refine ⟨toWeak.symm y, mem_iInter.mpr fun n => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_iInter.mp hy n
  simpa using hx.1
