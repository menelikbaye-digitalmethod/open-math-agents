import OMAStatements.S_mo_463503
import Mathlib
open MeasureTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_463503.main := by
  intro H _ _ _ _ _ _ _ _ ⟨x,y,hxy⟩ A _ _ μ _ ν ⟨u,hu⟩
  have hex : ∃ z : H, z ∉ A := by
    by_contra! he
    exact hxy (congrArg Subtype.val (mul_comm' (⟨x,he x⟩ : A) ⟨y,he y⟩))
  obtain ⟨z,hz⟩ := hex
  have hc : IsClosed (A : Set H) := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  obtain ⟨f,hf,hz',hr⟩ := exists_continuous_zero_one_of_isClosed hc (isClosed_singleton (x := z)) (by simpa using hz)
  have hn : 0 ≤ (f : H → ℝ) := fun a => (hr a).1
  have hp : 0 < ∫ x, f x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hn (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2
    apply IsOpen.measure_pos μ (isOpen_ne_fun f.continuous continuous_const)
    exact ⟨z, by change f z ≠ 0; rw [hz' (Set.mem_singleton z)]; norm_num⟩
  have h := hu f f.continuous
  have hz0 : ∀ t : A, f t = 0 := fun t => hf t.property
  simp [hz0] at h
  linarith
