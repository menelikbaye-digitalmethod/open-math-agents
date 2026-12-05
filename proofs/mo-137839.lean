import OMAStatements.S_mo_137839
import Mathlib

open OMA.S_mo_137839

theorem OMA.solution : type_of% @OMA.S_mo_137839.main := by
  have ht : ∀ x ∈ Set.Ioi (0 : ℝ), tangentConeAt ℝ (Set.Ioi (0 : ℝ)) x = Set.univ := by
    intro x hx
    exact tangentConeAt_of_mem_nhds (isOpen_Ioi.mem_nhds hx)
  have hz : tangent ({0} : Set ℝ) 0 = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.2
    intro v hv
    obtain ⟨c, d, hd, hmem, hlim⟩ := mem_tangentConeAt_iff_exists_seq.1 hv
    have heq : (fun n => c n • d n) =ᶠ[Filter.atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmem] with n hn
      have hn' : d n = 0 := by simpa using hn
      simp [hn']
    have hv0 : v = 0 := tendsto_nhds_unique hlim (Filter.Tendsto.congr' heq.symm tendsto_const_nhds)
    simpa using hv0
  refine ⟨Set.Ici 0, Set.Ioi 0, rfl, rfl, Set.Ioi_union_left.symm, ?_, ?_, isOpen_Ioi,
    closure_Ioi 0, isCompact_univ, ?_, ht, hz, ?_, ?_⟩
  · exact Set.disjoint_left.2 (by intro x hx h; simp only [Set.mem_singleton_iff] at h; subst x; exact (lt_irrefl (0 : ℝ) hx))
  · exact ⟨1, by norm_num⟩
  · intro g
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x) ∧ _
    refine ⟨contDiff_id, ?_, ?_⟩
    · intro x
      change 0 < deriv (fun y : ℝ => y) x
      simp
    · intro x
      exact ⟨Iff.rfl, Iff.rfl⟩
  · intro x hx
    change (0 : ℝ) < x at hx
    apply Submodule.eq_top_iff'.2
    intro y
    apply Submodule.mem_span_singleton.2
    refine ⟨y / x, ?_⟩
    simp [smul_eq_mul, ne_of_gt hx]
  · intro x hx
    rw [hz]
    unfold tangent
    rw [ht x hx, Submodule.span_univ]
    simp
