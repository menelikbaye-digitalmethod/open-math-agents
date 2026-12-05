import OMAStatements.S_mo_177620
import Mathlib
open OMA.S_mo_177620 Filter Topology
private theorem hz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) : (0 : Ops H) ∈ rankAtMost n := by simp [rankAtMost]

theorem OMA.solution : type_of% @OMA.S_mo_177620.main := by
  intro H _ _ _ _ p hp S hS
  have hp' : 0 < p := by linarith
  let F : Set (Ops H) := ⋃ n, rankAtMost n
  have hFS : F ⊆ S := by
    intro A h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    apply (hS A).2
    apply summable_of_ne_finset_zero (s := Finset.range k)
    intro n hn
    have hkn : k ≤ n := by simpa using hn
    have ha : A ∈ rankAtMost n := by
      change Module.rank ℂ _ ≤ (n : Cardinal)
      exact le_trans (show Module.rank ℂ _ ≤ (k : Cardinal) from hk) (by exact_mod_cast hkn)
    simp [Metric.infDist_zero_of_mem ha, Real.zero_rpow hp'.ne']
  have hSF : (S : Set (Ops H)) ⊆ closure F := by
    intro A h
    have ht := ((hS A).1 h).tendsto_atTop_zero
    have hf : F.Nonempty := ⟨0, Set.mem_iUnion.mpr ⟨0,hz 0⟩⟩
    apply (Metric.mem_closure_iff_infDist_zero hf).2
    by_contra hn
    have hpos : 0 < Metric.infDist A F := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hn)
    have hh := ht.eventually_lt_const (Real.rpow_pos_of_pos hpos p)
    obtain ⟨n, hlt⟩ := hh.exists
    exact (not_lt_of_ge (Real.rpow_le_rpow Metric.infDist_nonneg (Metric.infDist_le_infDist_of_subset (Set.subset_iUnion rankAtMost n) ⟨0,hz n⟩) hp'.le)) hlt
  refine ⟨inferInstance, fun A => ?_⟩
  change ‖(QuotientAddGroup.mk A : _ ⧸ S.toAddSubgroup)‖ = _
  rw [QuotientAddGroup.norm_mk]
  change Metric.infDist A (S : Set _) = Metric.infDist A F
  apply le_antisymm
  · exact Metric.infDist_le_infDist_of_subset hFS ⟨0,Set.mem_iUnion.mpr ⟨0,hz 0⟩⟩
  · rw [← Metric.infDist_closure]
    exact Metric.infDist_le_infDist_of_subset hSF ⟨0,S.zero_mem⟩
