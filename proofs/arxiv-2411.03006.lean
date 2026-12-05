import OMAStatements.S_arxiv_2411_03006

open scoped Pointwise
open OMA.S_arxiv_2411_03006

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_03006.main := by
  intro d P Q R _ _ _ hsum c xR hxR hmax huniq
  rw [← hsum] at hxR
  rcases Set.mem_add.mp hxR with ⟨xP, hxP, xQ, hxQ, hadd⟩
  have hmaxP : IsMaxOn c P xP := by
    intro z hz
    have hzR : z + xQ ∈ R := hsum ▸ Set.add_mem_add hz hxQ
    have hle : c (z + xQ) ≤ c xR := hmax hzR
    rw [← hadd, map_add, map_add] at hle
    exact le_of_add_le_add_right hle
  have hmaxQ : IsMaxOn c Q xQ := by
    intro z hz
    have hzR : xP + z ∈ R := hsum ▸ Set.add_mem_add hxP hz
    have hle : c (xP + z) ≤ c xR := hmax hzR
    rw [← hadd, map_add, map_add] at hle
    exact le_of_add_le_add_left hle
  refine ⟨xP, hxP, xQ, hxQ, hmaxP, hmaxQ, ?_, ?_, ?_⟩
  · intro z hz hmz
    have hcz : c z = c xP := le_antisymm (hmaxP hz) (hmz hxP)
    have hzR : z + xQ ∈ R := hsum ▸ Set.add_mem_add hz hxQ
    have hmzR : IsMaxOn c R (z + xQ) := by
      intro w hw
      have hle : c w ≤ c xR := hmax hw
      rw [← hadd, map_add] at hle
      rw [map_add, hcz]
      exact hle
    have heq : z + xQ = xR := huniq (z + xQ) hzR hmzR
    rw [← hadd] at heq
    exact add_right_cancel heq
  · intro z hz hmz
    have hcz : c z = c xQ := le_antisymm (hmaxQ hz) (hmz hxQ)
    have hzR : xP + z ∈ R := hsum ▸ Set.add_mem_add hxP hz
    have hmzR : IsMaxOn c R (xP + z) := by
      intro w hw
      have hle : c w ≤ c xR := hmax hw
      rw [← hadd, map_add] at hle
      rw [map_add, hcz]
      exact hle
    have heq : xP + z = xR := huniq (xP + z) hzR hmzR
    rw [← hadd] at heq
    exact add_left_cancel heq
  · rw [← hadd]
    abel
