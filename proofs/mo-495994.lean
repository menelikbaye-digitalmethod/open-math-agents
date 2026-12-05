import OMAStatements.S_mo_495994
import Mathlib
open AlgebraicGeometry CategoryTheory Topology
 theorem OMA.solution : type_of% @OMA.S_mo_495994.main := by
  intro R _ X _ f _ _
  constructor
  · intro h z hz
    obtain ⟨y, hy, hf⟩ := h z
    have hm := specializes_iff_mem_closure.mp hy
    rw [hz.closure_eq] at hm
    have he : y = z := hm
    simpa [he] using hf
  · intro h x
    have hx : x ∈ closure ({x} : Set X) := subset_closure (Set.mem_singleton x)
    obtain ⟨z, hz, hc⟩ := isClosed_closure.exists_closed_singleton ⟨x, hx⟩
    exact ⟨z, specializes_iff_mem_closure.mpr hz, h z hc⟩
