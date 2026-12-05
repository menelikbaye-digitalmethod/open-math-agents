import OMAStatements.S_mo_508014
import Mathlib

open Set Filter Topology OMA.S_mo_508014

theorem OMA.solution : type_of% @OMA.S_mo_508014.main := by
  intro G _ _ _ _ t horder hd
  have ht : t ≠ 1 := by simpa using horder 1 (by decide)
  obtain ⟨U, W, hU, hW, htU, h1W, hdj⟩ := t2_separation ht
  let f : G → G := fun x => x * t⁻¹
  have hf : Continuous f := continuous_id.mul continuous_const
  have hopen : IsOpen (U ∩ f ⁻¹' W) := hU.inter (hW.preimage hf)
  have hmem : t ∈ U ∩ f ⁻¹' W := ⟨htU, by simpa [f] using h1W⟩
  obtain ⟨F, hFn, hFc, hFs⟩ := exists_mem_nhds_isClosed_subset (hopen.mem_nhds hmem)
  have h1 : (1 : G) ∉ F := fun hx => Set.disjoint_left.mp hdj (hFs hx).1 h1W
  have heq : localClass t Fᶜ = localClass t univ := by
    apply Subset.antisymm (image_mono (subset_univ _))
    rintro _ ⟨x, -, rfl⟩
    by_cases hx : x ∈ F
    · refine ⟨x * t⁻¹, ?_, ?_⟩
      · intro hh
        exact Set.disjoint_left.mp hdj (hFs hh).1 (hFs hx).2
      · simp [mul_assoc]
    · exact ⟨x, hx, rfl⟩
  refine ⟨Fᶜ, hFc.isOpen_compl, h1, ?_, heq, heq ▸ hd.closure_eq⟩
  simpa using (mem_interior_iff_mem_nhds.mpr hFn)
