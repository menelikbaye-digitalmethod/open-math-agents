import OMAStatements.S_mo_386588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386588.main := by
  have k1 : ∀ S ∈ ({1, 3, 4, 5, 9} : Finset ℕ).powerset, ∑ i ∈ S, i ≠ 11 := by decide +kernel
  have k2 : ∀ S ∈ ({2, 6, 7, 8, 10} : Finset ℕ).powerset, ∑ i ∈ S, i ≠ 11 := by decide +kernel
  refine ⟨by decide, by decide, ?_⟩
  rintro S (h | h)
  · exact k1 S (Finset.mem_powerset.2 h)
  · exact k2 S (Finset.mem_powerset.2 h)
