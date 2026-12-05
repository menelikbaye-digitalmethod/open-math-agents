import OMAStatements.S_mo_90912
import Mathlib
open OMA.S_mo_90912

theorem OMA.solution : type_of% @OMA.S_mo_90912.main := by
  classical
  intro H C f d hf hd
  have hits (c : C) : ∃ h ∈ leastDegreeSet f d, f h = c := by
    have ex : ∃ n, ∃ h, f h = c ∧ d h = n := by
      obtain ⟨h, rfl⟩ := hf c
      exact ⟨d h, h, rfl, rfl⟩
    obtain ⟨h, hc, hn⟩ := Nat.find_spec ex
    refine ⟨h, ?_, hc⟩
    intro k hk
    rw [hn]
    exact Nat.find_min' ex ⟨k, hk.trans hc, rfl⟩
  refine ⟨hits, fun c => ?_⟩
  obtain ⟨h, hm, hc⟩ := hits c
  apply (hd (d h)).subset
  intro k hk
  obtain ⟨km, kc⟩ := hk
  exact le_antisymm (km h (hc.trans kc.symm)) (hm k (kc.trans hc.symm))
