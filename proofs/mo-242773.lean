import OMAStatements.S_mo_242773
import Mathlib.Combinatorics.Hall.Basic


open OMA.S_mo_242773

theorem OMA.solution : type_of% @OMA.S_mo_242773.main := by
  intro C D N P _
  let t (i : Fin N) := Finset.univ.filter fun a : Spare D P => a.1 ∉ P i
  have hcard (s : Finset (Fin N)) : (s.biUnion t).card = ∑ c ∈ eligible P s, (D - used P c) := by
    rw [show s.biUnion t = (eligible P s).sigma (fun _ => Finset.univ) by
      ext a
      simp [t, eligible]]
    simp
  simpa only [t, Finset.mem_filter, Finset.mem_univ, true_and, hcard] using
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).symm
