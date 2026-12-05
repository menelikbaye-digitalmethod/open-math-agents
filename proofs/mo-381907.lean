import OMAStatements.S_mo_381907
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  intro n hn ⟨c, hprop, heq⟩
  set i0 := c 0 with hi0
  have hcls : (Finset.univ.filter fun v => c v = i0) = {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hne
      have hadj : OMA.S_mo_381907.adj n 0 v := ⟨fun h => hne h.symm, Or.inl rfl⟩
      exact hprop 0 v hadj hv.symm
    · rintro rfl; rfl
  have h1 : (Finset.univ.filter fun v => c v = i0).card = 1 := by rw [hcls]; rfl
  have hle : ∀ i, (Finset.univ.filter fun v => c v = i).card ≤ 2 := by
    intro i; have := heq i i0; omega
  have htot : (Finset.univ : Finset (Fin (n + 1))).card =
      ∑ i : Fin 4, (Finset.univ.filter fun v => c v = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), h1] at htot
  have hrest : ∑ i ∈ Finset.univ.erase i0, (Finset.univ.filter fun v => c v = i).card ≤ 3 * 2 := by
    calc _ ≤ ∑ i ∈ Finset.univ.erase i0, 2 := Finset.sum_le_sum (fun i _ => hle i)
      _ = 3 * 2 := by simp [Finset.card_erase_of_mem]
  omega
