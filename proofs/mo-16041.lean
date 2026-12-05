import OMAStatements.S_mo_16041
import Mathlib

-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

theorem OMA.solution : type_of% @OMA.S_mo_16041.main := by
  intro n m hn hm A B hA hB ha hb
  wlog h : B.sum ≤ A.sum generalizing n m A B
  · obtain ⟨X, x, Y, y, p, q, r⟩ := this m n hm hn B A hB hA hb ha (by omega)
    exact ⟨Y, y, X, x, q, p, r.symm⟩
  rcases A with ⟨a⟩
  rcases B with ⟨b⟩
  simp at hA hB ha hb h
  have K (L : List ℕ) k k' (h : k ≤ k') : (L.take k').sum = (L.take k).sum + ((L.take k').drop k).sum := by
    rw [← List.sum_take_add_sum_drop (L.take k') k, List.take_take, min_eq_left h]
  have E l : ∃ k, (b.take l).sum ≤ (a.take k).sum := ⟨n, by grind [List.sum_take_add_sum_drop]⟩
  obtain ⟨i, hi, j, hj, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.range m)
    (s := Finset.range (m+1)) (f := fun l => (a.take (Nat.find (E l))).sum - (b.take l).sum) (by simp) fun l hl => by
      simp at hl ⊢
      rcases e : Nat.find (E l) with _ | k
      · simp [hm]
      · have := Nat.find_min (E l) (by omega : k < _)
        have : (a.take (k+1)).sum ≤ (a.take k).sum + m := by grind [List.take_add_one, List.getElem?_eq_some_iff, List.getElem_mem]
        omega
  wlog hij : i < j generalizing i j
  · exact this j hj i hi hne.symm e.symm (by omega)
  simp at hi hj e
  have := Nat.find_spec (E i)
  have := Nat.find_spec (E j)
  have := K b (i+1) j hij
  rw [List.sum_take_succ b i (by omega)] at this
  have := K b i j hij.le
  have := hb _ (List.getElem_mem (by omega : i < b.length))
  have := K a _ _ (Nat.find_mono (hp := E i) (hq := E j) fun _ _ => by omega)
  refine ⟨(a.take (Nat.find (E j))).drop (Nat.find (E i)), Multiset.coe_le.2 ((List.drop_sublist _ _).trans (List.take_sublist _ _)).subperm, (b.take j).drop i,
    Multiset.coe_le.2 ((List.drop_sublist i _).trans (List.take_sublist j _)).subperm,
    ne_of_apply_ne Multiset.sum ?_, ne_of_apply_ne Multiset.sum ?_, ?_⟩ <;> simp <;> omega
