import OMAReductions.R_oeis_a364969_R1

namespace OMA.R_oeis_a364969_R1_H2_R1
open OMA.S_oeis_a364969

theorem appended (index : ℕ) : ∃ value, pre (index + 1) = pre index ++ [value] := by
  rcases Nat.eq_zero_or_pos index with rfl | positive
  · exact ⟨1, rfl⟩
  · simp only [pre, if_neg (Nat.ne_of_gt positive)]
    split <;> exact ⟨_, rfl⟩

theorem prefix_size (index : ℕ) : (pre index).length = index := by
  induction index with
  | zero => rfl
  | succ index ih =>
    obtain ⟨value, step⟩ := appended index
    simp [step, ih]

theorem appended_value {index value : ℕ} (step : pre (index + 1) = pre index ++ [value]) :
    a (index + 1) = value := by
  rw [a, step, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by simp [prefix_size])]
  simp [prefix_size]

theorem prefix_step (index : ℕ) : pre (index + 1) = pre index ++ [a (index + 1)] := by
  obtain ⟨value, step⟩ := appended index
  rwa [appended_value step]

theorem prefix_list (index : ℕ) : pre index = (List.range index).map (fun offset => a (offset + 1)) := by
  induction index with
  | zero => rfl
  | succ index ih => rw [prefix_step, ih, List.range_succ, List.map_append]; rfl

theorem prefix_member {position index : ℕ} (positive : 0 < position) (bounded : position ≤ index) :
    a position ∈ pre index := by
  rw [prefix_list]
  exact List.mem_map.mpr ⟨position - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem previous_value {index : ℕ} (positive : 0 < index) : (pre index).getLastD 0 = a index := by
  obtain ⟨before, rfl⟩ : ∃ before, index = before + 1 := ⟨index - 1, by omega⟩
  rw [prefix_step]; simp

theorem even_lookup {index : ℕ} (positive : 0 < index) (even : (index + 1) % 2 = 0)
    (lower : 0 < a index) (upper : a index ≤ index) : a (index + 1) = a (a index) := by
  have step : pre (index + 1) = pre index ++ [(pre index).getD ((pre index).getLastD 0 - 1) 0] := by
    simp only [pre, if_neg (Nat.ne_of_gt positive), if_pos even]
  rw [appended_value step, previous_value positive, prefix_list]
  have offset : a index - 1 < index := by omega
  simp [List.getD_eq_getElem?_getD, offset, Nat.sub_add_cancel (by omega : 1 ≤ a index)]

theorem odd_rank {index : ℕ} (positive : 0 < index) (odd : (index + 1) % 2 = 1) :
    a (index + 1) = (pre index).count (a index) := by
  have step : pre (index + 1) = pre index ++ [(pre index).count ((pre index).getLastD 0)] := by
    simp only [pre, if_neg (Nat.ne_of_gt positive), if_neg (by omega : (index + 1) % 2 ≠ 0)]
  rw [appended_value step, previous_value positive]

theorem bounds (index : ℕ) (positive : 0 < index) :
    0 < a index ∧ a index ≤ max 1 (index - 1) := by
  induction index using Nat.strong_induction_on with
  | _ index ih =>
    rcases (show index = 1 ∨ 2 ≤ index by omega) with rfl | larger
    · decide
    obtain ⟨before, rfl⟩ : ∃ before, index = before + 1 := ⟨index - 1, by omega⟩
    obtain ⟨lower, upper⟩ := ih before (by omega) (by omega)
    have upper' : a before ≤ before := by omega
    by_cases even : (before + 1) % 2 = 0
    · rw [even_lookup (by omega) even lower upper']
      obtain ⟨pl, pu⟩ := ih (a before) (by omega) lower
      exact ⟨pl, by omega⟩
    · rw [odd_rank (by omega) (by omega)]
      have upperCount := List.count_le_length (l := pre before) (a := a before)
      rw [prefix_size] at upperCount
      exact ⟨List.count_pos_iff.mpr (prefix_member (by omega) le_rfl), by omega⟩

theorem read_even {index : ℕ} (positive : 0 < index) (even : (index + 1) % 2 = 0) :
    a (index + 1) = a (a index) := by
  obtain ⟨lower, upper⟩ := bounds index positive
  exact even_lookup positive even lower (by omega)

theorem rank_step (index label : ℕ) : (pre (index + 1)).count label =
    (pre index).count label + if a (index + 1) = label then 1 else 0 := by
  rw [prefix_step, List.count_append]
  by_cases equal : a (index + 1) = label <;> simp [equal]

theorem rank_monotone (label : ℕ) : Monotone (fun index => (pre index).count label) := by
  apply monotone_nat_of_le_succ
  intro index
  rw [rank_step]; omega

theorem ranks_unbounded {label : ℕ} (recurs : Set.Infinite {index : ℕ | a index = label})
    (target : ℕ) : ∃ index, target ≤ (pre index).count label := by
  induction target with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ target ih =>
    obtain ⟨index, count⟩ := ih
    obtain ⟨later, equal, grows⟩ := recurs.exists_gt index
    change a later = label at equal
    obtain ⟨before, rfl⟩ : ∃ before, later = before + 1 := ⟨later - 1, by omega⟩
    have comparison := rank_monotone label (show index ≤ before by omega)
    dsimp only at comparison
    exact ⟨before + 1, by rw [rank_step, if_pos equal]; omega⟩

theorem rank_hit {label : ℕ} (recurs : Set.Infinite {index : ℕ | a index = label})
    {target : ℕ} (positive : 0 < target) : ∃ index, a index = label ∧ (pre index).count label = target := by
  classical
  have possible := ranks_unbounded recurs target
  have first := Nat.find_spec possible
  have nonzero : Nat.find possible ≠ 0 := by
    intro eqzero
    rw [eqzero] at first; simp [pre] at first; omega
  obtain ⟨before, equation⟩ : ∃ before, Nat.find possible = before + 1 := ⟨Nat.find possible - 1, by omega⟩
  have small := Nat.find_min possible (show before < Nat.find possible by omega)
  rw [equation, rank_step] at first
  by_cases equal : a (before + 1) = label
  · rw [if_pos equal] at first
    exact ⟨before + 1, equal, by rw [rank_step, if_pos equal]; omega⟩
  · rw [if_neg equal] at first; omega

theorem recurrence_descends {label : ℕ} (large : 2 ≤ label)
    (recurs : Set.Infinite {index : ℕ | a index = label}) :
    Set.Infinite {index : ℕ | a index = a label} := by
  classical
  by_contra notRecurring
  have finite : Set.Finite {index : ℕ | a index = a label} := not_not.mp notRecurring
  obtain ⟨last, atLast, maximal⟩ := Set.exists_max_image _ id finite ⟨label, rfl⟩
  change a last = a label at atLast
  change ∀ position, a position = a label → position ≤ last at maximal
  have below := maximal label rfl
  have notFull : (pre last).count label < last := by
    apply (show (pre last).count label < (pre last).length → (pre last).count label < last by simp [prefix_size])
    apply List.count_lt_length_iff.mpr
    have one : a 1 = 1 := by decide
    exact ⟨a 1, prefix_member (by omega) (by omega), by omega⟩
  obtain ⟨position, atPosition, rank⟩ := rank_hit recurs (show 0 < last by omega)
  have past : last < position := by
    by_contra! earlier
    have h := rank_monotone label earlier
    dsimp only at h; omega
  have even : position % 2 = 0 := by
    by_contra odd
    have next := read_even (index := position) (by omega) (by omega)
    rw [atPosition] at next
    have tooLate := maximal (position + 1) next
    omega
  have next := odd_rank (index := position) (by omega) (by omega)
  rw [atPosition, rank] at next
  have again := read_even (index := position + 1) (by omega) (by omega)
  rw [next, atLast] at again
  have tooLate := maximal (position + 1 + 1) again
  omega

def H1 : Prop := ∃ label : ℕ, 0 < label ∧ Set.Infinite {index : ℕ | a index = label}

def H2 : Prop := ∀ label : ℕ, 2 ≤ label → Set.Infinite {index : ℕ | a index = label} →
    Set.Infinite {index : ℕ | a index = a label}

theorem descent_step : H2 := fun _ large recurs => recurrence_descends large recurs

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1.H2 := by
  intro seed descends
  obtain ⟨label, positive, recurs⟩ := seed
  induction label using Nat.strong_induction_on with
  | _ label ih =>
    rcases (show label = 1 ∨ 2 ≤ label by omega) with rfl | large
    · exact recurs
    obtain ⟨lower, upper⟩ := bounds label positive
    exact ih (a label) (by omega) lower (descends label large recurs)

end OMA.R_oeis_a364969_R1_H2_R1
