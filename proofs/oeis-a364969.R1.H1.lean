import OMAReductions.R_oeis_a364969_R1

/-!
# A364969, step H1 of R1

`pre m = [a(1), …, a(m)]`. An even-indexed term `a(m+1) = a(a(m))` repeats the earlier term at
index `a(m) ≤ m`, so an odd-indexed term `a(m+1)` (`m ≥ 2`), the count of `a(m)` in `pre m`, is at
least `2`. Let `C t` be the number of `1`s in `pre t`; it grows by at most one per step. Given
`k ≥ 2` and infinitely many `1`s, take the least `t` with `k ≤ C t`: then `a(t) = 1`, `C t = k`,
`t ≥ 2` is even, and `a(t+1) = C t = k`.
-/
namespace OMA.P_oeis_a364969_R1_H1
open OMA.S_oeis_a364969

/-- The term appended at step `m`. -/
def nx (m : ℕ) : ℕ :=
  if m = 0 then 1
  else if (m + 1) % 2 = 0 then (pre m).getD ((pre m).getLastD 0 - 1) 0
  else (pre m).count ((pre m).getLastD 0)

theorem pre_succ (m : ℕ) : pre (m + 1) = pre m ++ [nx m] := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pre, nx]
  · have hm0 : m ≠ 0 := by omega
    simp only [pre, nx, if_neg hm0]
    split_ifs <;> rfl

theorem pre_length (m : ℕ) : (pre m).length = m := by
  induction m with
  | zero => simp [pre]
  | succ m ih => rw [pre_succ]; simp [ih]

theorem a_succ (m : ℕ) : a (m + 1) = nx m := by
  unfold a
  rw [pre_succ]
  rw [List.getD_append_right _ _ _ _ (by rw [pre_length]; omega)]
  simp [pre_length]

theorem pre_eq (m : ℕ) : pre m = (List.range m).map (fun i => a (i + 1)) := by
  induction m with
  | zero => simp [pre]
  | succ m ih => rw [pre_succ, ih, List.range_succ, List.map_append]; simp [a_succ]

theorem getLast_pre {m : ℕ} (hm : 1 ≤ m) : (pre m).getLastD 0 = a m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pre_succ, a_succ]
  simp

theorem getD_pre {m j : ℕ} (hj : j < m) : (pre m).getD j 0 = a (j + 1) := by
  rw [pre_eq]
  simp [List.getD_eq_getElem?_getD, hj]

theorem a_zero : a 0 = 0 := by
  simp [a, pre]

theorem a_one : a 1 = 1 := by
  rw [a_succ]; simp [nx]

theorem even_step {m : ℕ} (hm : 1 ≤ m) (he : (m + 1) % 2 = 0) (h1 : 1 ≤ a m) (h2 : a m ≤ m) :
    a (m + 1) = a (a m) := by
  rw [a_succ]
  unfold nx
  rw [if_neg (by omega), if_pos he, getLast_pre hm, getD_pre (by omega)]
  congr 1
  omega

theorem odd_step {m : ℕ} (hm : 1 ≤ m) (ho : (m + 1) % 2 ≠ 0) :
    a (m + 1) = (pre m).count (a m) := by
  rw [a_succ]
  unfold nx
  rw [if_neg (by omega), if_neg ho, getLast_pre hm]

theorem cnt_succ (m x : ℕ) :
    (pre (m + 1)).count x = (pre m).count x + if a (m + 1) = x then 1 else 0 := by
  rw [pre_succ, List.count_append, a_succ]
  by_cases h : nx m = x
  · subst h; simp
  · simp [h]

theorem mem_pre {m j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) : a j ∈ pre m := by
  rw [pre_eq]
  exact List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem bounds : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n ∧ a n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · rw [a_one]; omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b1, b2⟩ := ih m (by omega) (by omega)
    by_cases he : (m + 1) % 2 = 0
    · rw [even_step (by omega) he b1 b2]
      obtain ⟨c1, c2⟩ := ih (a m) (by omega) b1
      omega
    · rw [odd_step (by omega) he]
      constructor
      · exact List.count_pos_iff.mpr (mem_pre (by omega) le_rfl)
      · have := List.count_le_length (a := a m) (l := pre m)
        rw [pre_length] at this
        omega

theorem odd_ge_two {n : ℕ} (h3 : 3 ≤ n) (ho : n % 2 = 1) : 2 ≤ a n := by
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 2 := ⟨n - 2, by omega⟩
  have hm1 : 1 ≤ m' := by omega
  obtain ⟨b1, b2⟩ := bounds m' hm1
  have hx : a (m' + 1) = a (a m') := even_step hm1 (by omega) b1 b2
  rw [odd_step (m := m' + 1) (by omega) (by omega), cnt_succ, if_pos rfl]
  have : 1 ≤ (pre m').count (a (m' + 1)) := by
    rw [hx]
    exact List.count_pos_iff.mpr (mem_pre b1 b2)
  omega

theorem count_eq_card (t : ℕ) :
    (pre t).count 1 = ((Finset.range t).filter (fun i => a (i + 1) = 1)).card := by
  induction t with
  | zero => simp [pre]
  | succ t ih =>
    rw [cnt_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : a (t + 1) = 1
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]

end OMA.P_oeis_a364969_R1_H1

open OMA.S_oeis_a364969 OMA.P_oeis_a364969_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a364969_R1.H1 := by
  intro hinf k hk
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · exact ⟨1, le_rfl, a_one⟩
  have hex : ∃ t, k ≤ (pre t).count 1 := by
    obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq k
    refine ⟨s.sup id, ?_⟩
    rw [count_eq_card, ← hcard]
    refine Finset.card_le_card_of_injOn (fun n => n - 1) ?_ ?_
    · intro n hn
      have h1 : a n = 1 := hs hn
      have hpos : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · rw [a_zero] at h1; omega
        · exact h
      have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, ?_⟩
      have : n - 1 + 1 = n := by omega
      rw [this]; exact h1
    · intro x hx y hy hxy
      have h1 : a x = 1 := hs hx
      have h2 : a y = 1 := hs hy
      have px : 1 ≤ x := by
        rcases Nat.eq_zero_or_pos x with rfl | h
        · rw [a_zero] at h1; omega
        · exact h
      have py : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with rfl | h
        · rw [a_zero] at h2; omega
        · exact h
      simp only at hxy
      omega
  classical
  let t0 := Nat.find hex
  have ht0 : k ≤ (pre t0).count 1 := Nat.find_spec hex
  have hpos : t0 ≠ 0 := by
    intro h
    rw [h] at ht0
    simp [pre] at ht0
    omega
  obtain ⟨t, ht⟩ : ∃ t, t0 = t + 1 := ⟨t0 - 1, by omega⟩
  have hlt : (pre t).count 1 < k := by
    have := Nat.find_min hex (show t < t0 by omega)
    omega
  rw [ht, cnt_succ] at ht0
  have hat : a (t + 1) = 1 := by
    by_contra h
    rw [if_neg h] at ht0
    omega
  rw [if_pos hat] at ht0
  have hC : (pre (t + 1)).count 1 = k := by
    rw [cnt_succ, if_pos hat]; omega
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      simp [pre] at hC
      omega
    · exact h
  have hev : (t + 1) % 2 = 0 := by
    by_contra h
    have := odd_ge_two (n := t + 1) (by omega) (by omega)
    omega
  refine ⟨t + 2, by omega, ?_⟩
  rw [odd_step (m := t + 1) (by omega) (by omega), hat, hC]

