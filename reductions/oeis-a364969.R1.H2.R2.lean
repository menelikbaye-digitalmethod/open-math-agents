import OMAReductions.R_oeis_a364969_R1

/-!
A364969 reaches every positive integer if 2 stays a most frequent value after
the twentieth term and never appears at an odd index after 31. The first
condition makes the count of 2 unbounded, since a uniform bound on all
counts would bound the entire range. After index 31 each increment of the
count of 2 occurs at an even index, and the following term writes that
count. All values up to the count at index 31 already occur by index 51.

The prefix lemmas follow the proof of the first hypothesis of the parent
reduction (proofs/oeis-a364969.R1.H1.lean).
-/

namespace OMA.R_oeis_a364969_R1_H2_R2
open OMA.S_oeis_a364969

private theorem prefix_step (m : ℕ) : ∃ x, pre (m + 1) = pre m ++ [x] := by
  refine ⟨if m = 0 then 1 else if (m + 1) % 2 = 0 then
    (pre m).getD ((pre m).getLastD 0 - 1) 0 else (pre m).count ((pre m).getLastD 0), ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · simp only [pre, if_neg hm.ne']
    split_ifs <;> rfl

theorem pre_length (m : ℕ) : (pre m).length = m := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    obtain ⟨x, hx⟩ := prefix_step m
    rw [hx]
    simp [ih]

theorem pre_succ (m : ℕ) : pre (m + 1) = pre m ++ [a (m + 1)] := by
  obtain ⟨x, hx⟩ := prefix_step m
  have ha : a (m + 1) = x := by
    unfold a
    rw [hx, List.getD_append_right _ _ _ _ (by rw [pre_length]; omega)]
    simp [pre_length]
  rw [ha, hx]

theorem pre_eq (m : ℕ) : pre m = (List.range m).map (fun i => a (i + 1)) := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [pre_succ, ih, List.range_succ, List.map_append]
    rfl

theorem getLast_pre {m : ℕ} (hm : 1 ≤ m) : (pre m).getLastD 0 = a m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pre_succ]
  simp

theorem getD_pre {m j : ℕ} (hj : j < m) : (pre m).getD j 0 = a (j + 1) := by
  rw [pre_eq]
  simp [List.getD_eq_getElem?_getD, hj]

theorem a_zero : a 0 = 0 := by
  simp [a, pre]

theorem a_one : a 1 = 1 := by
  rfl

theorem even_step {m : ℕ} (hm : 1 ≤ m) (he : (m + 1) % 2 = 0)
    (h1 : 1 ≤ a m) (h2 : a m ≤ m) : a (m + 1) = a (a m) := by
  have hs : pre (m + 1) = pre m ++ [(pre m).getD ((pre m).getLastD 0 - 1) 0] := by
    simp only [pre, if_neg (show m ≠ 0 by omega), if_pos he]
  calc
    a (m + 1) = (pre (m + 1)).getLastD 0 := (getLast_pre (by omega)).symm
    _ = (pre m).getD ((pre m).getLastD 0 - 1) 0 := by rw [hs]; simp
    _ = a (a m) := by
      rw [getLast_pre hm, getD_pre (by omega), show a m - 1 + 1 = a m by omega]

theorem odd_step {m : ℕ} (hm : 1 ≤ m) (ho : (m + 1) % 2 ≠ 0) :
    a (m + 1) = (pre m).count (a m) := by
  have hs : pre (m + 1) = pre m ++ [(pre m).count ((pre m).getLastD 0)] := by
    simp only [pre, if_neg (show m ≠ 0 by omega), if_neg ho]
  calc
    a (m + 1) = (pre (m + 1)).getLastD 0 := (getLast_pre (by omega)).symm
    _ = (pre m).count ((pre m).getLastD 0) := by rw [hs]; simp
    _ = (pre m).count (a m) := by rw [getLast_pre hm]

theorem cnt_succ (m x : ℕ) :
    (pre (m + 1)).count x = (pre m).count x + if a (m + 1) = x then 1 else 0 := by
  rw [pre_succ, List.count_append]
  by_cases h : a (m + 1) = x
  · simp [h]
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



/-- The first occurrence of a positive term is at an odd index. -/
theorem first_odd {j : ℕ} (h : ∃ n, 1 ≤ n ∧ a n = j) :
    ∃ n, 1 ≤ n ∧ j ≤ n ∧ n % 2 ≠ 0 ∧ a n = j := by
  classical
  let n := Nat.find h
  obtain ⟨hn, hj⟩ := Nat.find_spec h
  have hb := (bounds n hn).2
  refine ⟨n, hn, hj ▸ hb, ?_, hj⟩
  intro he
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hmpos, hmb⟩ := bounds m hm1
  have hstep := even_step hm1 (show (m + 1) % 2 = 0 by omega) hmpos hmb
  have hval : a (a m) = j := hstep.symm.trans (hm ▸ hj)
  have hmin : n ≤ a m := Nat.find_min' h ⟨hmpos, hval⟩
  omega

/-- When an index itself occurs as a value, the lookup repeats its term at a later index. -/
theorem later_lookup {j : ℕ} (h : ∃ n, 1 ≤ n ∧ a n = j) :
    ∃ n, j < n ∧ a n = a j := by
  obtain ⟨m, hm, hj, hodd, hval⟩ := first_odd h
  obtain ⟨hmpos, hmb⟩ := bounds m hm
  refine ⟨m + 1, by omega, ?_⟩
  rw [even_step hm (by omega) hmpos hmb, hval]

/-- Surjectivity implies that every positive value occurs infinitely often. -/
theorem infinite_of_surjective (h : ∀ j, 1 ≤ j → ∃ n, 1 ≤ n ∧ a n = j)
    {x : ℕ} (hx : 1 ≤ x) : Set.Infinite {n | a n = x} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  induction B with
  | zero =>
    obtain ⟨j, hj, hval⟩ := h x hx
    exact ⟨j, hval, by omega⟩
  | succ B ih =>
    obtain ⟨j, hval, hj⟩ := ih
    obtain ⟨n, hjn, hrepeat⟩ := later_lookup (h j (by omega))
    exact ⟨n, hrepeat.trans hval, by omega⟩

/-- Some prefix contains a value with arbitrarily large multiplicity. -/
private theorem some_count_ge (B : ℕ) : ∃ n x : ℕ, B ≤ (pre n).count x := by
  by_contra! hbound
  have ha : ∀ n : ℕ, a n ≤ max B 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simp [a_zero]
      by_cases hn : n = 0
      · subst n
        exact a_one.le.trans (le_max_right _ _)
      have hn1 : 1 ≤ n := by omega
      by_cases he : (n + 1) % 2 = 0
      · obtain ⟨hc, hd⟩ := bounds n hn1
        rw [even_step hn1 he hc hd]
        exact ih _ (Nat.lt_succ_of_le hd)
      · rw [odd_step hn1 he]
        exact (hbound n (a n)).le.trans (le_max_left _ _)
  let n := (max B 1 + 1) * B + 1
  have hcard : (pre n).toFinset.card ≤ max B 1 + 1 := by
    rw [← Finset.card_range (max B 1 + 1)]
    apply Finset.card_le_card
    intro x hx
    rw [List.mem_toFinset, pre_eq] at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (ha (i + 1)))
  have hs : (∑ x ∈ (pre n).toFinset, (pre n).count x) ≤ (pre n).toFinset.card * B := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (s := (pre n).toFinset) (f := (pre n).count)
        (n := B) fun x _ => (hbound n x).le)
  rw [List.sum_toFinset_count_eq_length, pre_length] at hs
  exact Nat.not_succ_le_self _ (hs.trans (Nat.mul_le_mul_right B hcard))

private theorem unbounded_twos
    (hmode : ∀ n : ℕ, 20 ≤ n → ∀ x : ℕ, (pre n).count x ≤ (pre n).count 2)
    (k : ℕ) : ∃ n, k ≤ (pre n).count 2 := by
  obtain ⟨n, x, hx⟩ := some_count_ge (max k 20)
  have hlen : (pre n).count x ≤ n := by
    simpa [pre_length] using (List.count_le_length (a := x) (l := pre n))
  have hn : 20 ≤ n := (le_max_right k 20).trans (hx.trans hlen)
  exact ⟨n, (le_max_left k 20).trans (hx.trans (hmode n hn x))⟩

set_option maxRecDepth 20000 in
private theorem small_terms (k : ℕ) (hk : 1 ≤ k) (h10 : k ≤ 10) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  interval_cases k
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨3, by decide, by decide +kernel⟩
  · exact ⟨5, by decide, by decide +kernel⟩
  · exact ⟨9, by decide, by decide +kernel⟩
  · exact ⟨11, by decide, by decide +kernel⟩
  · exact ⟨15, by decide, by decide +kernel⟩
  · exact ⟨23, by decide, by decide +kernel⟩
  · exact ⟨25, by decide, by decide +kernel⟩
  · exact ⟨29, by decide, by decide +kernel⟩
  · exact ⟨51, by decide, by decide +kernel⟩

set_option maxRecDepth 20000 in
private theorem count_at_31 : (pre 31).count 2 = 10 := by decide +kernel

/-- From the twentieth term onward, 2 is tied for or holds the greatest count. -/
def H1 : Prop := ∀ n : ℕ, 20 ≤ n → ∀ x : ℕ, (pre n).count x ≤ (pre n).count 2

/-- The last odd-indexed occurrence of 2 is at index 31. -/
def H2 : Prop := ∀ n : ℕ, 31 < n → n % 2 ≠ 0 → a n ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1.H2 := by
  intro hmode hodd
  apply infinite_of_surjective (x := 1) ?_ le_rfl
  intro k hk
  by_cases hsmall : k ≤ 10
  · exact small_terms k hk hsmall
  classical
  let hex := unbounded_twos hmode k
  let n := Nat.find hex
  have hreach : k ≤ (pre n).count 2 := Nat.find_spec hex
  have hmono : Monotone (fun n => (pre n).count 2) :=
    monotone_nat_of_le_succ fun i => by rw [cnt_succ]; omega
  have hn : 31 < n := by
    by_contra! hn
    exact hsmall (hreach.trans ((hmono hn).trans count_at_31.le))
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlt : (pre m).count 2 < k := Nat.lt_of_not_ge
    (Nat.find_min hex (show m < n by omega))
  rw [hm, cnt_succ] at hreach
  have h2 : a (m + 1) = 2 := by
    by_contra h
    simp [h] at hreach
    omega
  have he : (m + 1) % 2 = 0 := by
    by_contra h
    exact hodd _ (by omega) h h2
  have hkcount : (pre (m + 1)).count 2 = k := by
    rw [if_pos h2] at hreach
    rw [cnt_succ, if_pos h2]
    omega
  refine ⟨m + 2, by omega, ?_⟩
  rw [odd_step (m := m + 1) (by omega) (by omega), h2, hkcount]

end OMA.R_oeis_a364969_R1_H2_R2
