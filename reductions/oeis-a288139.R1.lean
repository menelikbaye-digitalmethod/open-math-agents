import OMAStatements.S_oeis_a288139

-- Reduction oeis-a288139.R1 of A288139: Lexicographically earliest sequence of distinct positive terms such that the sum of two consecutive terms has Hamming weight <= 4.
-- Credit: @zangetsu787
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a288139_R1

open OMA.S_oeis_a288139

/-- The binary weight of a power of two is at most four. -/
lemma wt_two_pow_le (M : ℕ) : wt (2^M) ≤ 4 := by
  induction M with
  | zero => norm_num [wt]
  | succ M ih =>
      simp [wt, pow_succ] at ih ⊢
      omega

/-- The admissible set defining `next` is nonempty, so `next l` is positive. -/
lemma next_pos (l : List ℕ) : 1 ≤ next l := by
  unfold next
  apply le_csInf
  · let h := l.headD 0
    let M := h + l.sum + 1
    refine ⟨2^M - h, ?_, ?_, ?_⟩
    · have hh : h < 2^M := by
        calc h < M := by dsimp [M]; omega
             _ < 2^M := Nat.lt_two_pow_self
      omega
    · intro hm
      have hle : 2^M - h ≤ l.sum := List.le_sum_of_mem hm
      have hlt : M < 2^M := Nat.lt_two_pow_self
      dsimp [M] at hle hlt ⊢
      omega
    · have hh : h ≤ 2^M := by
        have : h < 2^M := by
          calc h < M := by dsimp [M]; omega
               _ < 2^M := Nat.lt_two_pow_self
        omega
      rw [Nat.add_sub_of_le hh]
      exact wt_two_pow_le M
  · intro b hb
    exact hb.1

/-- Every term of the greedy sequence is a positive integer. -/
lemma terms_pos : ∀ k, ∀ x ∈ terms k, 1 ≤ x := by
  intro k
  induction k with
  | zero => simp [terms]
  | succ k ih =>
      intro x hx
      simp [terms] at hx
      rcases hx with rfl | hx
      · exact next_pos _
      · exact ih _ hx

/-- `terms k` has exactly `k + 1` elements. -/
lemma terms_length : ∀ k, (terms k).length = k + 1 := by
  intro k
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

/-- The sequence maps positive indices to positive integers (the MapsTo part of BijOn). -/
lemma maps_to : Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro n hn
  change 1 ≤ n at hn
  dsimp
  have hn0 : n ≠ 0 := by omega
  rw [a, if_neg hn0]
  have hlt : n - 1 < (terms (n - 1)).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  apply terms_pos
  have hmem : (terms (n - 1)).reverse[n - 1] ∈ (terms (n - 1)).reverse :=
    List.getElem_mem hlt
  simpa only [List.mem_reverse] using hmem

/-- Step 1: the greedy sequence never repeats a value (distinctness is built into `next`). -/
def H1 : Prop := Set.InjOn a {n : ℕ | 1 ≤ n}

/-- Step 2 (the hard part): every positive integer eventually appears in the sequence. -/
def H2 : Prop := Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288139.main := by
  intro hinj hsurj
  exact ⟨maps_to, hinj, hsurj⟩

end OMA.R_oeis_a288139_R1
