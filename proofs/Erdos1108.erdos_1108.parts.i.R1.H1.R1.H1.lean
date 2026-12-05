import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1
import Mathlib

/-! The set is empty. The large factorials vanish modulo `5040`, and each of the `54` small parts
outside the list is a quadratic non-residue modulo `16`, `9`, `5` or `7` (checked over the `64`
subsets of `{1, …, 6}`), while squares are `0, 1, 4, 9 (mod 16)`, `0, 1, 4, 7 (mod 9)`,
`0, 1, 4 (mod 5)` and `0, 1, 2, 4 (mod 7)`. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

lemma OMA.E1108.small_nonres0 : ∀ T ∈ (Finset.Icc 1 6).powerset,
    (∑ n ∈ T, n.factorial) ∉ ({0, 1, 9, 25, 121, 144, 721, 729, 841, 865} : Finset ℕ) →
    ((∑ n ∈ T, n.factorial) % 16 ≠ 0 ∧ (∑ n ∈ T, n.factorial) % 16 ≠ 1 ∧
        (∑ n ∈ T, n.factorial) % 16 ≠ 4 ∧ (∑ n ∈ T, n.factorial) % 16 ≠ 9) ∨
      ((∑ n ∈ T, n.factorial) % 9 ≠ 0 ∧ (∑ n ∈ T, n.factorial) % 9 ≠ 1 ∧
        (∑ n ∈ T, n.factorial) % 9 ≠ 4 ∧ (∑ n ∈ T, n.factorial) % 9 ≠ 7) ∨
      ((∑ n ∈ T, n.factorial) % 5 ≠ 0 ∧ (∑ n ∈ T, n.factorial) % 5 ≠ 1 ∧
        (∑ n ∈ T, n.factorial) % 5 ≠ 4) ∨
      ((∑ n ∈ T, n.factorial) % 7 ≠ 0 ∧ (∑ n ∈ T, n.factorial) % 7 ≠ 1 ∧
        (∑ n ∈ T, n.factorial) % 7 ≠ 2 ∧ (∑ n ∈ T, n.factorial) % 7 ≠ 4) := by
  decide

lemma OMA.E1108.small_nonres (T : Finset ℕ) (hT : T ∈ (Finset.Icc 1 6).powerset) (s : ℕ)
    (hs : ∑ n ∈ T, n.factorial = s)
    (hG : s ∉ ({0, 1, 9, 25, 121, 144, 721, 729, 841, 865} : Finset ℕ)) :
    (s % 16 ≠ 0 ∧ s % 16 ≠ 1 ∧ s % 16 ≠ 4 ∧ s % 16 ≠ 9) ∨
      (s % 9 ≠ 0 ∧ s % 9 ≠ 1 ∧ s % 9 ≠ 4 ∧ s % 9 ≠ 7) ∨
      (s % 5 ≠ 0 ∧ s % 5 ≠ 1 ∧ s % 5 ≠ 4) ∨
      (s % 7 ≠ 0 ∧ s % 7 ≠ 1 ∧ s % 7 ≠ 2 ∧ s % 7 ≠ 4) := by
  subst hs
  exact OMA.E1108.small_nonres0 T hT hG

lemma OMA.E1108.sq_mod (m : ℕ) :
    (m ^ 2 % 16 = 0 ∨ m ^ 2 % 16 = 1 ∨ m ^ 2 % 16 = 4 ∨ m ^ 2 % 16 = 9) ∧
    (m ^ 2 % 9 = 0 ∨ m ^ 2 % 9 = 1 ∨ m ^ 2 % 9 = 4 ∨ m ^ 2 % 9 = 7) ∧
    (m ^ 2 % 5 = 0 ∨ m ^ 2 % 5 = 1 ∨ m ^ 2 % 5 = 4) ∧
    (m ^ 2 % 7 = 0 ∨ m ^ 2 % 7 = 1 ∨ m ^ 2 % 7 = 2 ∨ m ^ 2 % 7 = 4) := by
  have h16 : ∀ r < 16, r ^ 2 % 16 = 0 ∨ r ^ 2 % 16 = 1 ∨ r ^ 2 % 16 = 4 ∨ r ^ 2 % 16 = 9 := by
    decide
  have h9 : ∀ r < 9, r ^ 2 % 9 = 0 ∨ r ^ 2 % 9 = 1 ∨ r ^ 2 % 9 = 4 ∨ r ^ 2 % 9 = 7 := by decide
  have h5 : ∀ r < 5, r ^ 2 % 5 = 0 ∨ r ^ 2 % 5 = 1 ∨ r ^ 2 % 5 = 4 := by decide
  have h7 : ∀ r < 7, r ^ 2 % 7 = 0 ∨ r ^ 2 % 7 = 1 ∨ r ^ 2 % 7 = 2 ∨ r ^ 2 % 7 = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.pow_mod]; exact h16 _ (Nat.mod_lt _ (by norm_num))
  · rw [Nat.pow_mod]; exact h9 _ (Nat.mod_lt _ (by norm_num))
  · rw [Nat.pow_mod]; exact h5 _ (Nat.mod_lt _ (by norm_num))
  · rw [Nat.pow_mod]; exact h7 _ (Nat.mod_lt _ (by norm_num))

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1108_erdos_1108_parts_i_R1_H1_R1.H1 := by
  apply Set.Finite.subset Set.finite_empty
  intro a ha
  obtain ⟨S, hS, haS, hG, m, hm⟩ := ha
  exfalso
  have hsplit : (∑ n ∈ S.filter (· < 7), n.factorial) +
      (∑ n ∈ S.filter (fun n => ¬ n < 7), n.factorial) = ∑ n ∈ S, n.factorial :=
    Finset.sum_filter_add_sum_filter_not S (· < 7) (fun n => n.factorial)
  have hbig : 5040 ∣ ∑ n ∈ S.filter (fun n => ¬ n < 7), n.factorial := by
    apply Finset.dvd_sum
    intro n hn
    rw [Finset.mem_filter] at hn
    have h7 : Nat.factorial 7 ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
    exact (show (5040 : ℕ) = Nat.factorial 7 by decide) ▸ h7
  have hT : S.filter (· < 7) ∈ (Finset.Icc 1 6).powerset := by
    rw [Finset.mem_powerset]
    intro n hn
    rw [Finset.mem_filter] at hn
    have := hS n hn.1
    rw [Finset.mem_Icc]; omega
  generalize hs : ∑ n ∈ S.filter (· < 7), n.factorial = s at hG hsplit
  have key := OMA.E1108.small_nonres _ hT s hs hG
  generalize hB : ∑ n ∈ S.filter (fun n => ¬ n < 7), n.factorial = B at hbig hsplit
  generalize hA : ∑ n ∈ S, n.factorial = A at hsplit haS
  have hsq := OMA.E1108.sq_mod m
  generalize hM : m ^ 2 = M at hsq hm
  have e16 : M % 16 = s % 16 := by omega
  have e9 : M % 9 = s % 9 := by omega
  have e5 : M % 5 = s % 5 := by omega
  have e7 : M % 7 = s % 7 := by omega
  clear hs hB hA hT hS hG hsplit hbig haS hm
  obtain ⟨q16, q9, q5, q7⟩ := hsq
  rcases key with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩
  · rcases q16 with h | h | h | h <;> omega
  · rcases q9 with h | h | h | h <;> omega
  · rcases q5 with h | h | h <;> omega
  · rcases q7 with h | h | h | h <;> omega
