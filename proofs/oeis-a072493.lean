import OMAStatements.S_oeis_a072493

-- Problem: oeis-a072493, Hadjicostas' two conjectures on base-4/3 digit counts.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- With M(0) = 1 and M(L+1) = 4 * ceil(M(L)/3), the numbers with at most L base-4/3 digits are
-- exactly those below M(L): m > 0 has one digit more than 3*floor(m/4), and 3*floor(m/4) < M(L)
-- iff m < 4 * ceil(M(L)/3). So the numbers with exactly L digits form an interval, and its
-- multiples of 3 number Q(L) - Q(L-1) with Q(L) = ceil(M(L)/3). The running sums of a satisfy
-- a(0) + ... + a(n+1) = Q(n), since Q(n+1) = ceil(4 Q(n)/3) = Q(n) + ceil(Q(n)/3); hence
-- a(n+2) = Q(n+1) - Q(n) and a(1) = Q(0) = 1. For the second claim the counts are M(n) - M(n-1).

namespace A072493Aux

open OMA.S_oeis_a072493

def M : ℕ → ℕ
  | 0 => 1
  | L + 1 => 4 * ((M L + 2) / 3)

theorem M_pos : ∀ L, 1 ≤ M L
  | 0 => le_rfl
  | L + 1 => by
    have := M_pos L
    show 1 ≤ 4 * ((M L + 2) / 3)
    omega

theorem len_zero : (digits43 0).length = 0 := by rw [digits43]; simp

theorem len_pos (m : ℕ) (hm : 0 < m) :
    (digits43 m).length = (digits43 (3 * (m / 4))).length + 1 := by
  rw [digits43, if_neg (by omega), List.length_cons]

theorem le_iff : ∀ L m, (digits43 m).length ≤ L ↔ m < M L
  | 0, m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [len_zero, M]
    · rw [len_pos m hm]; show _ ↔ m < 1; omega
  | L + 1, m => by
    have hML := M_pos L
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [len_zero]; show 0 ≤ L + 1 ↔ 0 < 4 * ((M L + 2) / 3); omega
    · rw [len_pos m hm, Nat.add_le_add_iff_right, le_iff L]
      show 3 * (m / 4) < M L ↔ m < 4 * ((M L + 2) / 3)
      omega

theorem M_mono (L : ℕ) : M L ≤ M (L + 1) := by
  have := M_pos L
  show M L ≤ 4 * ((M L + 2) / 3)
  omega

/-- multiples of 3 in an interval -/
theorem card_mult3 (a : ℕ) : ∀ b, a ≤ b →
    ((Finset.Ico a b).filter (fun m => 3 ∣ m)).card = (b + 2) / 3 - (a + 2) / 3 := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hab, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]; omega

theorem psum : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 2), a k = (M n + 2) / 3
  | 0 => by simp [Finset.sum_range_succ, a, M]
  | n + 1 => by
    show ∑ k ∈ Finset.range (n + 2 + 1), a k = (M (n + 1) + 2) / 3
    have ha : a (n + 2) = ((∑ k ∈ Finset.range (n + 2), a k) + 2) / 3 := by
      rw [a, Fin.sum_univ_eq_sum_range a]
    rw [Finset.sum_range_succ, ha, psum n]
    show (M n + 2) / 3 + ((M n + 2) / 3 + 2) / 3 = (4 * ((M n + 2) / 3) + 2) / 3
    omega

theorem a_succ_succ (n : ℕ) : a (n + 2) = (M (n + 1) + 2) / 3 - (M n + 2) / 3 := by
  have h1 : ∑ k ∈ Finset.range (n + 2 + 1), a k = (M (n + 1) + 2) / 3 := psum (n + 1)
  rw [Finset.sum_range_succ, psum n] at h1
  omega

theorem a_one : a 1 = 1 := by rw [a]

theorem claim1 (n : ℕ) (hn : 1 ≤ n) :
    {m : ℕ | 3 ∣ m ∧ (digits43 m).length = n - 1}.ncard = a n := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  rw [show L + 1 - 1 = L by omega]
  rcases L with _ | j
  · have : {m : ℕ | 3 ∣ m ∧ (digits43 m).length = 0} =
        ↑((Finset.Ico 0 (M 0)).filter (fun m => 3 ∣ m)) := by
      ext m
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Ico]
      have := le_iff 0 m
      omega
    rw [this, Set.ncard_coe_finset, card_mult3 0 (M 0) (Nat.zero_le _)]
    show (M 0 + 2) / 3 - (0 + 2) / 3 = a 1
    rw [a_one]; rfl
  · have : {m : ℕ | 3 ∣ m ∧ (digits43 m).length = j + 1} =
        ↑((Finset.Ico (M j) (M (j + 1))).filter (fun m => 3 ∣ m)) := by
      ext m
      simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Ico]
      have h1 := le_iff j m
      have h2 := le_iff (j + 1) m
      omega
    rw [this, Set.ncard_coe_finset, card_mult3 _ _ (M_mono j)]
    exact (a_succ_succ j).symm

theorem claim2 (n : ℕ) (hn : 1 ≤ n) :
    {m : ℕ | (if m = 0 then 1 else (digits43 m).length) = n}.ncard = 4 * a n := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  rcases L with _ | j
  · have : {m : ℕ | (if m = 0 then 1 else (digits43 m).length) = 0 + 1} =
        ↑(Finset.range (M 1)) := by
      ext m
      simp only [Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio]
      have h1 := le_iff 0 m
      have h2 := le_iff 1 m
      have h3 : M 1 = 4 := rfl
      have h4 : M 0 = 1 := rfl
      split_ifs with h <;> omega
    rw [this, Set.ncard_coe_finset, Finset.card_range]
    show M 1 = 4 * a 1
    rw [a_one]; rfl
  · have hM := M_pos j
    have hM1 := M_pos (j + 1)
    have : {m : ℕ | (if m = 0 then 1 else (digits43 m).length) = j + 1 + 1} =
        ↑(Finset.Ico (M (j + 1)) (M (j + 2))) := by
      ext m
      simp only [Set.mem_setOf_eq, Finset.coe_Ico, Set.mem_Ico]
      have h1 := le_iff (j + 1) m
      have h2 := le_iff (j + 2) m
      have h3 := M_mono j
      split_ifs with h <;> omega
    rw [this, Set.ncard_coe_finset, Nat.card_Ico]
    show M (j + 2) - M (j + 1) = 4 * a (j + 2)
    rw [a_succ_succ j]
    have e1 : M (j + 2) = 4 * ((M (j + 1) + 2) / 3) := rfl
    have e2 : M (j + 1) = 4 * ((M j + 2) / 3) := rfl
    have h3 := M_mono j
    omega

end A072493Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a072493.main :=
  ⟨A072493Aux.claim1, A072493Aux.claim2⟩
