import OMAStatements.S_oeis_a277684
import Mathlib

/-!
Proof of oeis-a277684: the halving lemma of Hoft (doubling adds one Collatz step, so a run of
length 2^(k+1) - 1 at 2^(n+1) + 1 gives a run of length 2^k - 1 at 2^n + 1), iterated, and
minimality of the index.
-/

namespace OMA.P_oeis_a277684
open OMA.S_oeis_a277684

theorem collatz_two_mul (m : ℕ) : collatz (2 * m) = m := by
  unfold collatz
  rw [if_pos (by omega)]
  omega

theorem iter_two_mul (m i : ℕ) : collatz^[i + 1] (2 * m) = collatz^[i] m := by
  rw [Function.iterate_succ_apply, collatz_two_mul]

theorem steps_two_mul (m : ℕ) (_hm : 1 ≤ m) : steps (2 * m) = steps m + 1 := by
  classical
  unfold steps
  by_cases h : ∃ i : ℕ, collatz^[i] m = 1
  · have h' : ∃ i : ℕ, collatz^[i] (2 * m) = 1 := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i + 1, by rw [iter_two_mul]; exact hi⟩
    rw [dif_pos h, dif_pos h']
    have : Nat.find h' = Nat.find h + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨by rw [iter_two_mul]; exact Nat.find_spec h, ?_⟩
      intro j hj
      rcases j with _ | j
      · simp only [Function.iterate_zero, id_eq]
        omega
      · rw [iter_two_mul]
        exact Nat.find_min h (by omega)
    rw [this]
    rfl
  · have h' : ¬ ∃ i : ℕ, collatz^[i] (2 * m) = 1 := by
      rintro ⟨i, hi⟩
      rcases i with _ | i
      · simp only [Function.iterate_zero, id_eq] at hi
        omega
      · rw [iter_two_mul] at hi
        exact h ⟨i, hi⟩
    rw [dif_neg h, dif_neg h']
    rfl

theorem steps_two_mul_eq (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    steps (2 * a) = steps (2 * b) ↔ steps a = steps b := by
  rw [steps_two_mul a ha, steps_two_mul b hb]
  constructor
  · intro h
    exact ENat.add_left_injective_of_ne_top ENat.one_ne_top h
  · intro h
    rw [h]

theorem steps_two_ne_three : steps 2 ≠ steps 3 := by
  classical
  have h2 : steps 2 = 1 := by
    have := steps_two_mul 1 le_rfl
    have h1 : steps 1 = 0 := by
      unfold steps
      have h : ∃ i : ℕ, collatz^[i] 1 = 1 := ⟨0, rfl⟩
      rw [dif_pos h]
      have : Nat.find h = 0 := by
        rw [Nat.find_eq_zero]; rfl
      rw [this]; rfl
    rw [h1] at this
    simpa using this
  rw [h2]
  intro h
  unfold steps at h
  by_cases hh : ∃ i : ℕ, collatz^[i] 3 = 1
  · rw [dif_pos hh] at h
    have h1 : Nat.find hh = 1 := by exact_mod_cast h.symm
    have := Nat.find_spec hh
    rw [h1] at this
    revert this
    decide
  · rw [dif_neg hh] at h
    exact absurd h (by simp)

/-- The halving lemma (Hoft). -/
theorem halve (n k : ℕ) (hk : 1 ≤ k) (h : RunLength (n + 1) (2 ^ (k + 1) - 1)) :
    RunLength n (2 ^ k - 1) := by
  obtain ⟨_, hrun, hend⟩ := h
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hn1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [pow_succ] at hrun hend
  rw [pow_succ] at hrun hend
  unfold RunLength
  generalize 2 ^ k = K at *
  generalize 2 ^ n = N at *
  have h2 := hrun 2 (by omega) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi1 hi2
    have hi := hrun (2 * i) (by omega) (by omega)
    rw [← h2] at hi
    have e1 : N * 2 + 2 * i = 2 * (N + i) := by ring
    have e2 : N * 2 + 2 = 2 * (N + 1) := by ring
    rw [e1, e2] at hi
    exact (steps_two_mul_eq _ _ (by omega) (by omega)).1 hi
  · intro hc
    apply hend
    rw [← h2]
    have e1 : N * 2 + (K * 2 - 1) + 1 = 2 * (N + (K - 1) + 1) := by omega
    have e2 : N * 2 + 2 = 2 * (N + 1) := by ring
    rw [e1, e2]
    exact (steps_two_mul_eq _ _ (by omega) (by omega)).2 hc

theorem not_run_zero (k : ℕ) (hk : 1 ≤ k) : ¬ RunLength 0 (2 ^ (k + 1) - 1) := by
  rintro ⟨_, hrun, _⟩
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [pow_succ] at hrun
  have := hrun 2 (by omega) (by omega)
  exact steps_two_ne_three this.symm

theorem pred (k' k : ℕ) (hk : 1 ≤ k) (h : RunLength k' (2 ^ (k + 1) - 1)) :
    1 ≤ k' ∧ RunLength (k' - 1) (2 ^ k - 1) := by
  rcases k' with _ | j
  · exact absurd h (not_run_zero k hk)
  · exact ⟨by omega, halve j k hk h⟩

theorem descend (d : ℕ) : ∀ (m k' : ℕ), 1 ≤ m → RunLength k' (2 ^ (m + d + 1) - 1) →
    ∃ j, j < k' ∧ RunLength j (2 ^ m - 1) := by
  induction d with
  | zero =>
    intro m k' hm h
    obtain ⟨h1, h2⟩ := pred k' m hm h
    exact ⟨k' - 1, by omega, h2⟩
  | succ d ih =>
    intro m k' hm h
    obtain ⟨h1, h2⟩ := pred k' (m + d + 1) (by omega) h
    obtain ⟨j, hj, hr⟩ := ih m (k' - 1) hm h2
    exact ⟨j, by omega, hr⟩

end OMA.P_oeis_a277684

theorem OMA.solution : type_of% @OMA.S_oeis_a277684.main := by
  intro m n k k' hm hmn hk hk'
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨j, hj, hr⟩ := OMA.P_oeis_a277684.descend d m k' hm hk'.1
  by_contra hc
  exact hk.2 j (by omega) hr
