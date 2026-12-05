import OMAStatements.S_oeis_a286047

-- Proof idea: the pairs (t(2j), t(2j+1)) of the Thue-Morse word are 01 or 10, so no 011 starts
-- at an odd position. Starting from an even position the scan either copies two letters (one
-- block 01 or 10) or replaces 011 by 1 and copies the following 0 (block 10); either way it is
-- at an even position again. So A286046 is a concatenation of the blocks 01 and 10, and the n-th
-- 0 is at position 2n-1 or 2n.

open OMA.S_oeis_a286047

namespace ThueMorse011

private theorem tm_pair (j : ℕ) : tm (2*j) + tm (2*j+1) = 1 := by
  have h : Nat.digits 2 (2*j+1) = 1 :: Nat.digits 2 j := by
    simpa [Nat.add_comm] using Nat.digits_add 2 (by decide) 1 j (by decide) (Or.inl (by decide))
  by_cases hz : j = 0
  · subst j
    decide
  · unfold tm
    rw [h, Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hz)]
    simp only [List.count_cons, beq_self_eq_true, show (0 == (1 : ℕ)) = false by decide,
      Bool.false_eq_true, ↓reduceIte, add_zero]
    omega

private theorem tm_pair' (p : ℕ) (hp : p % 2 = 0) : tm p + tm (p+1) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, p = 2*j := ⟨p/2, by omega⟩
  exact tm_pair j

/-- At an odd position no 011 starts: the letter is copied and the scan moves on by one. -/
private theorem step_odd (k p : ℕ) (hp : p % 2 = 1) (h : pos k = p) :
    pos (k+1) = p+1 ∧ w k = tm p := by
  have h2 := tm_pair' (p+1) (by omega)
  have e : p + 1 + 1 = p + 2 := rfl
  rw [e] at h2
  constructor
  · rw [pos, h, if_neg (by omega)]
  · rw [w, h, if_neg (by omega)]

/-- From an even position the scan produces a block 01 or 10 and is at an even position again. -/
private theorem step_even (k p : ℕ) (hp : p % 2 = 0) (h : pos k = p) :
    pos (k+1+1) % 2 = 0 ∧ w k + w (k+1) = 1 := by
  have h0 := tm_pair' p hp
  have h1 := tm_pair' (p+2) (by omega)
  have e3 : p + 2 + 1 = p + 3 := rfl
  rw [e3] at h1
  by_cases hm : tm p = 0 ∧ tm (p+1) = 1 ∧ tm (p+2) = 1
  · have hk1 : pos (k+1) = p + 3 := by rw [pos, h, if_pos hm]
    have hwk : w k = 1 := by rw [w, h, if_pos hm]
    obtain ⟨hk2, hw1⟩ := step_odd (k+1) (p+3) (by omega) hk1
    obtain ⟨_, _, hm3⟩ := hm
    refine ⟨by rw [hk2]; omega, ?_⟩
    rw [hwk, hw1]
    omega
  · have hk1 : pos (k+1) = p + 1 := by rw [pos, h, if_neg hm]
    have hwk : w k = tm p := by rw [w, h, if_neg hm]
    obtain ⟨hk2, hw1⟩ := step_odd (k+1) (p+1) (by omega) hk1
    refine ⟨by rw [hk2]; omega, ?_⟩
    rw [hwk, hw1]
    omega

private theorem at_pair (k : ℕ) : pos (2*k) % 2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by ring]
    exact (step_even (2*k) _ ih rfl).1

private theorem w_pair (k : ℕ) : w (2*k) + w (2*k+1) = 1 :=
  (step_even (2*k) _ (at_pair k) rfl).2

private theorem count_pairs (k : ℕ) : Nat.count (fun i => w i = 0) (2*k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, Nat.count_succ, Nat.count_succ, ih]
    have hp := w_pair k
    split_ifs <;> omega

private theorem nth_zero (k : ℕ) :
    Nat.nth (fun i => w i = 0) k = 2*k ∨ Nat.nth (fun i => w i = 0) k = 2*k+1 := by
  have hc := count_pairs k
  by_cases hz : w (2*k) = 0
  · left
    simpa only [hc] using Nat.nth_count (p := fun i => w i = 0) hz
  · have hp := w_pair k
    have h₁ : w (2*k+1) = 0 := by omega
    have hc' : Nat.count (fun i => w i = 0) (2*k+1) = k := by
      rw [Nat.count_succ, hc, if_neg hz, add_zero]
    right
    simpa only [hc'] using Nat.nth_count (p := fun i => w i = 0) h₁

theorem result (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℤ) - a n = 0 ∨ 2 * (n : ℤ) - a n = 1 := by
  unfold a
  rcases nth_zero (n-1) with h | h <;> omega

end ThueMorse011

theorem OMA.solution : type_of% @OMA.S_oeis_a286047.main := ThueMorse011.result
