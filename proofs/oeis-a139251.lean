import OMAStatements.S_oeis_a139251

open OMA.S_oeis_a139251 Finset

private theorem added_pow (i : ℕ) : added (2 ^ i) = 2 ^ i := by
  rw [added]
  simp [Nat.log_pow (by decide : 1 < 2)]

private theorem added_inner {i j : ℕ} (hj : 0 < j) (hlt : j < 2 ^ i) :
    added (2 ^ i + j) = 2 * added j + added (j + 1) := by
  have hlog : Nat.log 2 (2 ^ i + j) = i :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).2 ⟨by omega, by rw [pow_succ]; omega⟩
  rw [added]
  simp [hlog, show 1 < 2 ^ i by omega, hj]

private abbrev stageSum (b : ℕ) := ∑ j ∈ range b, added j
private abbrev block (b : ℕ) := ∑ j ∈ range b, added (b+j)

private theorem sum_block (i : ℕ) : block (2^i) + 1 = 3 * stageSum (2^i) + 2 * 2^i := by
  let b := 2 ^ i
  have hb : 0 < b := pow_pos (by decide) _
  have h0 : added 0 = 0 := by rw [added]; decide
  have h1 : added 1 = 1 := by simpa using added_pow 0
  have hw : added b = b := added_pow i
  have point (j : ℕ) (hj : j ∈ range b) :
      added (b+j) + (if j = 0 then 1 else 0) =
        (2 * added j + added (j+1)) + (if j = 0 then b else 0) := by
    by_cases hz : j = 0
    · simp [hz, h0, h1, hw, Nat.add_comm]
    · simp [hz, b, added_inner (Nat.pos_of_ne_zero hz) (mem_range.mp hj : j < 2^i)]
  have total := sum_congr rfl point
  simp only [sum_add_distrib, sum_ite_eq', mem_range, hb, if_true, ← mul_sum] at total
  have shift : (∑ j ∈ range b, added (j+1)) = stageSum b + b := by
    have eq := (sum_range_succ added b).symm.trans (sum_range_succ' added b)
    simpa [stageSum, h0, hw, eq_comm] using eq
  rw [shift] at total
  change block b + 1 = 3 * stageSum b + 2*b
  change block b + 1 = 2 * stageSum b + (stageSum b + b) + b at total
  omega

private theorem stageSum_formula (i : ℕ) :
    3 * stageSum (2^i) + 3 * (2^i) = 2 * (2^i)^2 + 1 := by
  induction i with
  | zero => simp [stageSum, show added 0 = 0 by rw [added]; decide]
  | succ i ih =>
    have hs := sum_block i
    have split : stageSum (2^i + 2^i) = stageSum (2^i) + block (2^i) :=
      sum_range_add added _ _
    rw [pow_succ, Nat.mul_two, split]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a139251.main := by
  intro k hk
  dsimp only
  generalize exponent k = e
  intro hp
  cases e with
  | zero => exact (Nat.not_prime_zero (by simpa using hp)).elim
  | succ i =>
    simp only [Nat.succ_sub_one]
    let b := 2 ^ i
    have hb : 0 < b := pow_pos (by decide) _
    have hs := sum_block i
    have hpre := stageSum_formula i
    change block b + 1 = 3 * stageSum b + 2 * b at hs
    change 3 * stageSum b + 3 * b = 2*b^2+1 at hpre
    have endpt : 2 ^ (i+1) - 1 + 1 = b+b := by rw [pow_succ]; change b*2-1+1=b+b; omega
    rw [← Finset.Ico_add_one_right_eq_Icc, endpt, sum_Ico_eq_sum_range]
    have len : b+b - 2^i = b := by change b+b-b=b; omega
    rw [len]
    change block b = b * (2^(i+1)-1)
    have hsub : 2^(i+1)-1+1 = 2*b := by omega
    nlinarith only [hs, hpre, congrArg (b * ·) hsub]
