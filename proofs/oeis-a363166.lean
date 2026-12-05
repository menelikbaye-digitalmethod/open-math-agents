import OMAStatements.S_oeis_a363166
import Mathlib.Tactic

open OMA.S_oeis_a363166 Finset

namespace BoutonCount

private lemma middle_iff {y z : ℕ} (hy : y < z) :
    (0 < y ^^^ z ∧ y ^^^ z < y) ↔ 2^z.log2 ≤ y := by
  have bp : 0 < 2^z.log2 := by positivity
  have lo := Nat.log2_self_le (n := z) (by omega)
  have hi := Nat.lt_log2_self (n := z)
  rw [pow_succ] at hi
  have d : (y ^^^ z) / 2^z.log2 = y / 2^z.log2 ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt_le (k := 1) (m := z) (by simpa) (by omega)]
  have nz : y ^^^ z ≠ 0 := by simp; omega
  rcases lt_or_ge y (2^z.log2) with h | h
  · rw [Nat.div_eq_of_lt h, Nat.zero_xor] at d
    have := (Nat.le_div_iff_mul_le bp).1 d.ge
    omega
  · rw [Nat.div_eq_of_lt_le (k := 1) (m := y) (by simpa) (by omega), Nat.xor_self] at d
    have := Nat.lt_of_div_eq_zero bp d
    omega

private lemma count (z : ℕ) : largestHeapCount z = z - 2^z.log2 := by
  have eqn : (range z).filter (fun y => 0 < y ^^^ z ∧ y ^^^ z < y) =
      Ico (2^z.log2) z := by
    ext y
    simp only [mem_filter, mem_range, mem_Ico]
    by_cases h : y < z
    · simp [h, middle_iff h]
    · simp [h]
  rw [largestHeapCount, eqn, Nat.card_Ico]

private lemma geometric (k : ℕ) : 1 + ∑ i ∈ range k, (2 : ℕ)^i = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

private lemma difference (j : ℕ) (hj : 0 < j) : firstCumulative j = 2^j.log2 := by
  have eqn : (range j).filter (fun i => 2^(i+1) ≤ j) = range j.log2 := by
    ext i
    simp only [mem_filter, mem_range, ← Nat.le_log2 (Nat.ne_of_gt hj)]
    have := Nat.log2_le_self j
    omega
  rw [firstCumulative, eqn, geometric]

end BoutonCount

theorem OMA.solution : type_of% @OMA.S_oeis_a363166.main := by
  intro n hn
  have total : bouton n + a063915 (n-1) = ∑ i ∈ range n, (i+1) := by
    rw [bouton, a063915, show n-1+1 = n by omega, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [BoutonCount.count, BoutonCount.difference _ (by omega)]
    exact Nat.sub_add_cancel (Nat.log2_self_le (by omega))
  omega
