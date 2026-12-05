import OMAReductions.R_oeis_a203526_R1

/-!
For Kimberling's conjecture the prime 2 is automatic: the `k`th row of the
numerator has `k-1` even factors, enough for the 2-adic valuation of `(k-1)!`.
For an odd prime below the index, the two remaining inequalities involve only
the valuations of individual prime sums. Above half the index, each factorial
contains at most one multiple of the prime, so the required total is `n-p`.
-/

namespace OMA.R_oeis_a203526_R1_H2_R1

open Finset OMA.S_oeis_a203526

private theorem base_prime (i : ℕ) : (f i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem base_odd {i : ℕ} (hi : 0 < i) : Odd (f i) := by
  apply (base_prime i).odd_of_ne_two
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime hi
  simpa only [Nat.nth_prime_zero_eq_two, f] using h.ne'

private theorem row_ne_zero (k : ℕ) : (∏ j ∈ Ico 1 k, (f k + f j)) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  exact fun j _ => Nat.ne_of_gt (add_pos (base_prime k).pos (base_prime j).pos)

private theorem numerator_valuation (n p : ℕ) :
    (v n).factorization p = ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, (f k + f j).factorization p := by
  unfold v
  rw [Nat.factorization_prod_apply (fun k _ => row_ne_zero k)]
  apply sum_congr rfl
  intro k _
  exact Nat.factorization_prod_apply (fun j _ =>
    Nat.ne_of_gt (add_pos (base_prime k).pos (base_prime j).pos))

private theorem denominator_valuation (n p : ℕ) :
    (d n).factorization p = ∑ i ∈ range n, i.factorial.factorization p :=
  Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero i)

private theorem shift_sum (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, g i = ∑ k ∈ Icc 1 n, g (k-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [sum_range_succ, ih, hset, sum_insert (by simp)]
    simp [add_comm]

private theorem two_adic_bound (n : ℕ) : (d n).factorization 2 ≤ (v n).factorization 2 := by
  rw [denominator_valuation, numerator_valuation, shift_sum]
  apply sum_le_sum
  intro k hk
  have hkpos := (mem_Icc.mp hk).1
  calc
    (k - 1).factorial.factorization 2 ≤ k-1 := by
      simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two (k-1)
    _ = ∑ _j ∈ Ico 1 k, 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      exact Nat.prime_two.factorization_pos_of_dvd
        (add_pos (base_prime k).pos (base_prime j).pos).ne'
        (even_iff_two_dvd.mp ((base_odd hkpos).add_odd (base_odd (mem_Ico.mp hj).1)))

private theorem high_factorial {p i : ℕ} (hp : p.Prime) (hi : i < 2*p) :
    i.factorial.factorization p = if p ≤ i then 1 else 0 := by
  have hpow : i < p^2 := by nlinarith [hp.two_le, Nat.mul_le_mul_right p hp.two_le]
  have hlog : Nat.log p i < 2 := Nat.log_lt_of_lt_pow' (by decide) hpow
  rw [Nat.factorization_factorial hp hlog, show Ico 1 2 = {1} by decide]
  simp only [sum_singleton, pow_one]
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by simpa using h) (by simpa [two_mul] using hi)
  · exact Nat.div_eq_of_lt (by omega)

private theorem high_denominator {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ 2*p) :
    (d n).factorization p = n-p := by
  rw [denominator_valuation]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (by omega), high_factorial hp (by omega)]
    split_ifs <;> omega

/-- Odd primes below half the index, with the factorial valuations written by Legendre's formula. -/
def H1 : Prop := ∀ n p : ℕ, 50 < n → p.Prime → 2 < p → 2*p < n →
  (∑ i ∈ range n, ∑ e ∈ Ico 1 (Nat.log p i + 1), i / p ^ e) ≤
    ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, (f k + f j).factorization p

/-- Odd primes from half the index up to the last factorial need a total valuation of `n-p`. -/
def H2 : Prop := ∀ n p : ℕ, 50 < n → p.Prime → 2 < p → p < n → n ≤ 2*p →
  n-p ≤ ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, (f k + f j).factorization p

theorem main : H1 → H2 → OMA.R_oeis_a203526_R1.H2 := by
  intro small large n hn
  apply (Nat.factorization_le_iff_dvd
    (show d n ≠ 0 from prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero i))
    (show v n ≠ 0 from prod_ne_zero_iff.mpr (fun k _ => row_ne_zero k))).mp
  intro p
  by_cases hp : p.Prime
  · by_cases two : p = 2
    · subst p
      exact two_adic_bound n
    have odd : 2 < p := by have := hp.two_le; omega
    by_cases low : 2*p < n
    · rw [denominator_valuation, numerator_valuation]
      have h := small n p hn hp odd low
      simpa only [Nat.factorization_factorial hp (Nat.lt_succ_self _)] using h
    · have high : n ≤ 2*p := by omega
      rw [high_denominator hp n high, numerator_valuation]
      by_cases last : p < n
      · exact large n p hn hp odd last high
      · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ p)]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_oeis_a203526_R1_H2_R1
