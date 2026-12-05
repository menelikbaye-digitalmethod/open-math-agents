import OMAStatements.S_oeis_a240568

-- Reduction oeis-a240568.R1 of A240568: Difference between n times the n-th prime and twice the sum of the first n primes.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Mandl's inequality from two explicit bounds on the n-th prime

Write `u k = log k + log (log k)`. The classical bounds are `p_k ≥ k (u k - 1)` for `k ≥ 2`
(Dusart 1999) and `p_k ≤ k (u k - 0.9385)` for `k ≥ 8602` (Massias and Robin 1996). Since the two
constants differ by less than `1 / 2`, they imply `2 (p_1 + ... + p_n) < n p_n` for large `n`:
with `G n = n ^ 2 (u n - 1) / 2`, the inequality `log (n + 1) - log n ≥ 1 / (n + 1)` gives
`(n + 1) (u (n + 1) - 0.9385) + n / 4 ≤ G (n + 1) - G n` (`stepA`), so by induction
`p_1 + ... + p_n + (n (n - 1) - 8601 * 8600) / 8 ≤ 8601 p_8602 + G n - G 8601` (`sumBound`).
For `n ≥ 90000` the quadratic term exceeds `8601 p_8602 ≤ 8601 * 13 * 8602`, and `G n ≤ n p_n / 2`.

* `H1`: the upper bound of Massias and Robin;
* `H2`: the lower bound of Dusart;
* `H3`: Mandl's inequality for `8 < n < 90000`, a finite verification.
-/

namespace OMA.R_oeis_a240568_R1

open OMA.S_oeis_a240568

/-- Massias–Robin: `p_k ≤ k (log k + log log k - 0.9385)` for `k ≥ 8602`. -/
def H1 : Prop := ∀ k : ℕ, 8602 ≤ k →
  (prime k : ℝ) ≤ k * (Real.log k + Real.log (Real.log k) - 9385 / 10000)

/-- Dusart: `p_k ≥ k (log k + log log k - 1)` for `k ≥ 2`. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  (k : ℝ) * (Real.log k + Real.log (Real.log k) - 1) ≤ prime k

/-- Mandl's inequality in the finite range `8 < n < 90000`. -/
def H3 : Prop := ∀ n : ℕ, 8 < n → n < 90000 → 0 < a n

lemma log_le_of_le_pow (y : ℝ) (m : ℕ) (hy : 0 < y) (h : y ≤ (27 / 10 : ℝ) ^ m) : Real.log y ≤ m := by
  have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : (27 / 10 : ℝ) ^ m ≤ Real.exp m := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) h1 m
  exact (Real.log_le_iff_le_exp hy).2 (h.trans h2)

lemma one_le_log (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma log_succ (x : ℝ) (hx : 0 < x) : Real.log x + 1 / (x + 1) ≤ Real.log (x + 1) := by
  have h := Real.log_le_sub_one_of_pos (x := x / (x + 1)) (by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h
  have e : x / (x + 1) - 1 = -(1 / (x + 1)) := by
    field_simp
    ring
  linarith

lemma log_lin (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / 16 + 2 := by
  have h := Real.log_le_sub_one_of_pos (x := x / 16) (by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have h16 : Real.log 16 ≤ ((3 : ℕ) : ℝ) := log_le_of_le_pow 16 3 (by norm_num) (by norm_num)
  norm_num at h16
  linarith

lemma stepA (x : ℝ) (hx : 8601 ≤ x) :
    (x + 1) * (Real.log (x + 1) + Real.log (Real.log (x + 1)) - 9385 / 10000) + x / 4 ≤
      (x + 1) ^ 2 * (Real.log (x + 1) + Real.log (Real.log (x + 1)) - 1) / 2 -
        x ^ 2 * (Real.log x + Real.log (Real.log x) - 1) / 2 := by
  have hL0 := one_le_log x (by linarith)
  have h1 := log_succ x (by linarith)
  have hpos : 0 < 1 / (x + 1) := by positivity
  have h2 : Real.log (Real.log x) ≤ Real.log (Real.log (x + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h3 := log_lin (x + 1) (by linarith)
  have h4 : Real.log (Real.log (x + 1)) ≤ Real.log (x + 1) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hx2 : x - 1 ≤ x ^ 2 / (x + 1) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have key : x ^ 2 * (Real.log x + Real.log (Real.log x)) + x ^ 2 / (x + 1) ≤
      x ^ 2 * (Real.log (x + 1) + Real.log (Real.log (x + 1))) := by
    have h := mul_le_mul_of_nonneg_left (show Real.log x + Real.log (Real.log x) + 1 / (x + 1) ≤
      Real.log (x + 1) + Real.log (Real.log (x + 1)) by linarith) (sq_nonneg x)
    have e : x ^ 2 * (1 / (x + 1)) = x ^ 2 / (x + 1) := by ring
    nlinarith
  nlinarith

lemma sumBound (h1 : H1) (n : ℕ) (hn : 8601 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (prime k : ℝ)) + ((n : ℝ) * (n - 1) - 8601 * 8600) / 8 ≤
      8601 * (prime 8602 : ℝ) + (n : ℝ) ^ 2 * (Real.log n + Real.log (Real.log n) - 1) / 2 -
        (8601 : ℝ) ^ 2 * (Real.log 8601 + Real.log (Real.log 8601) - 1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : ∑ k ∈ Finset.Icc 1 8601, (prime k : ℝ) ≤ 8601 * (prime 8602 : ℝ) := by
      have h' := Finset.sum_le_card_nsmul (Finset.Icc 1 8601) (fun k => (prime k : ℝ))
        (prime 8602 : ℝ) (fun k hk => by
          have hk' := Finset.mem_Icc.1 hk
          unfold prime
          exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : k - 1 ≤ 8602 - 1))
      simpa using h'
    norm_num
    linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hA := stepA n (by exact_mod_cast hn)
    have hp := h1 (n + 1) (by omega)
    push_cast at hp ⊢
    linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240568.main := by
  intro h1 h2 h3 n hn
  rcases Nat.lt_or_ge n 90000 with hlt | hge
  · exact h3 n hn hlt
  · have hR := sumBound h1 n (by omega)
    have hG := h2 n (by omega)
    have hK := h1 8602 le_rfl
    have l1 : Real.log 8602 ≤ ((10 : ℕ) : ℝ) := log_le_of_le_pow 8602 10 (by norm_num) (by norm_num)
    have l0 := one_le_log 8602 (by norm_num)
    have l2 : Real.log (Real.log 8602) ≤ ((3 : ℕ) : ℝ) :=
      (Real.log_le_log (by linarith) l1).trans (log_le_of_le_pow _ 3 (by norm_num) (by norm_num))
    have hp : (prime 8602 : ℝ) ≤ 13 * 8602 := by
      push_cast at hK l1 l2
      nlinarith
    have m0 := one_le_log 8601 (by norm_num)
    have m1 : 0 ≤ Real.log (Real.log 8601) := Real.log_nonneg m0
    have g0 : 0 ≤ (8601 : ℝ) ^ 2 * (Real.log 8601 + Real.log (Real.log 8601) - 1) / 2 := by
      have : 0 ≤ Real.log 8601 + Real.log (Real.log 8601) - 1 := by linarith
      positivity
    have hn' : (90000 : ℝ) ≤ n := by exact_mod_cast hge
    have hnn : (90000 : ℝ) * 89999 ≤ n * (n - 1) := by nlinarith
    have hGn : (n : ℝ) ^ 2 * (Real.log n + Real.log (Real.log n) - 1) / 2 ≤ n * prime n / 2 := by
      have := mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ n by positivity)
      nlinarith
    have key : 2 * ∑ k ∈ Finset.Icc 1 n, (prime k : ℝ) < n * prime n := by
      nlinarith
    have : (0 : ℝ) < ((a n : ℤ) : ℝ) := by
      unfold a
      push_cast
      linarith
    exact_mod_cast this

end OMA.R_oeis_a240568_R1
