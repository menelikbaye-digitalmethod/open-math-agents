import OMAStatements.S_oeis_a074766

-- Reduction oeis-a074766.R1 of oeis-a074766.
-- Credit: @goldjoshua81-dev

/-!
# A074766: the finite range below 19509 and Dusart's two explicit bounds

The conjecture is `p(2n) - 2 p(n) < 2n` for every `n ≥ 1`, with `p(k)` the `k`-th prime
(`p 1 = 2`). Explicit estimates for the `k`-th prime settle the large range:

* `H2` is Dusart's lower bound `p(k) ≥ k (log k + log log k - 1)`, proved for all `k ≥ 2`
  (P. Dusart, *The kth prime is greater than k(ln k + ln ln k - 1) for k ≥ 2*,
  Math. Comp. 68 (1999), 411–415). It is only needed here for `k ≥ 19509`.
* `H3` is Dusart's upper bound `p(k) ≤ k (log k + log log k - 0.9484)` for `k ≥ 39017`.
* `H1` is the finite check `1 ≤ n < 19509`, which needs the primes up to `p(39016)`.

For `n ≥ 19509`, `2n ≥ 39018`, and the two bounds give
`p(2n) - 2 p(n) ≤ 2n (log 2 + (log log 2n - log log n) + 0.0516)`. Since
`log log 2n - log log n ≤ log 2 / log n ≤ 1/14` (because `n ≥ 2^14`), the bracket is below
`0.6932 + 0.0715 + 0.0516 < 1`. No hypothesis mentions the target or `main`.
-/

namespace OMA.R_oeis_a074766_R1

open OMA.S_oeis_a074766 Real

private lemma tail_ineq {n : ℕ} (hn : 19509 ≤ n) (lo hi : ℝ)
    (hlo : (n : ℝ) * (log (n : ℝ) + log (log (n : ℝ)) - 1) ≤ lo)
    (hhi : hi ≤ ((2 * n : ℕ) : ℝ) * (log ((2 * n : ℕ) : ℝ) + log (log ((2 * n : ℕ) : ℝ)) - 0.9484)) :
    hi - 2 * lo < 2 * (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [h2n] at hhi
  have hlog2n : log (2 * (n : ℝ)) = log 2 + log (n : ℝ) := Real.log_mul (by norm_num) hn0.ne'
  rw [hlog2n] at hhi
  -- log n ≥ 14 log 2
  have hx : (16384 : ℝ) ≤ n := by exact_mod_cast (show 16384 ≤ n by omega)
  have hL : 14 * log 2 ≤ log (n : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 16384) hx
    rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow] at h
    push_cast at h
    linarith
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  have hLpos : 0 < log (n : ℝ) := by linarith
  -- log log 2n - log log n ≤ log 2 / log n
  have hratio : log (log 2 + log (n : ℝ)) - log (log (n : ℝ)) ≤ log 2 / log (n : ℝ) := by
    rw [← Real.log_div (by linarith) hLpos.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < (log 2 + log (n : ℝ)) / log (n : ℝ) by positivity)
    have e : (log 2 + log (n : ℝ)) / log (n : ℝ) - 1 = log 2 / log (n : ℝ) := by
      field_simp; ring
    linarith
  have hfrac : log 2 / log (n : ℝ) ≤ 1 / 14 := by
    rw [div_le_iff₀ hLpos]; linarith
  have key : 2 * (n : ℝ) * (log 2 + log (n : ℝ) + log (log 2 + log (n : ℝ)) - 0.9484)
      - 2 * ((n : ℝ) * (log (n : ℝ) + log (log (n : ℝ)) - 1)) < 2 * (n : ℝ) := by
    have hb : log 2 + (log (log 2 + log (n : ℝ)) - log (log (n : ℝ))) + 0.0516 < 1 := by
      linarith
    nlinarith
  linarith

/-- The finite range: the conjecture for `1 ≤ n < 19509`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n < 19509 → (prime (2 * n) : ℤ) - 2 * prime n < 2 * n

/-- Dusart's lower bound for the `k`-th prime (Math. Comp. 1999), on the range used here. -/
def H2 : Prop := ∀ k : ℕ, 19509 ≤ k →
  (k : ℝ) * (log (k : ℝ) + log (log (k : ℝ)) - 1) ≤ (prime k : ℝ)

/-- Dusart's upper bound for the `k`-th prime, valid for `k ≥ 39017`. -/
def H3 : Prop := ∀ k : ℕ, 39017 ≤ k →
  (prime k : ℝ) ≤ (k : ℝ) * (log (k : ℝ) + log (log (k : ℝ)) - 0.9484)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a074766.main := by
  intro h1 h2 h3 n hn
  by_cases h : n < 19509
  · exact h1 n hn h
  · have hn' : 19509 ≤ n := by omega
    have hlo := h2 n hn'
    have hhi := h3 (2 * n) (by omega)
    have t := tail_ineq hn' (prime n : ℝ) (prime (2 * n) : ℝ) hlo hhi
    have t' : ((prime (2 * n) : ℤ) : ℝ) - 2 * ((prime n : ℤ) : ℝ) < 2 * ((n : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast t'

end OMA.R_oeis_a074766_R1
