import Mathlib

/-!
# Expected number of substring in random string

Source: https://mathoverflow.net/questions/253576 (Artsem Zhuk, 2016-10-31).

Let `N n k a` denote the number of pairs `(s, t)` of a length-`n` string `s` and a length-`k`
string `t` over an alphabet of size `a` such that `t` occurs as a contiguous substring of `s`.
Equivalently, `N n k a / a^n` is the expected number of distinct length-`k` substrings of a
uniformly random string of length `n`.

This formalization records four exact and asymptotic facts for `a ≥ 1` and `1 ≤ k ≤ n`:
1. Exact formula for `k = 1`: `N n 1 a = a * (a ^ n - (a - 1) ^ n)`, and exact `k = n` count
   `N n n a = a ^ n`.
2. Upper bound: `N n k a ≤ a ^ n * min (a ^ k) (n - k + 1)`.
3. Disjoint-block lower bound:
   `a ^ (n + k) - a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) ≤ N n k a`.
4. Fixed-`k` asymptotic expectation:
   `N n k a / a ^ n → a ^ k` as `n → ∞`.
-/

namespace OMA.S_mo_253576

open Filter

/-- `t` occurs as a contiguous substring of `s`. -/
def IsSubstring {n k a : ℕ} (t : Fin k → Fin a) (s : Fin n → Fin a) : Prop :=
  ∃ (j : ℕ) (hj : j + k ≤ n), ∀ i : Fin k, t i = s ⟨j + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 j) hj⟩

/-- Number of pairs `(s, t)` of strings of lengths `n` and `k` over `Fin a` such that `t` is a
contiguous substring of `s`. -/
noncomputable def N (n k a : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset ((Fin n → Fin a) × (Fin k → Fin a))).filter
    (fun p => IsSubstring p.2 p.1)).card

/-- Exact formulas (`k = 1`, `k = n`), upper bound, disjoint-block lower bound, and asymptotic
expectation of distinct length-`k` substrings in a uniformly random length-`n` string over an
alphabet of size `a`. -/
theorem main :
    (∀ n a : ℕ, 1 ≤ a → N n 1 a = a * (a ^ n - (a - 1) ^ n)) ∧
    (∀ n a : ℕ, 1 ≤ n → 1 ≤ a → N n n a = a ^ n) ∧
    (∀ n k a : ℕ, 1 ≤ k → k ≤ n → 1 ≤ a →
      N n k a ≤ a ^ n * min (a ^ k) (n - k + 1)) ∧
    (∀ n k a : ℕ, 1 ≤ k → k ≤ n → 1 ≤ a →
      a ^ (n + k) - a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) ≤ N n k a) ∧
    (∀ k a : ℕ, 1 ≤ k → 1 ≤ a →
      Tendsto (fun n : ℕ => (N n k a : ℝ) / (a : ℝ) ^ n) atTop (nhds ((a : ℝ) ^ k))) := by
  sorry

end OMA.S_mo_253576
