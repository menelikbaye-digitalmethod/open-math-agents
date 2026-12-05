import Mathlib

/-!
# A354062: a(n) = Li(-2^n, 1/3), where Li(n, z) is the polylogarithm function

Source: https://oeis.org/A354062
Conjecture (from the entry): "Conjecture: for k >= 0, a(n) is divisible by 2^2^k+1 = A000215(k)
for all n >= 2^max{k,1}." - Jianing Song, May 17 2022

Formalization notes.
* Offset 2. The polylogarithm is Li(s, z) = Sum_{m>=1} z^m / m^s, so
  Li(-2^n, 1/3) = Sum_{m>=1} m^(2^n) / 3^m, which is the formula a(n) = Sum_{k>=1} k^2^n/3^k
  given in the entry. `a n` is this series as a real `tsum`, indexed by `k + 1` for `k : ℕ`.
* The entry notes that a(n) is an integer for n >= 2 (Aloff, 2022). "a(n) is divisible by d"
  is stated as: a(n) equals d times an integer.
* The condition n >= 2^max(k,1) implies n >= 2, so every n covered lies in the range of the
  sequence. `2 ^ 2 ^ k` is `2 ^ (2 ^ k)`.
-/

namespace OMA.S_oeis_a354062

/-- A354062(n) = Li(-2^n, 1/3) = Sum_{m >= 1} m^(2^n) / 3^m. -/
noncomputable def a (n : ℕ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (2 ^ n) / 3 ^ (k + 1)

theorem main : ∀ k n : ℕ, 2 ^ (max k 1) ≤ n →
    ∃ c : ℤ, a n = ((2 ^ 2 ^ k + 1 : ℕ) : ℝ) * (c : ℝ) := by
  sorry

end OMA.S_oeis_a354062
