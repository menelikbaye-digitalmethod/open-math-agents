import Mathlib

/-!
# Questions involving primes p = 1 (mod 4)

Source: https://mathoverflow.net/questions/348562
Credit: @JeremyDevs

Question (MathOverflow 348562, Zhi-Wei Sun, 2019). Any prime `p ≡ 1 (mod 4)` can be written
uniquely as `s_p^2 + t_p^2` with `s_p, t_p ∈ {1, 2, 3, …}`, `2 ∤ s_p` and `2 ∣ t_p`. For any
positive integer `n` define `S(n) := ∑_{p ≤ n, p ≡ 1 (mod 4)} s_p` and
`T(n) := ∑_{p ≤ n, p ≡ 1 (mod 4)} t_p`. Conjecture: `lim_{n → +∞} S(n)/T(n) = 1`. Question 1: is
the conjecture true? (Question 2, on the ratio of `∑ s_p/t_p` and `∑ t_p/s_p`, asks for the
existence of an unspecified constant and is not formalized.)

`main` states the conjecture.

Conventions:
* By uniqueness of the representation, `S(n)` is the sum of `s` over all pairs `(s, t)` of
  positive integers with `s` odd, `t` even and `s^2 + t^2` a prime `≤ n` (such a prime is
  automatically `≡ 1 (mod 4)`), and `T(n)` is the sum of `t` over the same pairs; both sums
  range over `1 ≤ s, t ≤ n`.
-/

namespace OMA.S_mo_348562

/-- `S(n) = ∑_{p ≤ n, p ≡ 1 (mod 4)} s_p`. -/
def S (n : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc 1 n,
    if s % 2 = 1 ∧ t % 2 = 0 ∧ (s ^ 2 + t ^ 2).Prime ∧ s ^ 2 + t ^ 2 ≤ n then s else 0

/-- `T(n) = ∑_{p ≤ n, p ≡ 1 (mod 4)} t_p`. -/
def T (n : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc 1 n,
    if s % 2 = 1 ∧ t % 2 = 0 ∧ (s ^ 2 + t ^ 2).Prime ∧ s ^ 2 + t ^ 2 ≤ n then t else 0

/-- `S(n)/T(n) → 1` as `n → ∞`. -/
theorem main : Filter.Tendsto (fun n : ℕ => (S n : ℝ) / (T n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_348562
