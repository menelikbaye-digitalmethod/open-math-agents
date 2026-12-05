import Mathlib

/-!
# OEIS A317932: denominators of Dirichlet square roots, A046644(n)/2^A007949(n)

Source: https://oeis.org/A317932
Credit: Sudharsan Rajendiran

A317932(n) (offset 1) is `A046644(n) / 2^A007949(n)`, where A046644(n) is the denominator of the
`n`-th coefficient of the Dirichlet square root of the Riemann zeta function (the rational sequence
`g` with `g(1) = 1` whose Dirichlet self-convolution is the all-ones sequence), and A007949(n) is the
3-adic valuation of `n`. The original definition (Antti Karttunen) was: denominators of the
rational sequence whose Dirichlet convolution with itself yields A002487, Stern's diatomic sequence;
the entry says this depends on a conjecture. We state that original characterization: for every
`n ≥ 1`, the denominator of `f(n)` equals `a(n)`, where `f(1) = 1` and
`f(n) = (1/2) (A002487(n) - Sum_{d | n, 1 < d < n} f(d) f(n/d))` for `n > 1`.

Conventions: `dsqrt b` is the Dirichlet square root of `b : ℕ → ℚ` (with `b 1 = 1`) given by the
displayed recursion (value `1` at `n ≤ 1`; only `n ≥ 1` matters); the proper divisors `d` with
`1 < d` are the `d | n`, `1 < d < n`. Denominators are `Rat.den` (lowest terms, positive).
-/

namespace OMA.S_oeis_a317932

/-- A002487: Stern's diatomic sequence, `s(0) = 0`, `s(1) = 1`, `s(2m) = s(m)`,
`s(2m+1) = s(m) + s(m+1)`. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if h : (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- The Dirichlet square root of `b`: `f(1) = 1` and
`f(n) = (b(n) - Sum_{d | n, 1 < d < n} f(d) f(n/d)) / 2` for `n > 1`. -/
def dsqrt (b : ℕ → ℚ) (n : ℕ) : ℚ :=
  if h : n ≤ 1 then 1
  else (b n - ∑ d ∈ (n.properDivisors.filter (1 < ·)).attach,
      dsqrt b d.1 * dsqrt b (n / d.1)) / 2
termination_by n
decreasing_by
  · exact (Nat.mem_properDivisors.mp (Finset.mem_filter.mp d.2).1).2
  · exact Nat.div_lt_self (by omega) (Finset.mem_filter.mp d.2).2

/-- A046644(n): the denominator of the `n`-th coefficient of the Dirichlet square root of zeta. -/
def A046644 (n : ℕ) : ℕ := (dsqrt (fun _ => 1) n).den

/-- A317932(n) = A046644(n) / 2^A007949(n), with A007949(n) the 3-adic valuation of `n`. -/
def a (n : ℕ) : ℕ := A046644 n / 2 ^ padicValNat 3 n

theorem main : ∀ n : ℕ, 1 ≤ n → (dsqrt (fun m => (stern m : ℚ)) n).den = a n := by
  sorry

end OMA.S_oeis_a317932
