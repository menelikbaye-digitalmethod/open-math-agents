import Mathlib

/-!
# OEIS A307743: partial sums of the quasi-logarithm of von Mangoldt's exponential

Source: https://oeis.org/A307743
Credit: @max-otc

Claim: there is a real constant c such that |a(n) - 2*n*(c+1)/c| = O(sqrt n) as n → ∞.
Conventions: offset 1. A064097(1)=0 and A064097(n)=1+A064097(n - n/p) with p the least prime factor of n.
A307742(k)=A064097(A014963(k)), where A014963(k)=p if k is a power of the prime p (k>1), else 1.
a(n) = sum_{k=1..n} A307742(k).
-/

namespace OMA.S_oeis_a307743

/-- A064097: quasi-logarithm, `q 1 = 0`, `q n = 1 + q (n - n / minFac n)`. -/
def q (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0 else 1 + q (n - n / n.minFac)
termination_by n
decreasing_by
  have h1 : n.minFac ≤ n := Nat.minFac_le (by omega)
  have h2 : 0 < n / n.minFac := Nat.div_pos h1 (Nat.minFac_pos n)
  omega

/-- A014963: von Mangoldt's exponential. -/
def lamExp (k : ℕ) : ℕ := if IsPrimePow k then k.minFac else 1

/-- A307742: `q (lamExp k)`. -/
def b (k : ℕ) : ℕ := q (lamExp k)

/-- A307743: partial sums of A307742, offset 1. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, b k

theorem main : ∃ c : ℝ, (fun n : ℕ => |(a n : ℝ) - 2 * (n : ℝ) * (c + 1) / c|)
    =O[Filter.atTop] (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_oeis_a307743
