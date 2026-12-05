/-
OEIS A229046:
G.f.: Sum_{n>=0} n! * x^n * (1+x)^n / Product_{k=1..n} (1 + k*x).
Offset: 0,3.
Data: 1, 1, 2, 4, 10, 28, 88, 304, 1144, 4648, 20248, 94024, 463144, 2409928, ...

Conjectures:
1. (Martinez and Savage, 2.13; Eric M. Schmidt, Jul 17 2017):
   Conjecturally, a(n) is the number of sequences (e(1), ..., e(n)), 0 <= e(i) < i,
   such that there is no triple i < j < k with e(i) = e(k).
2. (Peter Bala, Jul 09 2014):
   An alternative form of the o.g.f. appears to be the formal series
   A(x) = 1/(1 + x) * Sum_{n >= 0} 1/(1 - (n+1)*x) * (x/(1 + x))^n.
-/

import Mathlib

namespace OMA.S_oeis_a229046

/-- The `m`-th summand `m! * x^m * (1+x)^m / ∏_{k=1..m} (1 + k*x)` of the defining g.f. of A229046. -/
noncomputable def termGF (m : ℕ) : PowerSeries ℚ :=
  ((m.factorial : ℚ) • (PowerSeries.X ^ m * (1 + PowerSeries.X) ^ m)) *
    (∏ k ∈ Finset.Icc 1 m, (1 + (k : ℚ) • PowerSeries.X : PowerSeries ℚ))⁻¹

/-- OEIS A229046: `[x^n]` of `∑_{m≥0} m! * x^m * (1+x)^m / ∏_{k=1..m} (1 + k*x)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (termGF m)

/-- The `m`-th summand of Peter Bala's conjectural alternative o.g.f. for A229046:
`1/(1+x) * 1/(1 - (m+1)*x) * (x/(1+x))^m`. -/
noncomputable def balaTermGF (m : ℕ) : PowerSeries ℚ :=
  (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ *
    (1 - ((m + 1 : ℕ) : ℚ) • PowerSeries.X : PowerSeries ℚ)⁻¹ *
    (PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ m

/-- `[x^n]` of Peter Bala's conjectural alternative o.g.f. for A229046. -/
noncomputable def aBala (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (balaTermGF m)

/-- Inversion sequences `(e(0), ..., e(n-1))` with `0 ≤ e(i) ≤ i` (equivalently `0 ≤ e(i+1) < i+1`)
such that there is no triple `i < j < k` with `e(i) = e(k)`. -/
def isAvoidingInvSeq (n : ℕ) (e : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, (e i).val ≤ i.val) ∧
  (∀ i j k : Fin n, i < j → j < k → e i ≠ e k)

instance (n : ℕ) : DecidablePred (isAvoidingInvSeq n) := by
  intro e
  unfold isAvoidingInvSeq
  infer_instance

/-- The number of inversion sequences of length `n` avoiding `i < j < k` with `e(i) = e(k)`. -/
def avoidingInvSeqCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (isAvoidingInvSeq n)).card

/-- Both conjectures for OEIS A229046:
1. `a(n)` equals the count of inversion sequences `(e(1), ..., e(n))` with `0 ≤ e(i) < i`
   and no triple `i < j < k` with `e(i) = e(k)` (Martinez & Savage, 2.13).
2. `a(n)` equals the `n`-th coefficient of Peter Bala's alternative o.g.f. -/
theorem main :
    (∀ n : ℕ, a n = (avoidingInvSeqCount n : ℚ)) ∧
    (∀ n : ℕ, a n = aBala n) := by
  sorry

end OMA.S_oeis_a229046
