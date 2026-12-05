import Mathlib

/-!
# A301674: Coordination sequence for node of type V1 in "krs" 2-D tiling (or net).

Source: https://oeis.org/A301674
Credit: @ivillar

Status: false as stated (counterexample n = 1: the left side is 9*a(1) = 36, the right side is
54), kept as the target of a disproof.

Conjecture (R. J. Mathar, Apr 01 2018), in the formula section of A301674:
Equivalent conjecture: 9*a(n) = 40*n -18*(-1)^n -6*(-1)^n*A076118(n+1) +6*A049347(n)
-4*A049347(n-1).

A301674 (offset 0, N. J. A. Sloane, Mar 25 2018): data 1, 4, 8, 14, 16, 26, 22, 34, 36, 38, 44,
54, 46, ...

Formula section of the entry: G.f. = -(2*x^8-x^7-5*x^6-18*x^5-20*x^4-20*x^3-12*x^2-5*x-1)/
((x+1)*(x-1)^2*(x^2+x+1)^2); the entry notes that the linear recurrence and the g.f. are
confirmed by the Shutov-Maleev link (Ray Chandler, Aug 31 2023). The program of the entry
(Paolo Xausa) is LinearRecurrence[{-1,0,2,2,0,-1,-1},{1,4,8,14,16,26,22,34,36},100].

A049347 (offset 0): period 3: repeat [1, -1, 0].
A076118 (offset 0): a(n) = Sum_{k=n/2..n} k * (-1)^(n-k) * C(k,n-k).

Formalization notes:
* a(n) is defined by the confirmed linear recurrence, the one of the denominator of the g.f.:
  a(0..8) = 1, 4, 8, 14, 16, 26, 22, 34, 36 and a(n) = -a(n-1) + 2*a(n-3) + 2*a(n-4) - a(n-6)
  - a(n-7) for n ≥ 9. This reproduces the 57 terms of the data (n = 0..56).
* A049347(n) = 1, -1, 0 according as n ≡ 0, 1, 2 (mod 3). A076118(n) is the sum over k = 0..n
  (the terms with k < n/2 vanish, since then C(k, n-k) = 0).
* No range is given; the identity is stated in `ℤ` for every n ≥ 1, the values of n for which
  A049347(n-1) is defined (offset 0). On the data it holds for every listed n ≥ 2 and fails at
  n = 1: 9*a(1) = 36, while the right side is 40 + 18 + 6*1 + 6*(-1) - 4*1 = 54.
-/

namespace OMA.S_oeis_a301674

/-- A301674(n), by the confirmed linear recurrence. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 14
  | 4 => 16
  | 5 => 26
  | 6 => 22
  | 7 => 34
  | 8 => 36
  | n + 9 => -a (n + 8) + 2 * a (n + 6) + 2 * a (n + 5) - a (n + 3) - a (n + 2)

/-- A049347(n): period 3, repeat [1, -1, 0]. -/
def A049347 (n : ℕ) : ℤ := if n % 3 = 0 then 1 else if n % 3 = 1 then -1 else 0

/-- A076118(n) = Sum_{k=n/2..n} k * (-1)^(n-k) * C(k, n-k). -/
def A076118 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℤ) * (-1) ^ (n - k) * (Nat.choose k (n - k) : ℤ)

/-- Mathar's identity, as printed (no range given): for every n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    9 * a n = 40 * (n : ℤ) - 18 * (-1) ^ n - 6 * (-1) ^ n * A076118 (n + 1) + 6 * A049347 n -
      4 * A049347 (n - 1) := by
  sorry

end OMA.S_oeis_a301674
