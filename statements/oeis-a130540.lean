import Mathlib

/-!
# A130540: Triangle read by rows T(n,k) in which column k lists the terms of A000203 interspersed with (k-1) zeros, 1 <= k <= n.

Source: https://oeis.org/A130540
Credit: @xor2k

Omar E. Pol (Jan 01 2020), in the comment section of A130540:
  Conjecture 1: the sum of odd-indexed terms in row n equals A327096(n).
  Conjecture 2: the sum of even-indexed terms in row n equals the n-th term of the sequence formed
  by A000004 and A007429 interleaved.
  Conjecture 3: alternating row sums give A288417.

All three conjectures are stated, as one conjunction, for every row n ≥ 1.

Conventions:
* A000203 (offset 1) is sigma, the sum of the divisors: `sigma n`.
* The triangle (offset 1, 1 ≤ k ≤ n): column k lists sigma(1), sigma(2), ... interspersed with k-1
  zeros and starts in row k, that is T(n,k) = sigma(n/k) if k divides n and T(n,k) = 0 otherwise
  (rows 1; 3, 1; 4, 0, 1; 7, 3, 0, 1; ... of the entry). The index of the term T(n,k) in row n is k.
* A327096 (offset 1) is defined by its name, the expansion of
  Sum_{k>=1} sigma(k) * x^k / (1 - x^(2*k)). `gf N` is the finite sum over 1 ≤ k ≤ N, a formal
  power series over ℚ (the inverse is the inverse of power series). The summand with index k is a
  multiple of x^k, so the coefficient of x^n in the infinite sum is the coefficient of x^n in
  `gf N` for any N ≥ n; Conjecture 1 is stated for every N ≥ n, so that no choice of a truncation
  is involved.
* A007429 (offset 1) is defined by its name, the inverse Moebius transform applied twice to the
  natural numbers; the inverse Moebius transform of f is n ↦ Sum_{d | n} f(d).
* A000004 is the zero sequence. The sequence formed by A000004 and A007429 interleaved is
  0, A007429(1), 0, A007429(2), 0, A007429(3), ... with offset 1 (row 1 has no even-indexed term,
  row 2 has the even-indexed sum T(2,2) = 1 = A007429(1)): its n-th term is 0 for odd n and
  A007429(n/2) for even n.
* A288417 (offset 1) is defined by its name, a(n) = Sum_{d | n} A000593(n/d), where A000593(n) is
  the sum of the odd divisors of n (the name of A000593).
* The alternating row sum is T(n,1) - T(n,2) + T(n,3) - ..., stated in ℤ.

Numerical check: a Python copy of the definitions was compared with DATA of the offline entries:
identical for all 105 DATA terms of the triangle A130540 (rows 1 to 14:
1, 3, 1, 4, 0, 1, 7, 3, 0, 1, 6, 0, 0, 0, 1, 12, 4, 3, 0, 0, 1, ...), and for all DATA terms (62, 66, 67, 75, 70 terms) of
A327096 (1, 3, 5, 7, 7, 15, 9, 15, 18, 21, 13, 35, 15, 27, 35, 31, 19, 54, 21, 49, ...),
A007429 (1, 4, 5, 11, 7, 20, 9, 26, 18, 28, 13, 55, 15, 36, 35, 57, 19, 72, 21, 77, ...),
A288417 (1, 2, 5, 3, 7, 10, 9, 4, 18, 14, 13, 15, 15, 18, 35, 5, 19, 36, 21, 21, ...),
A000593 (1, 1, 4, 1, 6, 4, 8, 1, 13, 6, 12, 4, 14, 8, 24, 1, 18, 13, 20, 6, ...) and
A000203 (1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24, 31, 18, 39, 20, 42, ...).
The three conjectures were checked for 1 ≤ n ≤ 400.
-/

namespace OMA.S_oeis_a130540

/-- A000203: sigma(n), the sum of the divisors of n. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- A130540: T(n,k) = sigma(n/k) if k divides n, and 0 otherwise (1 ≤ k ≤ n). -/
def T (n k : ℕ) : ℕ := if k ∣ n then sigma (n / k) else 0

/-- The finite sum Sum_{k=1..N} sigma(k) * x^k / (1 - x^(2*k)) of the generating function of
A327096, as a formal power series over ℚ. -/
noncomputable def gf (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.Icc 1 N,
    (sigma k : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ k * (1 - PowerSeries.X ^ (2 * k))⁻¹)

/-- The inverse Moebius transform of f: n ↦ Sum_{d | n} f(d). -/
def invMoebius (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ d ∈ n.divisors, f d

/-- A007429: inverse Moebius transform applied twice to natural numbers. -/
def A007429 (n : ℕ) : ℕ := invMoebius (invMoebius fun m => m) n

/-- A000593: sum of odd divisors of n. -/
def A000593 (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => Odd d), d

/-- A288417: a(n) = Sum_{d | n} A000593(n/d). -/
def A288417 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, A000593 (n / d)

/-- Pol's Conjectures 1, 2 and 3 for every row n ≥ 1 of the triangle. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ N : ℕ, n ≤ N →
      ((∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k), T n k : ℕ) : ℚ)
        = PowerSeries.coeff n (gf N)) ∧
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Even k), T n k)
        = (if Even n then A007429 (n / 2) else 0) ∧
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (T n k : ℤ)) = (A288417 n : ℤ) := by
  sorry

end OMA.S_oeis_a130540
