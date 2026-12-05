import Mathlib

/-!
# A198632: Triangle version of the array of the number of closed paths of even length on the graph P_n (n vertices, n-1 edges).

Source: https://oeis.org/A198632
Credit: @xor2k

L. Edson Jeffery (Nov 23 2013), in the formula section of A198632:
  Conjecture: For the array w(n,2*k) in the example below, w(2*q,2*k)/2 = A185095(q,k),
  q >= 1, k >= 0.

Conventions:
* As in the comments of A198632, w(n,l) = trace(J_n^l) is the total number of closed walks of
  length l on the path graph P_n, where J_n is the adjacency matrix of P_n. Here P_n is Mathlib's
  `SimpleGraph.pathGraph n` on `Fin n` (i adjacent to i+1) and J_n its adjacency matrix over ℤ.
* A185095 is defined by its own name: the rectangular array whose row q (q = 1, 2, ...) has
  generating function F_q(x) = N_q(x)/D_q(x), with
  N_q(x) = sum_{r=0..q-1} (q-r)*(-1)^r*binomial(2*q-r,r)*x^r and
  D_q(x) = sum_{s=0..q} (-1)^s*binomial(2*q-s,s)*x^s; the column index n starts at 0.
  A185095(q,k) is taken as the coefficient of x^k of N_q * D_q^(-1) in the ring of formal power
  series over ℚ (D_q has constant term 1, so it is invertible). Review flag: the entry gives the
  array only through this g.f., so the g.f. coefficient extraction is the definition used.
* The claim is stated in ℚ as w(2q,2k)/2 = A185095(q,k) for all q ≥ 1 and k ≥ 0.

Numerical check: a Python copy of these definitions reproduces all 91 terms of the DATA of A198632
(triangle a(k,n) = w(n,2*(k-n+1)), 1 <= n <= k+1, first terms 1, 0, 2, 0, 2, 3, 0, 2, 4, 4, 0, 2, 8,
6, 5, 0, 2, 16, 14, 8) and all 66 terms of the DATA of A185095 (read by antidiagonals, first terms
1, 2, 1, 3, 3, 1, 4, 5, 7, 1, 5, 7, 13, 18, 1, 6, 9, 19, 38, 47); the claim holds for q <= 8, k <= 13.
-/

namespace OMA.S_oeis_a198632

/-- The adjacency matrix J_n of the path graph P_n. -/
noncomputable def J (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := by
  classical exact (SimpleGraph.pathGraph n).adjMatrix ℤ

/-- w(n,l): the number of closed walks of length l on P_n, the trace of J_n^l. -/
noncomputable def w (n l : ℕ) : ℤ := Matrix.trace (J n ^ l)

/-- The numerator N_q of the g.f. of row q of A185095. -/
noncomputable def N (q : ℕ) : PowerSeries ℚ :=
  ∑ r ∈ Finset.range q,
    PowerSeries.C (((q : ℚ) - r) * (-1) ^ r * (Nat.choose (2 * q - r) r : ℚ)) * PowerSeries.X ^ r

/-- The denominator D_q of the g.f. of row q of A185095. -/
noncomputable def D (q : ℕ) : PowerSeries ℚ :=
  ∑ s ∈ Finset.range (q + 1),
    PowerSeries.C ((-1) ^ s * (Nat.choose (2 * q - s) s : ℚ)) * PowerSeries.X ^ s

/-- A185095(q,k): the coefficient of x^k in the g.f. N_q/D_q of row q. -/
noncomputable def A185095 (q k : ℕ) : ℚ := PowerSeries.coeff k (N q * (D q)⁻¹)

/-- Jeffery's conjecture: w(2q,2k)/2 = A185095(q,k) for q ≥ 1, k ≥ 0. -/
theorem main : ∀ q k : ℕ, 1 ≤ q → ((w (2 * q) (2 * k) : ℤ) : ℚ) / 2 = A185095 q k := by
  sorry

end OMA.S_oeis_a198632
