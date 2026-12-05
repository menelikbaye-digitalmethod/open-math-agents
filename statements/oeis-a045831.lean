import Mathlib

/-!
# OEIS A045831: 4-core partitions and the sodalite theta series

Source: https://oeis.org/A045831
Credit: @JensFred

Hirschhorn and Sellers, *Some Amazing Facts about 4-Cores*, pp. 2–3,
give the 4-core count as the number of ordered triples of nonnegative
triangular indices with weights 1, 2, 2.
https://www.d.umn.edu/~jsellers/p6.pdf

For the geometric side, Lunnon's *Sodalite Network*, equation (2), gives
the vertices in integer coordinates. The theta series is taken about
the cell center (0,0,0). The unnormalized coefficient at degree 5 is
24, whereas the sequence has a(0) = 1. We read the source's equality
as normalizing the vertex count by 24, as forced by this leading term.
We state the equality after multiplying out the normalization.
https://arxiv.org/abs/1502.03326
-/

namespace OMA.S_oeis_a045831

def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The 4-core count, using its independently established triangular representation. -/
noncomputable def a (n : ℕ) : ℕ :=
  {p : ℕ × ℕ × ℕ |
    triangular p.1 + 2 * triangular p.2.1 + 2 * triangular p.2.2 = n}.ncard

/-- Neither sum nor difference of two vertex coordinates vanishes modulo 4. -/
def pairAllowed (x y : ℤ) : Prop := (x + y) % 4 ≠ 0 ∧ (x - y) % 4 ≠ 0

/-- Lunnon's integer coordinate criterion for the sodalite net. -/
def sodaliteVertex (p : ℤ × ℤ × ℤ) : Prop :=
  pairAllowed p.1 p.2.1 ∧ pairAllowed p.2.1 p.2.2 ∧ pairAllowed p.2.2 p.1

/-- Coefficient of the unnormalized vertex theta series at squared distance k. -/
noncomputable def thetaCoefficient (k : ℕ) : ℕ :=
  {p : ℤ × ℤ × ℤ | sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)}.ncard

/-- The degree-5 shift and all coefficients of the normalized theta series. -/
theorem main : ∀ k : ℕ, thetaCoefficient k =
    if k % 8 = 5 then 24 * a ((k - 5) / 8) else 0 := by
  sorry

end OMA.S_oeis_a045831
