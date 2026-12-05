import Mathlib

/-!
# OEIS A273821: 123-avoiding permutations by the longest 132-avoiding run of largest entries

Source: https://oeis.org/A273821
Credit: Sudharsan Rajendiran

A273821 is the triangle (rows `n ≥ 1`, `1 ≤ k ≤ n`) where `T(n,k)` is the number of 123-avoiding
permutations `p` of `[n]` such that `k` is maximal with the property that the `k` largest entries of
`p`, taken in order, avoid 132. The entry conjectures the g.f.
`Sum_{n>=1, 1<=k<=n} T(n,k) x^n y^k = C(x) - 1 + ((1 - y)(1 - xy)(1 - (1 - xy) C(x))) /
((1 - 2xy)(1 - y + xy^2))`, where `C(x)` is the Catalan g.f. We state it in `ℚ[y][[x]]` (power
series in `x` whose coefficients are polynomials in `y`), with the denominator multiplied across:
`(F - (C - 1)) (1 - 2xy)(1 - y + xy^2) = (1 - y)(1 - xy)(1 - (1 - xy) C)`, where `F` has coefficient
`Sum_k T(n,k) y^k` at `x^n` for `n ≥ 1` and `0` at `x^0`. (`ℚ[y][[x]]` is an integral domain, and
this equality is equivalent to the stated one in `ℚ[[x, y]]`.)

Conventions: a permutation of `[n]` is `p : Equiv.Perm (Fin n)` with values `0, ..., n-1`; it avoids
123 if there are no positions `i < j < l` with `p i < p j < p l`. The `k` largest entries are those
with value `≥ n - k`; they avoid 132 in order if there are no positions `i < j < l` among them with
`p i < p l < p j`. `kmax p` is the largest `k ≤ n` with this property (it is `≥ 1` for `n ≥ 1`).
-/

namespace OMA.S_oeis_a273821

/-- `p` avoids the pattern 123. -/
def avoids123 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j l : Fin n, i < j → j < l → ¬ (p i < p j ∧ p j < p l)

instance {n : ℕ} (p : Equiv.Perm (Fin n)) : Decidable (avoids123 p) := by
  unfold avoids123; infer_instance

/-- The `k` largest entries of `p` (values `≥ n - k`), taken in order, avoid 132. -/
def topAvoids132 {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i j l : Fin n, ¬ (i < j ∧ j < l ∧ n - k ≤ (p i : ℕ) ∧ n - k ≤ (p j : ℕ) ∧
    n - k ≤ (p l : ℕ) ∧ p i < p l ∧ p l < p j)

instance {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Decidable (topAvoids132 p k) := by
  unfold topAvoids132; infer_instance

/-- The maximal `k ≤ n` such that the `k` largest entries of `p` avoid 132. -/
def kmax {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k => topAvoids132 p k).sup id

/-- A273821: `T(n, k)`, the number of 123-avoiding permutations `p` of `[n]` with `kmax p = k`. -/
def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun p => avoids123 p ∧ kmax p = k).card

/-- The bivariate g.f. `Sum_{n>=1} Sum_{k=1..n} T(n,k) y^k x^n` in `ℚ[y][[x]]`. -/
noncomputable def F : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else ∑ k ∈ Finset.Icc 1 n, (T n k : Polynomial ℚ) * Polynomial.X ^ k

/-- The Catalan g.f. `C(x) = 1 + x + 2x^2 + 5x^3 + ...` in `ℚ[y][[x]]`. -/
noncomputable def Cat : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ((catalan n : ℕ) : Polynomial ℚ)

theorem main :
    let x : PowerSeries (Polynomial ℚ) := PowerSeries.X
    let y : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X
    (F - (Cat - 1)) * ((1 - 2 * x * y) * (1 - y + x * y ^ 2)) =
      (1 - y) * (1 - x * y) * (1 - (1 - x * y) * Cat) := by
  sorry

end OMA.S_oeis_a273821
