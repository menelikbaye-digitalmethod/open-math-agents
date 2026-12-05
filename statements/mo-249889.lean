import Mathlib

/-!
# Minimizing a binomial tail plus an increasing affine penalty

Sunniel's MathOverflow question 249889 (CC BY-SA 3.0).
https://mathoverflow.net/questions/249889
The comment by user5751924 suggests bounding the objective on an interval.

Write the affine penalty as s e + c with s > 0. The starting index L accommodates
both conventions for the natural numbers and excludes a zero denominator.
Indexing the binomial sum by j = n + e - i uses the symmetry of binomial
coefficients and leaves exactly n + 1 terms.

The exact search tests L through U. A shorter search tests a dyadic grid.
Its best feasible value, after subtracting the constant c, is within a factor
1 + 1/k of optimal. The cardinality counts objective evaluations.
Lean formalization by @astrobiopunk with Codex.
-/

namespace OMA.S_mo_249889

noncomputable def charge (a b p : ℝ) (n e : ℕ) : ℝ :=
  b * (∑ i ∈ Finset.Icc e (n + e),
    ((n + e).choose i : ℝ) * (1 - p) ^ i * p ^ (n + e - i)) / ((e + a) * (e + (n : ℝ)))

noncomputable def cost (a b p s c : ℝ) (n e : ℕ) : ℝ :=
  charge a b p n e + s * e + c

def grid (k d : ℕ) : Finset ℕ :=
  ((Finset.range (d + 1)) ×ˢ (Finset.range (2 * k + 2))).image
    (fun ij => 2 ^ ij.1 * ij.2)

theorem main : ∀ (a b p s c : ℝ) (n L k : ℕ), 0 < a → 0 < b → 0 ≤ p → p ≤ 1 →
    0 < s → 0 < L + n → 0 < k →
    let F := cost a b p s c n
    let U := L + ⌊charge a b p n L / s⌋₊
    let d := Nat.log 2 U + 1
    (∃ m ∈ Finset.Icc L U, ∀ e ≥ L, F m ≤ F e) ∧
    (∀ e > U, F L < F e) ∧
    (grid k d).card ≤ (d + 1) * (2 * k + 2) ∧
    (∃ r ∈ grid k d, L ≤ r ∧ ∀ e ≥ L,
      F r - c ≤ (1 + 1 / (k : ℝ)) * (F e - c)) := by
  sorry

end OMA.S_mo_249889
