import Mathlib

/-!
# OEIS A225114: skew partitions of n with no empty rows and columns

Source: https://oeis.org/A225114
Credit: Sudharsan Rajendiran

A225114(n), `n ≥ 0`, is the number of skew partitions of `n` whose diagrams have no empty rows and
columns. A skew partition of size `n` is a pair `[p1, p2]` of partitions with `p2` contained in `p1`
and `|p1| - |p2| = n`; its diagram consists of the cells of `p1` not in `p2`. Mikhail Kurkov
conjectured (Sep 2024) the g.f.
`1/(2 - 1/(1 - x/(1 - x/(1 - x^2/(1 - x^2/(1 - x^3/(1 - x^3/(1 - ...))))))))`,
the `k`-th partial numerator (`k ≥ 1`) being `x^ceil(k/2)`.

Conventions: since every row of the outer partition contains a cell of the diagram, the outer
partition has at most `n` parts, and since every column up to its largest part contains a cell, its
parts are at most `n`. So both partitions are encoded as nonincreasing `f, g : Fin n → ℕ` with
values in `0..n` (padded with zeros), `g ≤ f`, `∑ (f i - g i) = n`; row `i` of `f` (if `f i > 0`)
is nonempty iff `g i < f i`, and column `j ≥ 1` (if some `f i ≥ j`) is nonempty iff some `i` has
`g i < j ≤ f i`. The continued fraction is stated coefficientwise: `cf m k` is the depth-`m`
truncation `1 - x^ceil(k/2)/(1 - x^ceil((k+1)/2)/(...(1)))` and `G N = 1/(2 - 1/cf N 1)`. The
truncation at depth `N` agrees with the infinite continued fraction up to `x^(N-1)` (each partial
numerator has order at least 1), so `a(n)` is the coefficient of `x^n` in `G (2n+2)`.
-/

namespace OMA.S_oeis_a225114

/-- The pair `(f, g)` (outer, inner) encodes a skew partition of `n` with no empty rows and
columns. -/
abbrev SkewOK (n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : Prop :=
  (∀ i j : Fin n, i ≤ j → p.1 j ≤ p.1 i) ∧ (∀ i j : Fin n, i ≤ j → p.2 j ≤ p.2 i) ∧
    (∀ i, p.2 i ≤ p.1 i) ∧ ∑ i, (p.1 i - p.2 i) = n ∧ (∀ i, p.2 i < p.1 i ∨ p.1 i = 0) ∧
    ∀ j ∈ Finset.Icc 1 n, (∃ i, j ≤ p.1 i) → ∃ i, p.2 i < j ∧ j ≤ p.1 i

/-- A225114(n): the number of skew partitions of `n` with no empty rows and columns. -/
def a (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1))).filter (SkewOK n) |>.card

/-- Depth-`m` truncation of `1 - x^ceil(k/2)/(1 - x^ceil((k+1)/2)/(1 - ...))`. -/
noncomputable def cf : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | m + 1, k => 1 - PowerSeries.X ^ ((k + 1) / 2) * (cf m (k + 1))⁻¹

/-- Depth-`N` truncation of the conjectured g.f. `1/(2 - 1/(1 - x/(1 - x/(1 - x^2/...))))`. -/
noncomputable def G (N : ℕ) : PowerSeries ℚ := (2 - (cf N 1)⁻¹)⁻¹

theorem main : ∀ n : ℕ, (a n : ℚ) = PowerSeries.coeff n (G (2 * n + 2)) := by
  sorry

end OMA.S_oeis_a225114
