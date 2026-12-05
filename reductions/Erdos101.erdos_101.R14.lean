import FormalConjectures.ErdosProblems.«101»

/-!
# Erdős 101 through 4-cycle supersaturation of four-point lines (`R14`)

A *nondegenerate 4-cycle of four-point lines* in a finite point set `S ⊆ ℝ²` is an ordered
4-tuple `(a, b, c, d)` of four pairwise distinct points of `S` such that all four cyclic sides
`ab`, `bc`, `cd`, `da` belong to `linesWithPointsFor 4 S` and no two consecutive sides coincide.

We split `Erdos101.erdos_101` into:
1. `H1` (Kővári–Sós–Turán / double Cauchy–Schwarz supersaturation): if `S` has at least
   `δ |S|²` four-point lines, then `S` contains at least `c(δ) |S|⁴` nondegenerate 4-cycles of
   four-point lines. (Proof: the collinearity graph of 4-point lines has `6 |L_4(S)| ≥ 6 δ |S|²`
   edges; two applications of Cauchy–Schwarz force `Ω(δ⁴ |S|⁴)` 4-cycles, while degenerate
   tuples with consecutive sides collinear contribute at most `O(|S|³)`.)
2. `H2` (open core at positive 4-uniform density): with no five points collinear, the number of
   nondegenerate 4-cycles of four-point lines is `o(|S|⁴)`.

`H2` follows directly from `Erdos101.erdos_101`, since every nondegenerate 4-cycle determines
two four-point lines `ab` and `cd` with at most `12 * 12 = 144` tuples per pair of lines,
giving at most `144 * |L_4(S)|² = o(|S|⁴)` tuples.
-/

namespace OMA.R_Erdos101_erdos_101_R14

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Double Cauchy–Schwarz supersaturation: quadratically many four-point lines force `Ω(|S|⁴)`
nondegenerate 4-cycles of four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
        line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
        line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ)

/-- Open core: with no five collinear points, the nondegenerate 4-cycles of four-point lines
have vanishing density `o(|S|⁴)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
      line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
      line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ) < c * (S.card : ℝ) ^ 4

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro count sparse
  apply IsLittleO.of_bound
  intro ε ep
  obtain ⟨c, cpos, N, hcount⟩ := count ε ep
  obtain ⟨M, hsparse⟩ := sparse c cpos
  filter_upwards [eventually_ge_atTop (max N M)] with n large
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨U, uc, finite, cap, rfl⟩
    have eq : ((finite.toFinset : Finset ℝ²) : Set ℝ²) = U := finite.coe_toFinset
    have sc : finite.toFinset.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
    apply Nat.le_floor
    by_contra hlt
    have dense : ε * (n : ℝ) ^ 2 < ((linesWithPointsFor 4 U).ncard : ℝ) := lt_of_not_ge hlt
    have h1 := hcount finite.toFinset (sc ▸ (le_max_left ..).trans large)
      (by rw [eq, sc]; exact dense.le)
    have h2 := hsparse finite.toFinset (sc ▸ (le_max_right ..).trans large)
      (by rw [eq]; exact cap)
    exact absurd h1 (not_le.mpr h2)
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R14
