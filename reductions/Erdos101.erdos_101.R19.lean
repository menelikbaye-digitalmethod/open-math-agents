import FormalConjectures.ErdosProblems.«101»

-- Reduction Erdos101.erdos_101.R19 of Erdős Problem 101
-- Credit: @Hankyone

/-!
# Erdős 101 through triangle removal: count triangles whose three sides are four-point lines

Call a triple `{x, y, z}` of points of `S` a *rich triangle* when it is not collinear and each of
the three lines `xy`, `yz`, `zx` contains exactly four points of `S`.

* `H1` (a lemma, by the triangle removal lemma): four-point lines are supersaturated. If `S` has at
  least `δ |S|²` four-point lines, then it has at least `c(δ) |S|³` rich triangles. Join two points
  of `S` when they lie on a common four-point line. Two distinct four-point lines share at most one
  point, so the lines give `δ |S|²` edge-disjoint triangles and the graph is `δ`-far from
  triangle-free. Triangle removal then gives `c |S|³` triangles, and at most four of them per line
  are collinear, which is `O(|S|²)` in total. No hypothesis on five collinear points is needed.
* `H2` (the remaining core): in a large set with no five collinear points the rich triangles are a
  vanishing fraction of all triples.

The gain over the problem itself. The target bounds a family of lines that is sparse as a
hypergraph (at most `|S|²` quadruples among `|S|⁴`), where no density argument applies. `H2` asks
the same question at positive density: a counterexample is a 3-uniform hypergraph of rich
triangles with `c |S|³` edges on the points of `S`, so that every dense-hypergraph tool applies to
it (for instance it contains complete tripartite pieces of any fixed size: three groups of `t`
points with all `3 t²` connecting lines four-point lines). `H2` follows from the problem at once,
since a rich triangle is a four-point line together with one more point; so nothing is lost.
-/

namespace OMA.R_Erdos101_erdos_101_R19

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Supersaturation: quadratically many four-point lines force cubically many triangles all of
whose sides are four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 3 ≤ (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)

/-- The core at positive density: with no five points on a line, the triangles all of whose sides
are four-point lines are `o(|S|³)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) <
      c * (S.card : ℝ) ^ 3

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
    by_contra! dense
    have h1 := hcount finite.toFinset (sc ▸ (le_max_left ..).trans large)
      (by rw [eq, sc]; exact dense.le)
    have h2 := hsparse finite.toFinset (sc ▸ (le_max_right ..).trans large)
      (by rw [eq]; exact cap)
    exact absurd h1 (not_le.mpr h2)
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R19

