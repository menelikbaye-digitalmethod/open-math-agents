import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2

/-!
# Splitting the good-triangle second moment by the range of the parameter `c`

The target bounds `c ^ 2 * ∑ v ∈ T \ B, d(v) ^ 2 < 9 * T.card ^ 5` uniformly over the
coefficient `c`, where `d(v)` counts the good triangles through `v`. The provable
content separates cleanly by the size of `c`:

* For `c ≤ 6` the bound holds for every configuration with `K = 0` and `N = 5`:
  the anchor premise forces `B` nonempty whenever `T \ B` is nonempty, so
  `|T \ B| ≤ |T| - 1`; erasing `v` injects the good triangles at `v` into the
  2-subsets of `(T \ B) \ {v}`, so `d(v) ≤ (r-1)(r-2)/2` and
  `∑ d(v)^2 ≤ (n-1)(n-2)^2(n-3)^2/4`, which multiplied by `36` stays strictly
  below `9 n^5`.
* For `c ≥ 7` no bound of this strength is known: the second moment is bounded by
  `3(n-1)^3 Q` where `Q` is the number of four-point lines, and Melchior's
  inequality only gives `Q ≤ (n(n-1)/2 - 3)/7`, leaving the residual constant at
  `3/14 > 9/49`. This hypothesis isolates that open core (see the team notes).
-/

-- Credit: @theopavlove
namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- The small-coefficient range `c ≤ 6`: the second-moment bound with trivial
witness constants `K = 0`, `N = 5`, for every core bound `C`. -/ 
def H1 : Prop :=
  ∀ c C : ℕ, 0 < c → c ≤ 6 →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        (T \ B).card ≤ B.card ^ 4 →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 < 9 * T.card ^ 5

/-- The large-coefficient range `7 ≤ c`: the isolated open core, where a proof
needs a finitary improvement of the Melchior constant for four-point lines. -/ 
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c → 7 ≤ c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        (T \ B).card ≤ B.card ^ 4 →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 < 9 * T.card ^ 5

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2.H2 := by
  intro hsmall hlarge c C hc
  by_cases hle : c ≤ 6
  · exact hsmall c C hc hle
  · have h7 : 7 ≤ c := by omega
    exact hlarge c C hc h7

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1
