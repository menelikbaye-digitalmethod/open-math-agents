import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2

/-!
# Anchor-free four-point line reduction and two-point anchor-line cap

We reduce `Erdos101.erdos_101.R3.H2.R2.H2` by exploiting the sparse anchor set `B ⊆ T`
(`B.card ^ 2 ≤ C * T.card`) directly rather than peeling `T`. The first step (`H1`)
shows that for sufficiently large `T`, deleting the anchor set `B` produces an
anchor-disjoint configuration `U = T \ B` satisfying:
1. `T.card ≤ 2 * U.card`,
2. at least three-quarters of the target density of four-point lines survive completely
   disjoint from `B`: `3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard`,
3. every anchor join `line[ℝ, a, b]` (`a ≠ b ∈ B`) contains at most two points of `U`, and
4. every point of `U` is the intersection of two distinct anchor lines through four
   pairwise distinct anchors in `B`.

The second step (`H2`) rules out anchor-generated configurations equipped with these
anchor-free invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Anchor deletion and two-point anchor-line cap: for any sufficiently large anchor-generated
configuration `(T, B)` with `|B|^2 ≤ C |T|` and `|T|^2 ≤ s |L_4(T)|`, the anchor-free set
`U = T \ B` retains `|T| ≤ 2 |U|` and `3 |T|^2 ≤ 4 s |L_4(U)|`, every anchor join carries
at most two points of `U`, and every point of `U` lies on two distinct anchor joins spanned
by four pairwise distinct anchors of `B`. -/
def H1 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card ∧
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ∧
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) ∧
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])

/-- Refutation of anchor-generated dense configurations carrying the anchor-free density,
two-point anchor-line cap, and four-distinct-anchor generation on `T \ B`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2.H2 := by
  intro hdel hrefute s C hs
  obtain ⟨N1, hN1⟩ := hdel s C hs
  obtain ⟨N2, hN2⟩ := hrefute s C hs
  refine ⟨max N1 N2, fun T B hNT hcap hBT hBcard hgen hclean => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨hUsize, hUdense, hcap2, h4dist⟩ :=
    hN1 T B ((le_max_left ..).trans hNT) hcap hBT hBcard hgen hlt
  exact hN2 T B ((le_max_right ..).trans hNT) hcap hBT hBcard hgen hclean hlt hUsize hUdense hcap2 h4dist

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2
