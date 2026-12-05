import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3

/-!
# Focal-triangle three-web to four-web hub extraction reduction

We reduce `Erdos101.erdos_101.R1.H1.R3.H2` by upgrading the focal-triangle three-web
`(q1, q2, q3)` on `W` into a regularized four-web `(q1, q2, q3, q4)` on a linear-density
subset `W4 ⊆ W`:
- `H1`: each point `p ∈ W` has at least `3 * η * |S|` collinear four-point-line neighbors in `S`.
- `H2`: bipartite double counting over `W × (S \ {q1, q2, q3})` extracts a fourth focal hub
  `q4 ∈ S \ {q1, q2, q3}` joined by four-point lines of `S` to a linear-density subset `W4 ⊆ W`.
- `H3`: the fourth focal pencil `P4` from `q4` through `W4` satisfies the three-point ray cap
  and two-sided linear pinching `|W4| ≤ 3 * |P4| ≤ |S| - 1`.
- `H4`: bounded-degree algebraic curve capture on a regularized four-web `(q1, q2, q3, q4)`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Every point of `W` with a linear star of four-point lines has at least `3 * η * |S|`
collinear four-point-line neighbors in `S`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S W : Finset ℝ², W ⊆ S →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ p ∈ W, 3 * η * (S.card : ℝ) ≤
      ((S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)

/-- Fourth focal hub extraction by bipartite averaging: some `q4 ∈ S \ {q1, q2, q3}` sees
linearly many points of `W` along four-point lines of `S`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S W : Finset ℝ², 1 ≤ W.card → W ⊆ S →
    ∀ q1 q2 q3 : ℝ², q1 ∉ W → q2 ∉ W → q3 ∉ W →
      (∀ p ∈ W, 3 * η * (S.card : ℝ) ≤
        ((S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)) →
      ∃ q4 : ℝ², q4 ∈ S ∧ q4 ≠ q1 ∧ q4 ≠ q2 ∧ q4 ≠ q3 ∧
        (3 * η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤
          ((W.filter (fun p => p ≠ q4 ∧ line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) *
            (S.card : ℝ)

/-- Fourth-pencil regularization: ray capacity at most three and two-sided linear pinching
`|W4| ≤ 3 * |P4| ≤ |S| - 1`. -/
def H3 : Prop :=
  ∀ S W4 : Finset ℝ², W4 ⊆ S → ∀ q4 : ℝ², q4 ∈ S → q4 ∉ W4 →
    (∀ p ∈ W4, line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    let P4 := W4.image (fun p => line[ℝ, q4, p])
    (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3) ∧
    W4.card ≤ 3 * P4.card ∧ 3 * P4.card ≤ S.card - 1

/-- Bounded-degree algebraic curve capture on a regularized four-web `(q1, q2, q3, q4)`. -/
def H4 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W4 : Finset ℝ², N ≤ S.card → W4 ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W4.card →
      ∀ q1 q2 q3 q4 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → q4 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        q4 ≠ q1 → q4 ≠ q2 → q4 ≠ q3 → q4 ∉ W4 →
        (∀ p ∈ W4, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W4, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P4 := W4.image (fun p => line[ℝ, q4, p])
        (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3) →
        W4.card ≤ 3 * P4.card → 3 * P4.card ≤ S.card - 1 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W4.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4 η hη
  let η4 : ℝ := min (η * η) η
  have hη4 : 0 < η4 := lt_min (mul_pos hη hη) hη
  obtain ⟨d, c, hc, N4, hcap⟩ := h4 η4 hη4
  refine ⟨d, c, hc, max N4 (Nat.ceil (2 / η) + 1), ?_⟩
  intro S W hN hWS hS hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
  dsimp only
  intro _ _ _ _ _ _ _ _ _
  have hSbig : (2 / η : ℝ) ≤ (S.card : ℝ) := by
    have h1' : Nat.ceil (2 / η) ≤ S.card :=
      (Nat.le_succ _).trans ((le_max_right N4 _).trans hN)
    exact (Nat.le_ceil (2 / η)).trans (by exact_mod_cast h1')
  have hηS : 2 ≤ η * (S.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hSbig hη.le
    rw [mul_div_cancel₀ 2 hη.ne'] at hmul
    exact hmul
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by nlinarith
  have hW1 : 1 ≤ W.card := by
    by_contra h0
    have hW0 : W.card = 0 := by omega
    rw [hW0] at hW
    simp at hW
    linarith
  have hq1W : q1 ∉ W := fun h =>
    (OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_vertex_ne_of_not_mem_side
      (hweb q1 h).1 (hweb q1 h).2.1 (hweb q1 h).2.2.1).1 rfl
  have hq2W : q2 ∉ W := fun h =>
    (OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_vertex_ne_of_not_mem_side
      (hweb q2 h).1 (hweb q2 h).2.1 (hweb q2 h).2.2.1).2.1 rfl
  have hq3W : q3 ∉ W := fun h =>
    (OMA.R_Erdos101_erdos_101_R1_H1_R3.focal_vertex_ne_of_not_mem_side
      (hweb q3 h).1 (hweb q3 h).2.1 (hweb q3 h).2.2.1).2.2 rfl
  have hnb := h1 η hη S W hWS hstars
  obtain ⟨q4, hq4S, hq41, hq42, hq43, hrich⟩ :=
    h2 η hη S W hW1 hWS q1 q2 q3 hq1W hq2W hq3W hnb
  let W4 := W.filter (fun p => p ≠ q4 ∧ line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hW4W : W4 ⊆ W := Finset.filter_subset _ W
  have hW4S : W4 ⊆ S := hW4W.trans hWS
  have hq4W4 : q4 ∉ W4 := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hW4card : η4 * (S.card : ℝ) ≤ (W4.card : ℝ) := by
    have hη4_le : η4 ≤ η * η := min_le_left _ _
    have h1' : η * (S.card : ℝ) * (W.card : ℝ) ≤ (W4.card : ℝ) * (S.card : ℝ) := by
      have h3 : η * (S.card : ℝ) ≤ 3 * η * (S.card : ℝ) - 3 := by linarith
      have hWnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_right h3 hWnn).trans hrich
    have h2' : η * (W.card : ℝ) ≤ (W4.card : ℝ) := by nlinarith only [h1', hSpos]
    have h3' : η * η * (S.card : ℝ) ≤ (W4.card : ℝ) := by
      calc η * η * (S.card : ℝ) = η * (η * (S.card : ℝ)) := by ring
        _ ≤ η * (W.card : ℝ) := mul_le_mul_of_nonneg_left hW hη.le
        _ ≤ (W4.card : ℝ) := h2'
    exact (mul_le_mul_of_nonneg_right hη4_le hSpos.le).trans h3'
  have hfour4 : ∀ p ∈ W4, line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun p hp => (Finset.mem_filter.mp hp).2.2
  obtain ⟨hcap4, hlow4, hup4⟩ := h3 S W4 hW4S q4 hq4S hq4W4 hfour4
  have hW4web : ∀ p ∈ W4, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
      line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    have hpW := hW4W hp
    exact ⟨(hweb p hpW).1, (hweb p hpW).2.1, (hweb p hpW).2.2.1, (hweb p hpW).2.2.2.1,
      (hweb p hpW).2.2.2.2.1, (hweb p hpW).2.2.2.2.2, hfour4 p hp⟩
  have hW4stars : ∀ p ∈ W4, ∃ A : Finset (AffineSubspace ℝ ℝ²), η4 * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    obtain ⟨A, hAcard, hA⟩ := hstars p (hW4W hp)
    exact ⟨A, (mul_le_mul_of_nonneg_right (min_le_right _ _) hSpos.le).trans hAcard, hA⟩
  obtain ⟨F, hF, hdeg, hroots⟩ := hcap S W4 ((le_max_left N4 _).trans hN) hW4S hS hW4card
    q1 q2 q3 q4 hq1 hq2 hq3 hq4S hnc hq41 hq42 hq43 hq4W4 hW4web hW4stars hcap4 hlow4 hup4
  refine ⟨F, hF, hdeg, hroots.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hW4W)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3
