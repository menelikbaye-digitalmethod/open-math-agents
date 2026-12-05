import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3.R2 of step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R2.H3

/-!
# Absorption of Vertical and Anchor-Incident Rich Lines (`R2`)

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2.H3` by absorbing all four-point lines
of `T` that either meet `B` or are vertical into an edge-sparse auxiliary graph:

1. `H1` (Exceptional-line triangle absorption): at most `|T|` four-point lines of `T` are
   vertical and at most `|B| * |T|` four-point lines of `T` meet `B`. Adding one chosen
   triangle per exceptional line adds at most `3 * (|T| + |B| * |T|)` edges, which create
   at most `3 * (|T| + |B| * |T|) * |T|` new triangles in `T`. Since `|B|^2 <= C |T|`, this
   is `O(|T|^{5/2}) = o(|T|^3)`.
2. `H2` (Non-vertical `B`-disjoint triangle-cover residual): the remaining open step only asks
   to cover four-point lines of `T` that are non-vertical and completely disjoint from `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R2

open EuclideanGeometry SimpleGraph
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- Exceptional-line absorption: extending a sparse triangle cover from `L_good` to `L_all`
when every line in `L_all \ L_good` is vertical or meets `B` adds at most
`3 * (T.card + B.card * T.card) * T.card` extra triangles. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L_all L_good : Finset (AffineSubspace ℝ ℝ²)),
    B ⊆ T → L_good ⊆ L_all →
    (∀ L ∈ L_all, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ L ∈ L_all \ L_good,
      (∃ b ∈ B, b ∈ L) ∨ (∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)) →
    ∀ (G₁ : SimpleGraph T) (D₁ : Finset (Finset T)),
      (∀ L ∈ L_good, ∃ A ∈ D₁, A ∈ G₁.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) →
      D₁.card ≤ L_good.card →
      ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
        (∀ L ∈ L_all, ∃ A ∈ D, A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
        D.card ≤ L_all.card ∧
        (G.cliqueFinset 3 \ D).card ≤
          (G₁.cliqueFinset 3 \ D₁).card + 3 * (T.card + B.card * T.card) * T.card

/-- Open triangle-cover residual restricted to non-vertical four-point lines of `T` that are
disjoint from `B`. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ s C : ℕ, 0 < s → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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
    ∃ (G : SimpleGraph T) (D : Finset (Finset T)),
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        (∀ b ∈ B, b ∉ L) →
        (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∃ A ∈ D, A ∈ G.cliqueFinset 3 ∧ ∀ p ∈ A, (p : ℝ²) ∈ L) ∧
      D.card ≤ (linesWithPointsFor 4 (T : Set ℝ²) ∩
        {L | (∀ b ∈ B, b ∉ L) ∧ (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)}).ncard ∧
      (((G.cliqueFinset 3 \ D).card : ℝ) < η * (T.card : ℝ)^3)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2.H3 := by
  intro habs hopen h1 h2 s C hs η hη
  obtain ⟨N2, hN2⟩ := hopen h1 h2 s C hs (η / 2) (by linarith)
  refine ⟨max N2 (Nat.ceil (144 * ((C : ℝ) + 1) / η ^ 2 + 12 / η) + 1), ?_⟩
  intro T B hTN hnc hBT hBC hgen hclean
  have hTN2 : N2 ≤ T.card := le_trans (le_max_left _ _) hTN
  have hTbig : 144 * ((C : ℝ) + 1) / η ^ 2 + 12 / η < (T.card : ℝ) := by
    have hceil : (Nat.ceil (144 * ((C : ℝ) + 1) / η ^ 2 + 12 / η) : ℝ) + 1 ≤ (T.card : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hTN
    have hle := Nat.le_ceil (144 * ((C : ℝ) + 1) / η ^ 2 + 12 / η)
    linarith
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    have hnn : 0 ≤ 144 * ((C : ℝ) + 1) / η ^ 2 + 12 / η := by positivity
    linarith
  obtain ⟨G₁, D₁, hD₁cov, hD₁card, hD₁tri⟩ := hN2 T B hTN2 hnc hBT hBC hgen hclean
  let L_all : Finset (AffineSubspace ℝ ℝ²) :=
    (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T).toFinset
  let L_good : Finset (AffineSubspace ℝ ℝ²) :=
    L_all.filter (fun L =>
      (∀ b ∈ B, b ∉ L) ∧ (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0))
  have hLall_mem : ∀ L ∈ L_all, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    intro L hL
    exact (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T).mem_toFinset.mp hL
  have hLgood_coe :
      (L_good : Set (AffineSubspace ℝ ℝ²)) =
        linesWithPointsFor 4 (T : Set ℝ²) ∩
          {L | (∀ b ∈ B, b ∉ L) ∧ (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0)} := by
    ext L
    simp [L_good, L_all, Set.Finite.mem_toFinset]
    tauto
  have hD₁card' : D₁.card ≤ L_good.card := by
    simpa [← Set.ncard_coe_finset, hLgood_coe] using hD₁card
  have hLexc :
      ∀ L ∈ L_all \ L_good,
        (∃ b ∈ B, b ∈ L) ∨ (∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) := by
    intro L hL
    obtain ⟨hLa, hLng⟩ := Finset.mem_sdiff.mp hL
    simp only [L_good, Finset.mem_filter, hLa, true_and, not_and, not_forall, not_not] at hLng
    by_cases hb : ∃ b ∈ B, b ∈ L
    · exact Or.inl hb
    · right
      push Not at hb
      obtain ⟨p, hp, q, hq, hpL, hqL, hpq, hp0⟩ := hLng hb
      exact ⟨p, hp, q, hq, hpL, hqL, hpq, hp0⟩
  obtain ⟨G, D, hGcov, hDcard, hGtri⟩ :=
    habs T B L_all L_good hBT (Finset.filter_subset _ _) hLall_mem hLexc G₁ D₁
      (fun L hL => by
        obtain ⟨hLa, hB, hnv⟩ := Finset.mem_filter.mp hL
        exact hD₁cov L (hLall_mem L hLa) hB hnv)
      hD₁card'
  refine ⟨G, D, ?_, ?_, ?_⟩
  · intro L hL
    exact hGcov L ((OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T).mem_toFinset.mpr hL)
  · rwa [Set.ncard_eq_toFinset_card _ (OMA.R_Erdos101_erdos_101_R3_H2_R2.four_finite T)]
  · have hcast :
        ((G.cliqueFinset 3 \ D).card : ℝ) ≤
          ((G₁.cliqueFinset 3 \ D₁).card : ℝ) +
            3 * ((T.card : ℝ) + (B.card : ℝ) * (T.card : ℝ)) * (T.card : ℝ) := by
      exact_mod_cast hGtri
    have h12 : 12 < η * (T.card : ℝ) := by
      have hdiv : 12 / η < (T.card : ℝ) := by
        have : 0 ≤ 144 * ((C : ℝ) + 1) / η ^ 2 := by positivity
        linarith
      linarith [(div_lt_iff₀ hη).mp hdiv]
    have hterm1 : 3 * (T.card : ℝ) ^ 2 < (η / 4) * (T.card : ℝ) ^ 3 := by nlinarith
    have h144 : 144 * ((C : ℝ) + 1) < η ^ 2 * (T.card : ℝ) := by
      have hdiv : 144 * ((C : ℝ) + 1) / η ^ 2 < (T.card : ℝ) := by
        have : 0 ≤ 12 / η := by positivity
        linarith
      linarith [(div_lt_iff₀ (sq_pos_of_pos hη)).mp hdiv]
    have hBC_r : (B.card : ℝ) ^ 2 ≤ (C : ℝ) * (T.card : ℝ) := by exact_mod_cast hBC
    have hBsq : (12 * (B.card : ℝ)) ^ 2 < (η * (T.card : ℝ)) ^ 2 := by nlinarith
    have hBlin : 12 * (B.card : ℝ) < η * (T.card : ℝ) := by
      have hBnn : 0 ≤ 12 * (B.card : ℝ) := by positivity
      have hTnn : 0 ≤ η * (T.card : ℝ) := by positivity
      nlinarith
    have hterm2 : 3 * (B.card : ℝ) * (T.card : ℝ) ^ 2 < (η / 4) * (T.card : ℝ) ^ 3 := by nlinarith
    linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R2
