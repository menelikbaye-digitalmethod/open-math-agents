import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2
import Mathlib

/-!
# Sharp `1 / 3` Star Packing Cutoff, Global Conic Non-Vanishing, and Two-Center Pencil Core (`R20.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R20_H2_R2.H2` (boundedness of positive-minimum-degree five-free
configurations `U ⊆ ℝ²` admitting unique global quadratic interpolation) by proving unconditionally:

1. **Star 3-point packing & sharp `1 / 3 ≤ θ` elimination (`star_three_packing`)**:
   around any `p ∈ U`, distinct four-point lines through `p` carve out pairwise disjoint 3-point
   subsets of `U.erase p`, giving `3 * A.card ≤ U.card - 1`. This settles every `1 / 3 ≤ θ`
   unconditionally with `M = 1`.
2. **Full four-point-line hypergraph bounds (`hypergraph_bounds`)**:
   letting `B` be the finite family of all four-point lines of `U`, double counting yields
   `(θ / 4) * |U|^2 ≤ |B|` and Steiner pair packing yields `12 * |B| ≤ |U| * (|U| - 1)`.
3. **Global conic non-vanishing (`global_conic_nonvanishing`)**:
   applying unique global quadratic interpolation to the zero height `f ≡ 0` proves unconditionally
   that no nonzero bivariate quadratic `Q` (`Q.totalDegree ≤ 2`) vanishes identically on `U`.

This splits the remaining regime `0 < θ < 1 / 3` into:
- `H1`: two-center common-neighbor pencil extraction — from minimum degree `≥ θ * |U|` on `U`,
  extract distinct centers `u, v ∈ U` and a linear-size common-neighbor set `T ⊆ U` (`|T| ≥ ρ * |U|`)
  connecting to `u` and `v` via distinct four-point lines;
- `H2`: boundedness in `0 < θ < 1 / 3` equipped with the full line family `B`, global conic
  non-vanishing, and an explicit two-center linear pencil grid `(u, v, T)`.
-/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Two-center common-neighbor pencil extraction: from minimum four-point-line degree `θ * |U|`
on every point of `U`, extract distinct centers `u, v ∈ U` and a linear-size common-neighbor set
`T ⊆ U` (`ρ * |U| ≤ |T|`) whose elements each lie on distinct four-point lines to `u` and `v`. -/
def H1 : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      (∀ p ∈ U, θ * (U.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard : ℝ)) →
      ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ ∃ T : Finset ℝ², T ⊆ U ∧ ρ * (U.card : ℝ) ≤ (T.card : ℝ) ∧
        ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
          line[ℝ, u, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
          line[ℝ, v, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
          line[ℝ, u, x] ≠ line[ℝ, v, x]

/-- Two-center pencil core in `0 < θ < 1 / 3`, equipped with the finite line family `B`,
Steiner packing `12 * |B| ≤ |U| * (|U| - 1)`, global conic non-vanishing, and linear pencil grid
`(u, v, T)`. -/
def H2 : Prop :=
  ∀ θ ρ : ℝ, 0 < θ → θ < 1 / 3 → 0 < ρ → ∃ M : ℕ,
    ∀ (U T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (u v : ℝ²),
      M ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      (θ / 4) * (U.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      12 * B.card ≤ U.card * (U.card - 1) →
      (∀ p ∈ U, θ * (U.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 →
        (∀ p ∈ U, MvPolynomial.eval (fun i => p i) Q = 0) → Q = 0) →
      u ∈ U → v ∈ U → u ≠ v → T ⊆ U → ρ * (U.card : ℝ) ≤ (T.card : ℝ) →
      (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x]) →
      ¬ (∀ f : ℝ² → ℝ,
        (∀ L ∈ linesWithPointsFor 4 (U : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ U, p ∈ L → f p = MvPolynomial.eval (fun i => p i) Q) →
        ∃! Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ U, f p = MvPolynomial.eval (fun i => p i) Q)

lemma four_lines_finite (U : Finset ℝ²) : (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (U : Set ℝ²) ⊆
      ((U ×ˢ U).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((U ×ˢ U).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

lemma four_points {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (U.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ U := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma star_three_packing {U : Finset ℝ²} {p : ℝ²} (hp : p ∈ U)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    3 * A.card ≤ U.card - 1 := by
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (U.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
    have e1 := line_through (hA L1 hL1).2 (hA L1 hL1).1 (Finset.mem_filter.mp hq1').2 hqp.symm
    have e2 := line_through (hA L2 hL2).2 (hA L2 hL2).1 (Finset.mem_filter.mp hq2').2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (others L).card = 3 := by
    intro L hL
    dsimp [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, (hA L hL).1⟩),
      four_points (hA L hL).2]
  have hsub : A.biUnion others ⊆ U.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqF).1⟩
  calc 3 * A.card
      = ∑ L ∈ A, (others L).card := by
        rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.erase p).card := Finset.card_le_card hsub
    _ = U.card - 1 := Finset.card_erase_of_mem hp

lemma steiner_twelve_bound {U : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    12 * B.card ≤ U.card * (U.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (U.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨h1a, h1b, hab⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨h2a, h2b, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2 hab
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2 hab
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairs L).card = 12 := by
    intro L hL
    dsimp [pairs]
    rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairs ⊆ U.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
  calc 12 * B.card
      = ∑ L ∈ B, (pairs L).card := by
        rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.offDiag.card := Finset.card_le_card hsub
    _ = U.card * (U.card - 1) := by
        rw [Finset.offDiag_card]
        cases U.card with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.mul_succ, Nat.add_sub_cancel]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R2.H2 := by
  intro hpencil hcore θ hθ
  by_cases hθ3 : 1 / 3 ≤ θ
  · refine ⟨1, fun U hU _ hdeg _ => ?_⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    obtain ⟨A, hAcard, hA⟩ := hdeg p hp
    have hpack : 3 * A.card ≤ U.card - 1 := star_three_packing hp hA
    have hpack_r : 3 * (A.card : ℝ) ≤ (U.card : ℝ) - 1 := by
      have : (3 * A.card : ℕ) + 1 ≤ U.card := by omega
      have hcast : ((3 * A.card + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
    nlinarith
  · have hθlt : θ < 1 / 3 := lt_of_not_ge hθ3
    obtain ⟨ρ, hρ, N1, hN1⟩ := hpencil θ hθ
    obtain ⟨M2, hM2⟩ := hcore θ ρ hθ hθlt hρ
    refine ⟨max N1 M2, fun U hU hNC hdeg huniq => ?_⟩
    have hfin := four_lines_finite U
    let B := hfin.toFinset
    have hBiff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
      fun L => hfin.mem_toFinset
    have hBdeg : ∀ p ∈ U, θ * (U.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      obtain ⟨A, hAcard, hA⟩ := hdeg p hp
      have hsub : A ⊆ B.filter (fun L => p ∈ L) := fun L hL =>
        Finset.mem_filter.mpr ⟨(hBiff L).mpr (hA L hL).2, (hA L hL).1⟩
      exact hAcard.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
    have hncard_deg : ∀ p ∈ U, θ * (U.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L}).ncard : ℝ) := by
      intro p hp
      have heq : ((B.filter (fun L => p ∈ L) : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
          {L ∈ linesWithPointsFor 4 (U : Set ℝ²) | p ∈ L} := by
        ext L; simp [hBiff]
      rw [← heq, Set.ncard_coe_finset]
      exact hBdeg p hp
    have hsum_inc : ∑ p ∈ U, (B.filter (fun L => p ∈ L)).card = 4 * B.card := by
      calc ∑ p ∈ U, (B.filter (fun L => p ∈ L)).card
          = ∑ p ∈ U, ∑ L ∈ B, if p ∈ L then 1 else 0 :=
            Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
        _ = ∑ L ∈ B, ∑ p ∈ U, if p ∈ L then 1 else 0 := Finset.sum_comm
        _ = ∑ L ∈ B, (U.filter (fun p => p ∈ L)).card :=
            Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
        _ = ∑ _L ∈ B, 4 := Finset.sum_congr rfl fun L hL => four_points ((hBiff L).mp hL)
        _ = 4 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hBcard : (θ / 4) * (U.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      have hsum_ge : ∑ _p ∈ U, (θ * (U.card : ℝ)) ≤ ∑ p ∈ U, ((B.filter (fun L => p ∈ L)).card : ℝ) :=
        Finset.sum_le_sum hBdeg
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hsum_inc, Nat.cast_mul, Nat.cast_ofNat] at hsum_ge
      nlinarith
    have h12 : 12 * B.card ≤ U.card * (U.card - 1) :=
      steiner_twelve_bound fun L hL => (hBiff L).mp hL
    have hconic : ∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 →
        (∀ p ∈ U, MvPolynomial.eval (fun i => p i) Q = 0) → Q = 0 := by
      intro Q hQdeg hQzero
      have hzero_loc : ∀ L ∈ linesWithPointsFor 4 (U : Set ℝ²), ∃ Q0 : MvPolynomial (Fin 2) ℝ,
          Q0.totalDegree ≤ 2 ∧ ∀ p ∈ U, p ∈ L → (0 : ℝ) = MvPolynomial.eval (fun i => p i) Q0 :=
        fun _ _ => ⟨0, by simp, fun _ _ _ => by simp⟩
      obtain ⟨Q0, _, hQ0_uniq⟩ := huniq (fun _ => 0) hzero_loc
      have h0eq : (0 : MvPolynomial (Fin 2) ℝ) = Q0 :=
        hQ0_uniq 0 ⟨by simp, fun _ _ => by simp⟩
      have hQeq : Q = Q0 :=
        hQ0_uniq Q ⟨hQdeg, fun p hp => (hQzero p hp).symm⟩
      exact hQeq.trans h0eq.symm
    obtain ⟨u, huU, v, hvU, huv, T, hTU, hTcard, hTprop⟩ :=
      hN1 U ((le_max_left _ _).trans hU) hNC hncard_deg
    exact hM2 U T B u v ((le_max_right _ _).trans hU) hNC hBiff hBcard h12 hBdeg hconic
      huU hvU huv hTU hTcard hTprop huniq

end OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1
