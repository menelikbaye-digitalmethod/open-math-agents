import OMAReductions.R_Erdos101_erdos_101_R3

/-!
# Transverse Anchor-Line Removal, Pair-Packing Energy, and Dyadic Bucketing

Reduces `Erdos101.erdos_101.R3.H2` without any coordinate change via pure extremal
incidence inequalities on anchor-generated four-point-line systems `(T, B)`:

1. **Anchor-secant removal (`anchor_secant_card_bound`)**: Every four-point line spanned
   by two distinct anchor points in `B` accounts for at least two ordered distinct pairs
   in `B.offDiag`, and distinct lines have disjoint pair sets. Hence at most
   `B.card * (B.card - 1) / 2 ≤ C * T.card / 2` four-point lines are anchor-secants,
   leaving a dense family `A` of transverse four-point lines (`|T|^2 ≤ 2 * s * |A|`).
2. **Exact anchor transversality & off-anchor richness (`transverse_meets_anchor_le_one`,
   `transverse_off_anchor_ge_three`)**: Every line `L ∈ A` meets every anchor line
   `line[ℝ, a, b]` (`a, b ∈ B`, `a ≠ b`) in at most one point of `T` and contains at
   least three points of `T \ B`.
3. **Exact pair-packing conservation, star cap, and Cauchy-Schwarz hinge energy
   (`pair_packing_cap`, `star_degree_cap`, `sum_deg_eq_four_mul`,
   `cauchy_schwarz_hinge_energy`)**: Unconditionally establishes
   `12 * |A| ≤ |T| * (|T| - 1)`, `3 * deg_A(p) ≤ |T| - 1`,
   `∑ p ∈ T, deg_A(p) = 4 * |A|`, and `16 * |A|^2 ≤ |T| * ∑ p ∈ T, deg_A(p)^2`.

This splits `Erdos101.erdos_101.R3.H2` into:
- `H1`: Dyadic point-degree bucketing on any dense four-point-line family `A`.
- `H2`: Extremal sparsity for anchor-generated systems carrying a dyadic near-regular
  bucket `W ⊆ T` of transverse four-point lines obeying pair-packing conservation,
  hinge-energy lower bounds, off-anchor richness, and exact anchor transversality.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12

open EuclideanGeometry
open scoped Classical Finset

/-- Dyadic point-degree bucketing for dense four-point-line families: any dense family `A`
of four-point lines on `T` admits a dyadic degree scale `D` and a linear-size subset
`W ⊆ T` on which every point has degree in `[D, 2 * D)` and `W` captures a positive
fraction of total incidence weight. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      T.card ^ 2 ≤ 2 * s * A.card →
      ∃ W : Finset ℝ², ∃ D : ℕ,
        W ⊆ T ∧ c * (T.card : ℝ) ≤ (W.card : ℝ) ∧
        c * (T.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ T.card ∧
        c * (T.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ p ∈ W, D ≤ (A.filter (fun L => p ∈ L)).card ∧
          (A.filter (fun L => p ∈ L)).card < 2 * D

/-- Extremal sparsity for transverse anchor-generated configurations with a dyadic
near-regular degree bucket `W ⊆ T`, pair-packing conservation, Cauchy-Schwarz hinge
energy, off-anchor 3-point richness, and exact 1-point anchor-line transversality. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ T B W : Finset ℝ², ∀ D : ℕ, ∀ A : Finset (AffineSubspace ℝ ℝ²),
      N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c1 ∈ B, ∃ d1 ∈ B,
        a ≠ b ∧ c1 ≠ d1 ∧ line[ℝ, a, b] ≠ line[ℝ, c1, d1] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c1, d1]) →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (∀ L ∈ A, 3 ≤ ((T \ B).filter (fun p => p ∈ L)).card) →
      (∀ L ∈ A, ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
        (T.filter (fun p => p ∈ L ∧ p ∈ line[ℝ, a, b])).card ≤ 1) →
      12 * A.card ≤ T.card * (T.card - 1) →
      16 * A.card ^ 2 ≤ T.card * ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card ^ 2 →
      W ⊆ T → c * (T.card : ℝ) ≤ (W.card : ℝ) →
      c * (T.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ T.card →
      c * (T.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ p ∈ W, D ≤ (A.filter (fun L => p ∈ L)).card ∧
        (A.filter (fun L => p ∈ L)).card < 2 * D) →
      2 * s * A.card < T.card ^ 2

lemma four_lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Every anchor-secant four-point line uses at least 2 ordered pairs of `B.offDiag`,
so `2 * |L_B| ≤ |B| * (|B| - 1)`. -/
theorem anchor_secant_card_bound {T B : Finset ℝ²} (hBT : B ⊆ T)
    (L_B : Finset (AffineSubspace ℝ ℝ²))
    (hLB4 : ∀ L ∈ L_B, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hLBsec : ∀ L ∈ L_B, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = line[ℝ, a, b]) :
    2 * L_B.card ≤ B.card * (B.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (B.filter (fun p => p ∈ L)).offDiag
  have hdisj : (L_B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne ((line_through (hLB4 L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq).symm.trans
      (line_through (hLB4 L2 hL2) (Finset.mem_filter.mp hp2).2
        (Finset.mem_filter.mp hq2).2 hpq))
  have hge2 : ∀ L ∈ L_B, 2 ≤ (pairs L).card := by
    intro L hL
    obtain ⟨a, haB, b, hbB, hab, rfl⟩ := hLBsec L hL
    have ha : a ∈ B.filter (fun p => p ∈ line[ℝ, a, b]) :=
      Finset.mem_filter.mpr ⟨haB, left_mem_affineSpan_pair ℝ a b⟩
    have hb : b ∈ B.filter (fun p => p ∈ line[ℝ, a, b]) :=
      Finset.mem_filter.mpr ⟨hbB, right_mem_affineSpan_pair ℝ a b⟩
    have hsub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ⊆ pairs line[ℝ, a, b] := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
      · exact Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩
    have hne_pair : (a, b) ≠ (b, a) := fun h => hab (congrArg Prod.fst h)
    have h2 : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)).card = 2 := Finset.card_pair hne_pair
    have hle := Finset.card_le_card hsub
    omega
  have hsub : L_B.biUnion pairs ⊆ B.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have _ := hBT
  calc
    2 * L_B.card = ∑ _L ∈ L_B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ L ∈ L_B, (pairs L).card := Finset.sum_le_sum hge2
    _ = (L_B.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ B.offDiag.card := Finset.card_le_card hsub
    _ = B.card * B.card - B.card := Finset.offDiag_card (s := B)
    _ = B.card * (B.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Any transverse four-point line (not spanned by two distinct anchors in `B`) meets
every anchor line `line[ℝ, a, b]` (`a, b ∈ B`, `a ≠ b`) in at most one point of `T`. -/
theorem transverse_meets_anchor_le_one {T B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (htrans : ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = line[ℝ, a, b])
    {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    (T.filter (fun p => p ∈ L ∧ p ∈ line[ℝ, a, b])).card ≤ 1 := by
  by_contra hgt
  have hge2 : 1 < (T.filter (fun p => p ∈ L ∧ p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hge2
  obtain ⟨_, hpL, hpM⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hqL, hqM⟩ := Finset.mem_filter.mp hq
  have h1 : line[ℝ, p, q] = L := line_through hL hpL hqL hpq
  have h2 : line[ℝ, p, q] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hpq
  exact htrans ⟨a, ha, b, hb, hab, h1.symm.trans h2⟩

/-- Any transverse four-point line contains at least 3 points outside `B`. -/
theorem transverse_off_anchor_ge_three {T B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (htrans : ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = line[ℝ, a, b]) :
    3 ≤ ((T \ B).filter (fun p => p ∈ L)).card := by
  have hBle1 : ((T ∩ B).filter (fun p => p ∈ L)).card ≤ 1 := by
    by_contra hgt
    have hge2 : 1 < ((T ∩ B).filter (fun p => p ∈ L)).card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hge2
    obtain ⟨hpTB, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqTB, hqL⟩ := Finset.mem_filter.mp hq
    exact htrans ⟨p, (Finset.mem_inter.mp hpTB).2, q, (Finset.mem_inter.mp hqTB).2, hpq,
      (line_through hL hpL hqL hpq).symm⟩
  have hpart : (T.filter (fun p => p ∈ L)) =
      ((T \ B).filter (fun p => p ∈ L)) ∪ ((T ∩ B).filter (fun p => p ∈ L)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj : Disjoint ((T \ B).filter (fun p => p ∈ L)) ((T ∩ B).filter (fun p => p ∈ L)) := by
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp1).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hp2).1).2
  have h4 := four_points hL
  rw [hpart, Finset.card_union_of_disjoint hdisj] at h4
  omega

/-- Exact four-point-line pair-packing conservation: `12 * |A| ≤ |T| * (|T| - 1)`. -/
theorem pair_packing_cap {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    12 * A.card ≤ T.card * (T.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (T.filter (fun p => p ∈ L)).offDiag
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne ((line_through (hA4 L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq).symm.trans
      (line_through (hA4 L2 hL2) (Finset.mem_filter.mp hp2).2
        (Finset.mem_filter.mp hq2).2 hpq))
  have hcard : ∀ L ∈ A, (pairs L).card = 12 := by
    intro L hL
    dsimp only [pairs]
    rw [Finset.offDiag_card, four_points (hA4 L hL)]
  have hsub : A.biUnion pairs ⊆ T.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * A.card = ∑ L ∈ A, (pairs L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.offDiag.card := Finset.card_le_card hsub
    _ = T.card * T.card - T.card := Finset.offDiag_card (s := T)
    _ = T.card * (T.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Exact incidence double-counting: `∑ p ∈ T, deg_A(p) = 4 * |A|`. -/
theorem sum_deg_eq_four_mul {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card = 4 * A.card := by
  calc
    ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card
        = ∑ p ∈ T, ∑ L ∈ A, if p ∈ L then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ = ∑ L ∈ A, ∑ p ∈ T, if p ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ A, (T.filter (fun p => p ∈ L)).card := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.card_filter]
    _ = ∑ _L ∈ A, 4 := Finset.sum_congr rfl fun L hL => four_points (hA4 L hL)
    _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cauchy-Schwarz hinge second-moment inequality:
`16 * |A|^2 ≤ |T| * ∑ p ∈ T, deg_A(p)^2`. -/
theorem cauchy_schwarz_hinge_energy {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    16 * A.card ^ 2 ≤ T.card * ∑ p ∈ T, (A.filter (fun L => p ∈ L)).card ^ 2 := by
  have hcs :
      (∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) * (1 : ℝ)) ^ 2 ≤
        (∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2) *
        (∑ _p ∈ T, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq T
      (fun p => ((A.filter (fun L => p ∈ L)).card : ℝ)) (fun _ => (1 : ℝ))
  have hsum : (∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (A.card : ℝ) := by
    exact_mod_cast sum_deg_eq_four_mul hA4
  have h1 : (∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) * (1 : ℝ)) = 4 * (A.card : ℝ) := by
    simpa only [mul_one] using hsum
  have h2 : (∑ _p ∈ T, (1 : ℝ) ^ 2) = (T.card : ℝ) := by simp
  rw [h1, h2] at hcs
  have hreal : (16 : ℝ) * (A.card : ℝ) ^ 2 ≤
      (T.card : ℝ) * ∑ p ∈ T, ((A.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hreal

/-- Main reduction: dyadic point-degree bucketing (`H1`) and transverse anchor-generated
extremal sparsity (`H2`) imply `OMA.R_Erdos101_erdos_101_R3.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro h1 h2 s C hs
  obtain ⟨c, hc, N1, hbuck⟩ := h1 s hs
  obtain ⟨N2, hsparse⟩ := h2 s C hs c hc
  refine ⟨max (max N1 N2) (s * C + 1), fun T B hTN h5 hBT hBcap hgen => ?_⟩
  by_contra! hdense
  let Lfin := (four_lines_finite T).toFinset
  have hLcard : Lfin.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    exact (four_lines_finite T).coe_toFinset
  have hL4 : ∀ L ∈ Lfin, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL =>
    (four_lines_finite T).mem_toFinset.mp hL
  let L_B := Lfin.filter (fun L => ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = line[ℝ, a, b])
  let A := Lfin.filter (fun L => ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = line[ℝ, a, b])
  have hpart : L_B.card + A.card = Lfin.card :=
    Finset.card_filter_add_card_filter_not _
  have hLB_bound : 2 * L_B.card ≤ C * T.card := by
    have h1 := anchor_secant_card_bound hBT L_B
      (fun L hL => hL4 L (Finset.mem_filter.mp hL).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)
    have h2 : B.card * (B.card - 1) ≤ B.card ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact h1.trans (h2.trans hBcap)
  have hTgt : s * C < T.card := by
    have := (le_max_right (max N1 N2) (s * C + 1)).trans hTN
    omega
  have hAdense : T.card ^ 2 ≤ 2 * s * A.card := by
    have hLdense : T.card ^ 2 ≤ s * Lfin.card := by rwa [hLcard]
    have hLB_mul : 2 * s * L_B.card ≤ s * C * T.card := by
      calc
        2 * s * L_B.card = s * (2 * L_B.card) := by ring
        _ ≤ s * (C * T.card) := Nat.mul_le_mul_left s hLB_bound
        _ = s * C * T.card := by ring
    have hTsq_gt : s * C * T.card ≤ T.card ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right T.card (le_of_lt hTgt)
    have h2L : 2 * T.card ^ 2 ≤ 2 * s * L_B.card + 2 * s * A.card := by
      have : 2 * s * Lfin.card = 2 * s * L_B.card + 2 * s * A.card := by
        rw [← hpart, Nat.mul_add]
      linarith
    omega
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L hL => hL4 L (Finset.mem_filter.mp hL).1
  have hAtrans : ∀ L ∈ A, ¬ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ L = line[ℝ, a, b] :=
    fun L hL => (Finset.mem_filter.mp hL).2
  have hTN1 : N1 ≤ T.card := ((le_max_left N1 N2).trans (le_max_left _ _)).trans hTN
  have hTN2 : N2 ≤ T.card := ((le_max_right N1 N2).trans (le_max_left _ _)).trans hTN
  obtain ⟨W, D, hWT, hWcard, hDge, hDle, hWD, hWdeg⟩ := hbuck T hTN1 h5 A hA4 hAdense
  have hlt := hsparse T B W D A hTN2 h5 hBT hBcap hgen hA4
    (fun L hL => transverse_off_anchor_ge_three (hA4 L hL) (hAtrans L hL))
    (fun L hL a ha b hb hab => transverse_meets_anchor_le_one (hA4 L hL) (hAtrans L hL) ha hb hab)
    (pair_packing_cap hA4)
    (cauchy_schwarz_hinge_energy hA4)
    hWT hWcard hDge hDle hWD hWdeg
  exact hlt.not_ge hAdense

end OMA.R_Erdos101_erdos_101_R3_H2_R12
