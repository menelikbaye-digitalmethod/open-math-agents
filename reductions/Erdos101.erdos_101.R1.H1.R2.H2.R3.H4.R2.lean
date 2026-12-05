import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3

/-!
# Rainbow pair-counting density ceiling and target-part balance split

We reduce `Erdos101.erdos_101.R1.H1.R2.H2.R3.H4` by proving unconditionally (crediting
note #248137):
1. Every rainbow line `L ∈ B` is uniquely determined by its unique points in any two disjoint
   parts `U, V`, giving `B.card ≤ U.card * V.card`.
2. Combining `B.card ≤ W0.card * W1.card`, `B.card ≤ W2.card * W3.card`, pairwise disjointness
   inside `S`, and AM-GM yields `16 * B.card ≤ S.card ^ 2`.
3. Consequently every `η > 1 / 16` is closed vacuously (taking `N = 1`).
4. For the surviving density range `0 < η ≤ 1 / 16`, we split into two balanced regimes on
   the target part `W0`:
   - `H1`: `S.card ≤ 4 * W0.card` (heavy target part).
   - `H2`: `4 * W0.card < S.card` (light target part).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Every rainbow line meeting disjoint `U, V` in one point each is the join of those points. -/
lemma covered_by_joins (S U V : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (disj : Disjoint U V)
    (hits : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) :
    B ⊆ (U ×ˢ V).image (fun z => line[ℝ, z.1, z.2]) := by
  intro L hL
  obtain ⟨hline, hU, hV⟩ := hits L hL
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (U.filter (fun x => x ∈ L)).card by omega)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (V.filter (fun x => x ∈ L)).card by omega)
  obtain ⟨pu, pl⟩ := Finset.mem_filter.mp hp
  obtain ⟨qv, ql⟩ := Finset.mem_filter.mp hq
  have ne : p ≠ q := fun e => Finset.disjoint_left.mp disj pu (e.symm ▸ qv)
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨pu, qv⟩, ?_⟩
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hline
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl ql ne

/-- Pair-counting bound `B.card ≤ U.card * V.card` for rainbow lines. -/
lemma pair_bound (S U V : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (disj : Disjoint U V)
    (hits : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) :
    B.card ≤ U.card * V.card := by
  let lineOf : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun z => line[ℝ, z.1, z.2]
  calc
    B.card ≤ ((U ×ˢ V).image lineOf).card := Finset.card_le_card (covered_by_joins S U V B disj hits)
    _ ≤ (U ×ˢ V).card := Finset.card_image_le
    _ = U.card * V.card := Finset.card_product _ _

/-- Sharp rainbow density ceiling `16 * B.card ≤ S.card ^ 2` (crediting note #248137). -/
lemma rainbow_bound (S W0 W1 W2 W3 : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (s0 : W0 ⊆ S) (s1 : W1 ⊆ S) (s2 : W2 ⊆ S) (s3 : W3 ⊆ S)
    (d01 : Disjoint W0 W1) (d02 : Disjoint W0 W2) (d03 : Disjoint W0 W3)
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (hits : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1) :
    16 * B.card ≤ S.card ^ 2 := by
  have h01 := pair_bound S W0 W1 B d01
    (fun L h => ⟨(hits L h).1, (hits L h).2.1, (hits L h).2.2.1⟩)
  have h23 := pair_bound S W2 W3 B d23 (fun L h => ⟨(hits L h).1, (hits L h).2.2.2⟩)
  have disj : Disjoint (W0 ∪ W1) (W2 ∪ W3) := by simp [d02, d03, d12, d13]
  have size := Finset.card_le_card (Finset.union_subset (Finset.union_subset s0 s1)
    (Finset.union_subset s2 s3))
  rw [Finset.card_union_of_disjoint disj, Finset.card_union_of_disjoint d01,
    Finset.card_union_of_disjoint d23] at size
  have bound (x y : ℕ) (hxy : B.card ≤ x * y) (hs : 2 * (x + y) ≤ S.card) :
      16 * B.card ≤ S.card ^ 2 := by
    have square := Nat.pow_le_pow_left hs 2
    have amgm : 4 * x * y ≤ (x + y) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
    nlinarith only [square, hxy, amgm]
  by_cases small : 2 * (W0.card + W1.card) ≤ S.card
  · exact bound _ _ h01 small
  · exact bound _ _ h23 (by omega)

/-- Branch 1: `0 < η ≤ 1 / 16` with heavy target part `S.card ≤ 4 * W0.card`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      S.card ≤ 4 * W0.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3) →
        (∃ r₀ ∈ W3,
          η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card ∧
          (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card ∧
          (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card) →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Branch 2: `0 < η ≤ 1 / 16` with light target part `4 * W0.card < S.card`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      4 * W0.card < S.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3) →
        (∃ r₀ ∈ W3,
          η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card ∧
          (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card ∧
          (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card) →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H4 := by
  intro h1 h2 η hη
  by_cases hη_le : η ≤ 1 / 16
  · obtain ⟨d1, c1, hc1, N1, hN1⟩ := h1 η hη hη_le
    obtain ⟨d2, c2, hc2, N2, hN2⟩ := h2 η hη hη_le
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
    intro S W0 W1 W2 W3 hN s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 hNC c0 c1' c2' c3'
      B hBcard hBr hdeg hsat hapex hch1 hch2
    by_cases hheavy : S.card ≤ 4 * W0.card
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN1 S W0 W1 W2 W3 ((le_max_left N1 N2).trans hN) s0 s1 s2 s3 d01 d02 d03 d12 d13 d23
          hNC c0 c1' c2' c3' hheavy B hBcard hBr hdeg hsat hapex hch1 hch2
      refine ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), ?_⟩
      have hcmin : min c1 c2 * (S.card : ℝ) ≤ c1 * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg _)
      exact hcmin.trans hFcap
    · have hlight : 4 * W0.card < S.card := by omega
      obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN2 S W0 W1 W2 W3 ((le_max_right N1 N2).trans hN) s0 s1 s2 s3 d01 d02 d03 d12 d13 d23
          hNC c0 c1' c2' c3' hlight B hBcard hBr hdeg hsat hapex hch1 hch2
      refine ⟨F, hFne, hFdeg.trans (le_max_right d1 d2), ?_⟩
      have hcmin : min c1 c2 * (S.card : ℝ) ≤ c2 * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg _)
      exact hcmin.trans hFcap
  · refine ⟨1, 1, by norm_num, 1, ?_⟩
    intro S W0 W1 W2 W3 hN s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 _ _ _ _ _ B hBcard hBr _ _ _ _ _
    have hcapN : 16 * B.card ≤ S.card ^ 2 :=
      rainbow_bound S W0 W1 W2 W3 B s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 hBr
    have hcapR : (16 : ℝ) * (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hcapN
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hS2pos : (0 : ℝ) < (S.card : ℝ) ^ 2 := sq_pos_of_pos hSpos
    have hη_gt : (1 : ℝ) / 16 < η := lt_of_not_ge hη_le
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2
