import OMAReductions.R_Erdos101_erdos_101_R14
import Mathlib

-- Reduction Erdos101.erdos_101.R14.H2.R2 of step Erdos101.erdos_101.R14.H2

/-!
# Opposite-Side Pair Packing (`≤ 144 |B|²`), Sharp `1 ≤ c` Cutoff, and `√c` Core Bipartition (`R14.H2.R2`)

Target `OMA.R_Erdos101_erdos_101_R14.H2` asks to show that in five-free planar point sets `S ⊆ ℝ²`,
the number of nondegenerate 4-cycles `(a, b, c', d)` of four-point lines is `< c * |S|⁴` for all
sufficiently large `|S|`.

We prove unconditionally:
1. **Opposite-Side Pair Injection (`cycles_le_sq_12_mul_lines`) & Sharp `1 ≤ c` Cutoff**:
   each four-point line `L ∈ B` contributes `12` ordered pairs in `(S ∩ L).offDiag`, pairwise
   disjoint across `L ∈ B`, forming a set `Pairs` of size `12 * |B| ≤ |S|(|S| - 1)`. Mapping each
   4-cycle `(a, b, c', d)` to its opposite-side pairs `((a, b), (c', d)) ∈ Pairs ×ˢ Pairs` injects
   the 4-cycles into `Pairs ×ˢ Pairs`, yielding
   `cycles(S) ≤ 144 * |B|² ≤ (|S|(|S| - 1))² < |S|⁴`.
   This settles `1 ≤ c` unconditionally (`N = 1`) and strengthens the line-density lower bound in
   `0 < c < 1` to `(√c / 12) * |S|² ≤ |B|`.
2. **Corner-Wedge Localization (`(c / 2) * |S| ≤ |Hcen|`)**:
   fixing corner `a ∈ S`, both neighbors `b, d` lie in the punctured star union `Ub(a)` of size
   `3 * d₄(a) ≤ |S| - 1` while `c' ∈ S`, bounding the fiber over `a` by `(3 * d₄(a))² * |S|`.
   Corners with `d₄(a) < (c / 6) * |S|` contribute `< (c / 2)² * |S|⁴ ≤ (c / 2) * |S|⁴` cycles,
   forcing `(c / 2) * |S| ≤ |Hcen|` heavy corners of degree `≥ (c / 6) * |S|`.
3. **Balanced `(2, 2)` Core Bipartition (`H1`) at Density `√c / 64` + Bézout Cubic Exclusion (`H2`)**.
-/

namespace OMA.R_Erdos101_erdos_101_R14_H2_R2

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- Quantitative `(2, 2)` bipartition and minimum-degree pruning (`3 * η / 16`) on any dense
four-uniform line hypergraph `(S, B)`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
    0 < η →
    (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
    η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
    ∃ (SL SR : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SL ⊆ S ∧ SR ⊆ S ∧ Disjoint SL SR ∧ B' ⊆ B ∧
      (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) ∧
      (∀ p ∈ SL ∪ SR,
        (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))

/-- Core: in the sub-Steiner regime `0 < c < 1`, there are no arbitrarily large five-free planar
point sets carrying quadratic line density `(√c / 12) * |S|² ≤ |B|`, `(c / 2) * |S|` heavy corners
of degree `≥ (c / 6) * |S|`, a minimum-degree `(2, 2)` chord-matched sub-hypergraph `(SL, SR, B')`
at density `√c / 64`, and Bézout cubic curve exclusion. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ N : ℕ,
    ∀ (S Hcen SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      (Real.sqrt c / 12) * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      Hcen ⊆ S →
      (c / 2) * (S.card : ℝ) ≤ (Hcen.card : ℝ) →
      (∀ a ∈ Hcen,
        (c / 6) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B →
      (Real.sqrt c / 64) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR,
        (Real.sqrt c / 64) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      False

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma star_fiber_card_eq {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)} {a : ℝ²}
    (haS : a ∈ S)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ((B.filter (fun L => a ∈ L)).biUnion (fun L => (S.filter (fun q => q ∈ L)).erase a)).card =
      3 * (B.filter (fun L => a ∈ L)).card ∧
    ((B.filter (fun L => a ∈ L)).biUnion (fun L => (S.filter (fun q => q ∈ L)).erase a)).card ≤
      S.card - 1 := by
  let A := B.filter (fun L => a ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase a
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqa, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have hL1B := (Finset.mem_filter.mp hL1).1
    have haL1 := (Finset.mem_filter.mp hL1).2
    have hL2B := (Finset.mem_filter.mp hL2).1
    have haL2 := (Finset.mem_filter.mp hL2).2
    have e1 := line_through (hB L1 hL1B) haL1 (Finset.mem_filter.mp hqL1_f).2 hqa.symm
    have e2 := line_through (hB L2 hL2B) haL2 (Finset.mem_filter.mp hqL2_f).2 hqa.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have hLB := (Finset.mem_filter.mp hL).1
    have haL := (Finset.mem_filter.mp hL).2
    have ha_mem : a ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨haS, haL⟩
    have hc4 := four_points (hB L hLB)
    have h1 := Finset.card_erase_add_one ha_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ S.erase a := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqa, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqa, (Finset.mem_filter.mp hqf).1⟩
  have heq : (A.biUnion fib).card = 3 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul,
      mul_comm]
  refine ⟨heq, ?_⟩
  calc
    (A.biUnion fib).card ≤ (S.erase a).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem haS

lemma four_lines_pair_union_card {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (B.biUnion (fun L => (T.filter (fun p => p ∈ L)).offDiag)).card = 12 * B.card ∧
    12 * B.card ≤ T.card * (T.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (T.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL
    dsimp [pairsOf]
    rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ T.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have heq : (B.biUnion pairsOf).card = 12 * B.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul,
      mul_comm]
  refine ⟨heq, ?_⟩
  calc
    12 * B.card = (B.biUnion pairsOf).card := heq.symm
    _ ≤ T.offDiag.card := Finset.card_le_card hsub
    _ = T.card * T.card - T.card := T.offDiag_card
    _ = T.card * (T.card - 1) := (Nat.mul_sub_one T.card T.card).symm

lemma cycles_le_sq_12_mul_lines {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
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
      line[ℝ, d, a] ≠ line[ℝ, a, b])).card) ≤ (12 * B.card) ^ 2 := by
  let Pairs : Finset ((ℝ² × ℝ²)) := B.biUnion (fun L => (S.filter (fun p => p ∈ L)).offDiag)
  let φ : ℝ² × ℝ² × ℝ² × ℝ² → (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
    fun q => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  have himg_sub : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
      line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
      line[ℝ, d, a] ≠ line[ℝ, a, b])).image φ) ⊆ Pairs ×ˢ Pairs := by
    intro xy hxy
    obtain ⟨⟨a, b, c', d⟩, hq, rfl⟩ := Finset.mem_image.mp hxy
    obtain ⟨hprod, hab, _, hcd, _, _, _, hLab, _, hLcd, _⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_product] at hprod
    obtain ⟨haS, hbS, hcS, hdS⟩ := hprod
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨line[ℝ, a, b], (hB_iff _).mpr hLab, ?_⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨haS, left_mem_affineSpan_pair ℝ a b⟩,
        Finset.mem_filter.mpr ⟨hbS, right_mem_affineSpan_pair ℝ a b⟩, hab⟩
    · refine Finset.mem_biUnion.mpr ⟨line[ℝ, c', d], (hB_iff _).mpr hLcd, ?_⟩
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hcS, left_mem_affineSpan_pair ℝ c' d⟩,
        Finset.mem_filter.mpr ⟨hdS, right_mem_affineSpan_pair ℝ c' d⟩, hcd⟩
  have hPairs_card := (four_lines_pair_union_card (fun L hL => (hB_iff L).mp hL)).1
  calc
    _ = (((S ×ˢ S ×ˢ S ×ˢ S).filter _).image φ).card :=
        (Finset.card_image_of_injective _ hφ_inj).symm
    _ ≤ (Pairs ×ˢ Pairs).card := Finset.card_le_card himg_sub
    _ = Pairs.card * Pairs.card := Finset.card_product Pairs Pairs
    _ = (12 * B.card) ^ 2 := by rw [hPairs_card, sq]

lemma cycles_le_sum_corner_wedges {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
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
      line[ℝ, d, a] ≠ line[ℝ, a, b])).card) ≤
    ∑ a ∈ S, (3 * (B.filter (fun L => a ∈ L)).card) ^ 2 * S.card := by
  let Ua : ℝ² → Finset ℝ² := fun a =>
    (B.filter (fun L => a ∈ L)).biUnion (fun L => (S.filter (fun q => q ∈ L)).erase a)
  let F : ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun a => ({a} : Finset ℝ²) ×ˢ Ua a ×ˢ S ×ˢ Ua a
  have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hB_iff L).mp hL
  have hsub : ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
      line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
      line[ℝ, d, a] ≠ line[ℝ, a, b])) ⊆ S.biUnion F := by
    rintro ⟨a, b, c', d⟩ hq
    obtain ⟨hprod, hab, _, _, hda, _, _, hLab, _, _, hLda, _⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_product] at hprod
    obtain ⟨haS, hbS, hcS, hdS⟩ := hprod
    refine Finset.mem_biUnion.mpr ⟨a, haS, ?_⟩
    simp only [F, Finset.mem_product, Finset.mem_singleton, true_and]
    refine ⟨?_, hcS, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨line[ℝ, a, b], ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(hB_iff _).mpr hLab, left_mem_affineSpan_pair ℝ a b⟩
      · exact Finset.mem_erase.mpr
          ⟨hab.symm, Finset.mem_filter.mpr ⟨hbS, right_mem_affineSpan_pair ℝ a b⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨line[ℝ, d, a], ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(hB_iff _).mpr hLda, right_mem_affineSpan_pair ℝ d a⟩
      · exact Finset.mem_erase.mpr
          ⟨hda, Finset.mem_filter.mpr ⟨hdS, left_mem_affineSpan_pair ℝ d a⟩⟩
  have hF_card : ∀ a ∈ S, (F a).card = (3 * (B.filter (fun L => a ∈ L)).card) ^ 2 * S.card := by
    intro a haS
    have hUa := (star_fiber_card_eq haS hB_mem).1
    simp only [F, Finset.card_product, Finset.card_singleton]
    rw [hUa]
    ring
  calc
    _ ≤ (S.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ S, (F a).card := Finset.card_biUnion_le
    _ = ∑ a ∈ S, (3 * (B.filter (fun L => a ∈ L)).card) ^ 2 * S.card := Finset.sum_congr rfl hF_card

lemma part_chord_packing {S X : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hX2 : ∀ L ∈ B', (X.filter (fun p => p ∈ L)).card = 2) :
    2 * B'.card ≤ X.card * (X.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (X.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard2 : ∀ L ∈ B', (pairsOf L).card = 2 := by
    intro L hL
    dsimp [pairsOf]
    rw [Finset.offDiag_card, hX2 L hL]
  have hsub : B'.biUnion pairsOf ⊆ X.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    2 * B'.card = ∑ L ∈ B', (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

lemma cross_pair_packing {S SL SR : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hLR : Disjoint SL SR)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h22 : ∀ L ∈ B',
      (SL.filter (fun p => p ∈ L)).card = 2 ∧
      (SR.filter (fun p => p ∈ L)).card = 2) :
    4 * B'.card ≤ SL.card * SR.card := by
  let crossOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (SL.filter (fun p => p ∈ L)) ×ˢ (SR.filter (fun q => q ∈ L))
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint crossOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hLR (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hB' L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB' L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard4 : ∀ L ∈ B', (crossOf L).card = 4 := by
    intro L hL
    dsimp [crossOf]
    rw [Finset.card_product, (h22 L hL).1, (h22 L hL).2]
  have hsub : B'.biUnion crossOf ⊆ SL ×ˢ SR := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  calc
    4 * B'.card = ∑ L ∈ B', (crossOf L).card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion crossOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (SL ×ˢ SR).card := Finset.card_le_card hsub
    _ = SL.card * SR.card := Finset.card_product SL SR

lemma eval_line_poly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (P.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ P.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma sq_norm_pos_r2 {u v : ℝ²} (huv : u ≠ v) :
    0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  by_contra! hle
  have h0 : v 0 = u 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 = u 1 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact huv (r2_ext h0.symm h1.symm)

lemma vanish_on_affine_line {F : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hF4 : F.card = 4) (hFL : ∀ p ∈ F, p ∈ L)
    {u v : ℝ²} (_hu : u ∈ F) (_hv : v ∈ F) (huv : u ≠ v)
    (hL_eq : line[ℝ, u, v] = L)
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0) :
    ∀ x : ℝ², (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      MvPolynomial.eval (fun i => x i) P = 0 := by
  let dir : ℝ² := v - u
  let d : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  have hd_pos : 0 < d := sq_norm_pos_r2 huv
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let tOf : ℝ² → ℝ := fun x => ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) / d
  have hparam : ∀ x : ℝ²,
      (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      x = u + tOf x • dir := by
    intro x hx
    apply r2_ext
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination -(v 1 - u 1) * hx
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination (v 0 - u 0) * hx
  have hon_F : ∀ p ∈ F, (-(v 1 - u 1)) * (p 0 - u 0) + (v 0 - u 0) * (p 1 - u 1) = 0 := by
    intro p hp
    have hp_line : p ∈ line[ℝ, u, v] := hL_eq.symm ▸ hFL p hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
    rw [lineMap_coord u v t 0, lineMap_coord u v t 1]
    ring
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hfinj : Set.InjOn tOf (F : Set ℝ²) := by
      intro p1 hp1 p2 hp2 heq
      have e1 := hparam p1 (hon_F p1 hp1)
      have e2 := hparam p2 (hon_F p2 hp2)
      rw [e1, e2, heq]
    let R : Finset ℝ := F.image tOf
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hF4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam p (hon_F p hpF)]
      exact hvan p hpF
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le P u dir).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly P u dir (tOf x)]
  exact hev

lemma four_lines_le_deg_of_deg_le_three {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hP : P ≠ 0) (hk3 : k ≤ 3) (hd : P.totalDegree ≤ k) :
    (B.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ k := by
  suffices hmain : ∀ BF : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ BF, L ∈ B ∧ ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) →
      BF.card ≤ k by
    have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² =>
        ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)),
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B).card ≤ k :=
      fun inst => hmain _ (fun L hL => (@Finset.mem_filter _ _ inst B L).mp hL)
    exact hgen _
  intro BF hBF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by
      ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ L ∈ BF, ∃ uv : ℝ² × ℝ²,
      uv.1 ∈ T.filter (fun p => p ∈ L) ∧ uv.2 ∈ T.filter (fun p => p ∈ L) ∧ uv.1 ≠ uv.2 := by
    intro L hL
    have hL4 := four_points (hB L (hBF L hL).1)
    have h1lt : 1 < (T.filter (fun p => p ∈ L)).card := by rw [hL4]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨(u, v), hu, hv, huv⟩
  choose uv huv1 huv2 huv_ne using hpairs
  let uOf : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ BF then (uv L h).1 else 0
  let vOf : AffineSubspace ℝ ℝ² → ℝ² :=
    fun L => if h : L ∈ BF then (uv L h).2 else EuclideanSpace.single 0 1
  let n0 : AffineSubspace ℝ ℝ² → ℝ := fun L => -((vOf L) 1 - (uOf L) 1)
  let n1 : AffineSubspace ℝ ℝ² → ℝ := fun L => (vOf L) 0 - (uOf L) 0
  let c0 : AffineSubspace ℝ ℝ² → ℝ := fun L => n0 L * (uOf L) 0 + n1 L * (uOf L) 1
  let r : AffineSubspace ℝ ℝ² → ℝ := fun L => c0 L - (n0 L * p0 0 + n1 L * p0 1)
  have huv_mem : ∀ L (hL : L ∈ BF),
      uOf L ∈ T.filter (fun p => p ∈ L) ∧
      vOf L ∈ T.filter (fun p => p ∈ L) ∧ uOf L ≠ vOf L := by
    intro L hL
    dsimp [uOf, vOf]; rw [dif_pos hL, dif_pos hL]
    exact ⟨huv1 L hL, huv2 L hL, huv_ne L hL⟩
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro L hL x hx
    obtain ⟨hLB, hLvan⟩ := hBF L hL
    have hL4 := hB L hLB
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      line_through hL4 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    have hdet : (-((vOf L) 1 - (uOf L) 1)) * (x 0 - (uOf L) 0) +
        ((vOf L) 0 - (uOf L) 0) * (x 1 - (uOf L) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line (four_points hL4)
      (fun p hp => (Finset.mem_filter.mp hp).2) hu hv huv hLeq (hd.trans hk3)
      (fun p hp => hLvan p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) x hdet
  have hr_nz : ∀ L ∈ BF, r L ≠ 0 := by
    intro L hL hr0
    have hon : n0 L * p0 0 + n1 L * p0 1 = c0 L := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van L hL p0 hon)
  have hnorm_pos : ∀ L ∈ BF, 0 < (n0 L) ^ 2 + (n1 L) ^ 2 := by
    intro L hL
    obtain ⟨_, _, huv⟩ := huv_mem L hL
    have hd_pos := sq_norm_pos_r2 huv
    dsimp [n0, n1]; linarith
  let bad1 : Finset ℝ := BF.image (fun L => -n0 L / n1 L)
  let bad2 : Finset ℝ := (BF ×ˢ BF).image (fun LL =>
    (r LL.2 * n0 LL.1 - r LL.1 * n0 LL.2) / (r LL.1 * n1 LL.2 - r LL.2 * n1 LL.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ L ∈ BF, n0 L + s * n1 L ≠ 0 := by
    intro L hL h0
    by_cases hn1_0 : n1 L = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos L hL
      rw [h0, hn1_0] at hpos; norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨L, hL, ?_⟩
      field_simp [hn1_0]; linarith
  let dir : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ)
  have hdir0 : dir 0 = 1 := by simp [dir]
  have hdir1 : dir 1 = s := by simp [dir]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev
    exact hp0P hev
  let tval : AffineSubspace ℝ ℝ² → ℝ := fun L => r L / (n0 L + s * n1 L)
  have ht_inj : Set.InjOn tval (BF : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 hxy
    have hL1m : L1 ∈ BF := hL1
    have hL2m : L2 ∈ BF := hL2
    have hd1 := hden_nz L1 hL1m
    have hd2 := hden_nz L2 hL2m
    have hcross : r L1 * (n0 L2 + s * n1 L2) = r L2 * (n0 L1 + s * n1 L1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r L1 * n1 L2 - r L2 * n1 L1 = 0
    · have hnum : r L2 * n0 L1 - r L1 * n0 L2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r L1 ≠ 0 := hr_nz L1 hL1m
      have hL14 := hB L1 (hBF L1 hL1m).1
      have hL24 := hB L2 (hBF L2 hL2m).1
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem L1 hL1m
      obtain ⟨hu2, hv2, huv2_ne⟩ := huv_mem L2 hL2m
      have hon_L2 : ∀ q : ℝ², n0 L1 * q 0 + n1 L1 * q 1 = c0 L1 → q ∈ L2 := by
        intro q hq
        have hid : r L1 * (n0 L2 * (q 0 - (uOf L2) 0) + n1 L2 * (q 1 - (uOf L2) 1)) = 0 := by
          have hq' : n0 L1 * q 0 + n1 L1 * q 1 - c0 L1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 L2 * (uOf L2) 0 + n1 L2 * (uOf L2) 1 -
             (n0 L2 * p0 0 + n1 L2 * p0 1)) * hq'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        have hd2_nz := (sq_norm_pos_r2 huv2_ne).ne'
        let tq : ℝ := ((q 0 - (uOf L2) 0) * ((vOf L2) 0 - (uOf L2) 0) +
            (q 1 - (uOf L2) 1) * ((vOf L2) 1 - (uOf L2) 1)) /
            (((vOf L2) 0 - (uOf L2) 0) ^ 2 + ((vOf L2) 1 - (uOf L2) 1) ^ 2)
        have hq_lm : AffineMap.lineMap (uOf L2) (vOf L2) tq = q := by
          apply r2_ext
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination ((vOf L2) 1 - (uOf L2) 1) * hdet
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination -((vOf L2) 0 - (uOf L2) 0) * hdet
        have hmem_span : q ∈ line[ℝ, uOf L2, vOf L2] :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
        have hLeq2 : line[ℝ, uOf L2, vOf L2] = L2 :=
          line_through hL24 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv2_ne
        exact hLeq2 ▸ hmem_span
      have hu1_L2 : uOf L1 ∈ L2 := hon_L2 (uOf L1) (by dsimp [c0])
      have hv1_L2 : vOf L1 ∈ L2 := hon_L2 (vOf L1) (by dsimp [n0, n1, c0]; ring)
      have e1 := line_through hL14 (Finset.mem_filter.mp hu1).2
        (Finset.mem_filter.mp hv1).2 huv1_ne
      have e2 := line_through hL24 hu1_L2 hv1_L2 huv1_ne
      exact e1.symm.trans e2
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(L1, L2), Finset.mem_product.mpr ⟨hL1m, hL2m⟩, ?_⟩
      dsimp
      field_simp [hcoef]
      linarith
  let rootsF : Finset ℝ := BF.image tval
  have hroots_card : rootsF.card = BF.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    apply hline_van L hL (p0 + tval L • dir)
    have hd_L := hden_nz L hL
    have ht_mul : tval L * (n0 L + s * n1 L) = r L := div_mul_cancel₀ _ hd_L
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1]
    have hexp : n0 L * (p0 0 + tval L * 1) + n1 L * (p0 1 + tval L * s) =
        n0 L * p0 0 + n1 L * p0 1 + tval L * (n0 L + s * n1 L) := by ring
    rw [hexp, ht_mul]
    dsimp [r]
    ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ k := (natDegree_line_poly_le P p0 dir).trans hd
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R14.H2 := by
  intro h1 h2 c hc_pos
  by_cases hc_ge1 : 1 ≤ c
  · refine ⟨1, fun S hS1 _hnc => ?_⟩
    let B : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L => Set.Finite.mem_toFinset _
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => (hB_iff L).mp hL
    have hpair : 12 * B.card ≤ S.card * (S.card - 1) := (four_lines_pair_union_card hB_mem).2
    have hcyc_sq := cycles_le_sq_12_mul_lines hB_iff
    have h12_lt : 12 * B.card < S.card ^ 2 := by
      have h1' : S.card * (S.card - 1) < S.card * S.card :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hS1 (by decide)) hS1
      calc
        12 * B.card ≤ S.card * (S.card - 1) := hpair
        _ < S.card * S.card := h1'
        _ = S.card ^ 2 := (sq _).symm
    have hsq_lt : (12 * B.card) ^ 2 < S.card ^ 4 := by
      calc
        (12 * B.card) ^ 2 < (S.card ^ 2) ^ 2 := Nat.pow_lt_pow_left h12_lt (by decide)
        _ = S.card ^ 4 := by ring
    have hcyc_lt : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
        line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
        line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ) < (S.card : ℝ) ^ 4 := by
      exact_mod_cast hcyc_sq.trans_lt hsq_lt
    have hS4_le : (S.card : ℝ) ^ 4 ≤ c * (S.card : ℝ) ^ 4 := by
      have hnn : 0 ≤ (S.card : ℝ) ^ 4 := by positivity
      nlinarith
    linarith
  · push Not at hc_ge1
    obtain ⟨N₀, hN₀⟩ := h2 c hc_pos hc_ge1
    refine ⟨max 1 N₀, fun S hS hnc => ?_⟩
    by_contra! hge
    have hS1 : 1 ≤ S.card := (le_max_left 1 N₀).trans hS
    have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hS
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
    let B : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L => Set.Finite.mem_toFinset _
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => (hB_iff L).mp hL
    have hB4 : ∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4 :=
      fun L hL => four_points (hB_mem L hL)
    have hpair : 12 * B.card ≤ S.card * (S.card - 1) := (four_lines_pair_union_card hB_mem).2
    have h3deg_le : ∀ a ∈ S, 3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1 := by
      intro a haS
      have hfib := star_fiber_card_eq haS hB_mem
      exact hfib.1 ▸ hfib.2
    have hcyc_sq := cycles_le_sq_12_mul_lines hB_iff
    have hBlow : (Real.sqrt c / 12) * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
      have hsq_r : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
          let (a, b, c', d) := q
          a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
          line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
          line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
          line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
          line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ) ≤ (12 * (B.card : ℝ)) ^ 2 := by
        exact_mod_cast hcyc_sq
      have h144 : c * (S.card : ℝ) ^ 4 ≤ (12 * (B.card : ℝ)) ^ 2 := hge.trans hsq_r
      have hcsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc_pos.le
      have hB_nn : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
      by_contra! hlt
      have hsq_lt : (12 * (B.card : ℝ)) ^ 2 < (Real.sqrt c * (S.card : ℝ) ^ 2) ^ 2 := by
        nlinarith
      have hrhs_eq : (Real.sqrt c * (S.card : ℝ) ^ 2) ^ 2 = c * (S.card : ℝ) ^ 4 := by
        calc
          (Real.sqrt c * (S.card : ℝ) ^ 2) ^ 2
              = (Real.sqrt c) ^ 2 * (S.card : ℝ) ^ 4 := by ring
          _ = c * (S.card : ℝ) ^ 4 := by rw [hcsq]
      linarith
    have hcyc_wedges := cycles_le_sum_corner_wedges hB_iff
    let Hcen : Finset ℝ² :=
      S.filter (fun a => (c / 6) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ))
    let Lcen : Finset ℝ² :=
      S.filter (fun a => ¬ ((c / 6) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ)))
    have hHcen_sub : Hcen ⊆ S := Finset.filter_subset _ S
    have hHcen_deg : ∀ a ∈ Hcen,
        (c / 6) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1 := by
      intro a ha
      obtain ⟨haS, hdeg⟩ := Finset.mem_filter.mp ha
      exact ⟨hdeg, h3deg_le a haS⟩
    have hHcen_card : (c / 2) * (S.card : ℝ) ≤ (Hcen.card : ℝ) := by
      let fR : ℝ² → ℝ :=
        fun a => ((3 * (B.filter (fun L => a ∈ L)).card : ℕ) : ℝ) ^ 2 * (S.card : ℝ)
      have hsum_cast :
          (((∑ a ∈ S, (3 * (B.filter (fun L => a ∈ L)).card) ^ 2 * S.card : ℕ) : ℝ)) =
            ∑ a ∈ S, fR a := by
        dsimp [fR]; push_cast; rfl
      have hsplit : (∑ a ∈ S, fR a) = (∑ a ∈ Hcen, fR a) + (∑ a ∈ Lcen, fR a) :=
        (Finset.sum_filter_add_sum_filter_not S
          (fun a => (c / 6) * (S.card : ℝ) ≤ ((B.filter (fun L => a ∈ L)).card : ℝ)) fR).symm
      have hH_le : (∑ a ∈ Hcen, fR a) ≤ (Hcen.card : ℝ) * (S.card : ℝ) ^ 3 := by
        have hterm : ∀ a ∈ Hcen, fR a ≤ (S.card : ℝ) ^ 3 := by
          intro a ha
          have haS := (Finset.mem_filter.mp ha).1
          have hleS : 3 * (B.filter (fun L => a ∈ L)).card ≤ S.card :=
            (h3deg_le a haS).trans (Nat.sub_le S.card 1)
          have hleR : ((3 * (B.filter (fun L => a ∈ L)).card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast hleS
          have hsq : ((3 * (B.filter (fun L => a ∈ L)).card : ℕ) : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hleR 2
          calc
            fR a ≤ (S.card : ℝ) ^ 2 * (S.card : ℝ) :=
                mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
            _ = (S.card : ℝ) ^ 3 := by ring
        calc
          ∑ a ∈ Hcen, fR a ≤ ∑ _a ∈ Hcen, (S.card : ℝ) ^ 3 := Finset.sum_le_sum hterm
          _ = (Hcen.card : ℝ) * (S.card : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      have hL_le : (∑ a ∈ Lcen, fR a) ≤ (c / 2) * (S.card : ℝ) ^ 4 := by
        have hc2_sq : (c / 2) ^ 2 ≤ c / 2 := by nlinarith
        have hterm : ∀ a ∈ Lcen, fR a ≤ (c / 2) * (S.card : ℝ) ^ 3 := by
          intro a ha
          have hnot := (Finset.mem_filter.mp ha).2
          have hlt : ((B.filter (fun L => a ∈ L)).card : ℝ) < (c / 6) * (S.card : ℝ) :=
            lt_of_not_ge hnot
          have h3le : ((3 * (B.filter (fun L => a ∈ L)).card : ℕ) : ℝ) ≤
              (c / 2) * (S.card : ℝ) := by
            push_cast; linarith
          have hpow : ((3 * (B.filter (fun L => a ∈ L)).card : ℕ) : ℝ) ^ 2 ≤
              ((c / 2) * (S.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h3le 2
          calc
            fR a ≤ ((c / 2) * (S.card : ℝ)) ^ 2 * (S.card : ℝ) :=
                mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
            _ = (c / 2) ^ 2 * (S.card : ℝ) ^ 3 := by ring
            _ ≤ (c / 2) * (S.card : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_right hc2_sq (by positivity)
        have hLcard_le : (Lcen.card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
        calc
          ∑ a ∈ Lcen, fR a ≤ ∑ _a ∈ Lcen, ((c / 2) * (S.card : ℝ) ^ 3) :=
              Finset.sum_le_sum hterm
          _ = (Lcen.card : ℝ) * ((c / 2) * (S.card : ℝ) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (S.card : ℝ) * ((c / 2) * (S.card : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hLcard_le (by positivity)
          _ = (c / 2) * (S.card : ℝ) ^ 4 := by ring
      have htot_ge : c * (S.card : ℝ) ^ 4 ≤ ∑ a ∈ S, fR a := by
        have h1' : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
            let (a, b, c', d) := q
            a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
            line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
            line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
            line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
            line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ) ≤ ∑ a ∈ S, fR a := by
          rw [← hsum_cast]
          exact_mod_cast hcyc_wedges
        exact hge.trans h1'
      have hS3_pos : 0 < (S.card : ℝ) ^ 3 := pow_pos hS_pos 3
      have hmul : (c / 2) * (S.card : ℝ) * (S.card : ℝ) ^ 3 ≤
          (Hcen.card : ℝ) * (S.card : ℝ) ^ 3 := by linarith
      exact le_of_mul_le_mul_right hmul hS3_pos
    have hη_pos : 0 < Real.sqrt c / 12 := div_pos (Real.sqrt_pos.mpr hc_pos) (by norm_num)
    obtain ⟨SL, SR, B', hSLS, hSRS, hLR, hB'B, hB'card0, hB'22, hB'deg0⟩ :=
      h1 S B (Real.sqrt c / 12) hη_pos hB4 hBlow
    have hc64_eq : 3 * (Real.sqrt c / 12) / 16 = Real.sqrt c / 64 := by ring
    have hB'card : (Real.sqrt c / 64) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by
      rwa [hc64_eq] at hB'card0
    have hB'deg : ∀ p ∈ SL ∪ SR,
        (Real.sqrt c / 64) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      have h := hB'deg0 p hp
      rwa [hc64_eq] at h
    have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hB_mem L (hB'B hL)
    have hL_chord : 2 * B'.card ≤ SL.card * (SL.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).1)
    have hR_chord : 2 * B'.card ≤ SR.card * (SR.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).2)
    have hcross : 4 * B'.card ≤ SL.card * SR.card :=
      cross_pair_packing hLR hB'_mem hB'22
    have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP hd => four_lines_le_deg_of_deg_le_three hB_mem hP le_rfl hd
    exact hN₀ S Hcen SL SR B B' hSN₀ hnc hB_iff hpair hBlow hHcen_sub hHcen_card hHcen_deg
      hSLS hSRS hLR hB'B hB'card hL_chord hR_chord hcross hB'22 hB'deg hbezout

end OMA.R_Erdos101_erdos_101_R14_H2_R2
