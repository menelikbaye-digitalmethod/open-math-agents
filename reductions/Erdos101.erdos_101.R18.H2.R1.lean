import OMAReductions.R_Erdos101_erdos_101_R18

-- Reduction Erdos101.erdos_101.R18.H2.R1 of step Erdos101.erdos_101.R18.H2
-- Credit: @TheBarLab

/-!
# Exact 3-Path Degree-Product Identity, Threshold Elimination, Heavy-Endpoint Line Extraction, and Rainbow 4-Web Reduction (`R18.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R18.H2` (vanishing density `o(|S|⁴)` of nondegenerate 3-paths
of four-point lines in a five-free planar set `S ⊆ ℝ²`) by proving unconditionally:

1. **Exact 3-path degree-product identity (`p3_card_eq_exact_sum`)**:
   Every nondegenerate 3-path `(a, b, c', d)` of four-point lines decomposes uniquely over its
   middle four-point line `L = line[ℝ, b, c'] ∈ L₄(S)`, its ordered middle pair
   `(b, c') ∈ (S ∩ L).offDiag`, an incident line `L1 ≠ L` through `b` with `a ∈ (S ∩ L1) \ {b}`,
   and an incident line `L3 ≠ L` through `c'` with `d ∈ (S ∩ L3) \ {c'}`, yielding
   `|P₃(S)| = 9 * ∑ L ∈ L₄(S), ∑ bc ∈ (S ∩ L).offDiag, (deg₄(bc.1) - 1) * (deg₄(bc.2) - 1)`.
2. **Star-packing bridge and unconditional `c ≥ 1` threshold elimination (`p3_le_twelve_mul_lines_mul_sq`,
   `twelve_mul_four_lines_le`, `p3_global_cap`)**:
   Each `b ∈ S` satisfies `3 * deg₄(b) ≤ |S| - 1`, yielding
   `|P₃(S)| ≤ 12 * |L₄(S)| * (|S| - 1)² ≤ |S| * (|S| - 1)³ < |S|⁴` (eliminating all `c ≥ 1`
   unconditionally) and forcing `(c / 12) * |S|² ≤ |L₄(S)|` whenever `c * |S|⁴ ≤ |P₃(S)|`.
3. **Unconditional heavy-endpoint line extraction (`heavy_endpoint_lines_extraction`)**:
   Whenever `0 < c`, `1 ≤ |S|`, and `c * |S|⁴ ≤ |P₃(S)|`, the subset `L_heavy ⊆ L₄(S)` of
   four-point lines carrying two distinct endpoints `b, c' ∈ S ∩ L` with `c * |S| ≤ 6 * deg₄(b)`
   and `c * |S| ≤ 6 * deg₄(c')` automatically satisfies `(c / 24) * |S|² ≤ |L_heavy|`.

This splits `OMA.R_Erdos101_erdos_101_R18.H2` cleanly into:
- `H1`: Rainbow 4-partite extraction (`4! / 4⁴ = 3 / 32`) partitioning `S = S0 ⊔ S1 ⊔ S2 ⊔ S3`
  with `L' ⊆ L_heavy`, `3 * |L_heavy| ≤ 32 * |L'|`, and every `L ∈ L'` meeting each `Si` in `1` point;
- `H2`: Subquadratic sparsity `|L'| < (3 / 32) * η * |S|²` for five-free rainbow 4-partite
  systems of heavy-endpoint four-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R18_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Rainbow 4-partite extraction: every finite family `L₀` of four-point lines on `S` admits a
4-partition `S = S0 ⊔ S1 ⊔ S2 ⊔ S3` and a subfamily `L' ⊆ L₀` of size `≥ (3 / 32) * |L₀|`
whose lines each meet every part in exactly one point. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (L₀ : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L₀, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ S0 S1 S2 S3 : Finset ℝ², ∃ L' : Finset (AffineSubspace ℝ ℝ²),
      S0 ⊆ S ∧ S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧ L' ⊆ L₀ ∧
      S0 ∪ S1 ∪ S2 ∪ S3 = S ∧
      Disjoint S0 S1 ∧ Disjoint S0 S2 ∧ Disjoint S0 S3 ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
      3 * L₀.card ≤ 32 * L'.card ∧
      ∀ L ∈ L',
        (S0.filter (fun p => p ∈ L)).card = 1 ∧
        (S1.filter (fun p => p ∈ L)).card = 1 ∧
        (S2.filter (fun p => p ∈ L)).card = 1 ∧
        (S3.filter (fun p => p ∈ L)).card = 1

/-- Core: subquadratic sparsity of five-free rainbow 4-partite systems of heavy-endpoint
four-point lines (`η * |S| ≤ deg₄(b), deg₄(c')` on two distinct points `b, c' ∈ S ∩ L`). -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 24 → ∃ N : ℕ,
    ∀ (S0 S1 S2 S3 : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
      let S := S0 ∪ S1 ∪ S2 ∪ S3
      N ≤ S.card →
      Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S0 S3 →
      Disjoint S1 S2 → Disjoint S1 S3 → Disjoint S2 S3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) →
      (∀ L ∈ L',
        L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (S0.filter (fun p => p ∈ L)).card = 1 ∧
        (S1.filter (fun p => p ∈ L)).card = 1 ∧
        (S2.filter (fun p => p ∈ L)).card = 1 ∧
        (S3.filter (fun p => p ∈ L)).card = 1 ∧
        ∃ b ∈ S, ∃ c' ∈ S, b ≠ c' ∧ b ∈ L ∧ c' ∈ L ∧
          η * (S.card : ℝ) ≤ (({M ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ M}).ncard : ℝ) ∧
          η * (S.card : ℝ) ≤ (({M ∈ linesWithPointsFor 4 (S : Set ℝ²) | c' ∈ M}).ncard : ℝ)) →
      (L'.card : ℝ) < (3 / 32 : ℝ) * η * (S.card : ℝ) ^ 2

lemma four_lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

lemma line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset]
  exact hL.2

lemma line_eq_of_mem_of_mem {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a b : ℝ²}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

lemma deg_ncard_eq_filter_card (S : Finset ℝ²) (b : ℝ²) :
    ({M ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ M}).ncard =
      ((four_lines_finite S).toFinset.filter (fun M => b ∈ M)).card := by
  have hset : ({M ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ M} : Set (AffineSubspace ℝ ℝ²)) =
      (((four_lines_finite S).toFinset.filter (fun M => b ∈ M) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)) := by
    ext M; simp [(four_lines_finite S).mem_toFinset]
  rw [hset, Set.ncard_coe_finset]

lemma star_packing_bound (S : Finset ℝ²) {b : ℝ²} (hb : b ∈ S) :
    3 * ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card ≤ S.card - 1 := by
  let L4 := (four_lines_finite S).toFinset
  let Lb := L4.filter (fun L => b ∈ L)
  let fib (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun p => p ∈ L)).erase b
  have hsub : Lb.biUnion fib ⊆ S.erase b := by
    intro p hp
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpb, hpS⟩ := Finset.mem_erase.mp hpL
    exact Finset.mem_erase.mpr ⟨hpb, (Finset.mem_filter.mp hpS).1⟩
  have hdisj : Set.PairwiseDisjoint (Lb : Set (AffineSubspace ℝ ℝ²)) fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨hpb, hp1'⟩ := Finset.mem_erase.mp hp1
    obtain ⟨_, hp2'⟩ := Finset.mem_erase.mp hp2
    have h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL1).1
    have h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL2).1
    have e1 := line_eq_of_mem_of_mem h1 (Finset.mem_filter.mp hp1').2 (Finset.mem_filter.mp hL1).2 hpb
    have e2 := line_eq_of_mem_of_mem h2 (Finset.mem_filter.mp hp2').2 (Finset.mem_filter.mp hL2).2 hpb
    exact hne (e1.symm.trans e2)
  have hcard : ∀ L ∈ Lb, (fib L).card = 3 := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hbm : b ∈ S.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hL).2⟩
    rw [Finset.card_erase_of_mem hbm, line_card_eq_four hL4]
  have hbi : (Lb.biUnion fib).card = 3 * Lb.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : (Lb.biUnion fib).card ≤ (S.erase b).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hb] at hle
  exact hle

lemma incidence_double_count (S : Finset ℝ²) :
    ∑ b ∈ S, ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card =
      4 * (four_lines_finite S).toFinset.card := by
  let L4 := (four_lines_finite S).toFinset
  have h1 : ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card =
      ∑ L ∈ L4, (S.filter (fun b => b ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h4 : ∀ L ∈ L4, (S.filter (fun b => b ∈ L)).card = 4 := fun L hL =>
    line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL)
  rw [h1, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Global Steiner pair-packing bound: `12 * |L₄(S)| ≤ |S| * (|S| - 1)`. -/
lemma twelve_mul_four_lines_le (S : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) := by
  have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = (four_lines_finite S).toFinset.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  rw [hnc]
  have hsum : ∑ b ∈ S, 3 * ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card ≤
      ∑ _b ∈ S, (S.card - 1) :=
    Finset.sum_le_sum fun b hb => star_packing_bound S hb
  rw [← Finset.mul_sum, incidence_double_count S, Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- Number of points `a ∈ S` with `a ≠ b`, `line[ℝ, a, b] ∈ L₄(S)`, and `line[ℝ, a, b] ≠ L`
equals `3 * (deg₄(b) - 1)` whenever `b ∈ S ∩ L` and `L ∈ L₄(S)`. -/
lemma off_line_neighbors_card (S : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ (four_lines_finite S).toFinset) {b : ℝ²} (hbS : b ∈ S) (hbL : b ∈ L) :
    (S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ L)).card =
    3 * (((four_lines_finite S).toFinset.filter (fun M => b ∈ M)).card - 1) := by
  let L4 := (four_lines_finite S).toFinset
  let Lb := L4.filter (fun M => b ∈ M)
  let fib (M : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun p => p ∈ M)).erase b
  have hL_in : L ∈ Lb := Finset.mem_filter.mpr ⟨hL, hbL⟩
  have heq : S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ L) = (Lb.erase L).biUnion fib := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, fib, Lb, L4]
    constructor
    · rintro ⟨haS, hab, hLab, hne⟩
      refine ⟨line[ℝ, a, b], ⟨hne, (four_lines_finite S).mem_toFinset.mpr hLab,
        right_mem_affineSpan_pair ℝ a b⟩, hab, haS, left_mem_affineSpan_pair ℝ a b⟩
    · rintro ⟨M, ⟨hML, hM4, hbM⟩, hab, haS, haM⟩
      have hM' : M ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        (four_lines_finite S).mem_toFinset.mp hM4
      have e : line[ℝ, a, b] = M := line_eq_of_mem_of_mem hM' haM hbM hab
      exact ⟨haS, hab, e ▸ hM', e ▸ hML⟩
  have hdisj : Set.PairwiseDisjoint ((Lb.erase L) : Set (AffineSubspace ℝ ℝ²)) fib := by
    intro M1 hM1 M2 hM2 hne
    refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
    obtain ⟨hab, ha1'⟩ := Finset.mem_erase.mp ha1
    obtain ⟨_, ha2'⟩ := Finset.mem_erase.mp ha2
    have h1 : M1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hM1).2).1
    have h2 : M2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hM2).2).1
    have hb1 : b ∈ M1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hM1).2).2
    have hb2 : b ∈ M2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hM2).2).2
    exact hne ((line_eq_of_mem_of_mem h1 (Finset.mem_filter.mp ha1').2 hb1 hab).symm.trans
      (line_eq_of_mem_of_mem h2 (Finset.mem_filter.mp ha2').2 hb2 hab))
  have hcard : ∀ M ∈ Lb.erase L, (fib M).card = 3 := by
    intro M hM
    have hM' : M ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hM).2).1
    have hbM : b ∈ M := (Finset.mem_filter.mp (Finset.mem_erase.mp hM).2).2
    have hbm : b ∈ S.filter (fun p => p ∈ M) := Finset.mem_filter.mpr ⟨hbS, hbM⟩
    rw [Finset.card_erase_of_mem hbm, line_card_eq_four hM']
  rw [heq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hL_in, mul_comm]

/-- Exact 3-path degree-product identity:
`|P₃(S)| = 9 * ∑ L ∈ L₄(S), ∑ bc ∈ (S ∩ L).offDiag, (deg₄(bc.1) - 1) * (deg₄(bc.2) - 1)`. -/
theorem p3_card_eq_exact_sum (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card =
    9 * ∑ L ∈ (four_lines_finite S).toFinset,
      ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag,
        (((four_lines_finite S).toFinset.filter (fun M => bc.1 ∈ M)).card - 1) *
        (((four_lines_finite S).toFinset.filter (fun M => bc.2 ∈ M)).card - 1) := by
  let L4 := (four_lines_finite S).toFinset
  let P3 := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (a, b, c', d) := q
    a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
    line[ℝ, b, c'] ≠ line[ℝ, c', d])
  have hpartL : P3 = L4.biUnion (fun L => P3.filter (fun q => line[ℝ, q.2.1, q.2.2.1] = L)) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hq
      have hL := (Finset.mem_filter.mp hq).2.2.2.2.2.1
      exact ⟨line[ℝ, q.2.1, q.2.2.1], (four_lines_finite S).mem_toFinset.mpr hL, hq, rfl⟩
    · rintro ⟨_, _, hq, _⟩; exact hq
  have hdisjL : Set.PairwiseDisjoint (L4 : Set (AffineSubspace ℝ ℝ²))
      (fun L => P3.filter (fun q => line[ℝ, q.2.1, q.2.2.1] = L)) := by
    intro L1 _ L2 _ hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => hne ?_
    exact (Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2
  have hfiberL : ∀ L ∈ L4,
      (P3.filter (fun q => line[ℝ, q.2.1, q.2.2.1] = L)).card =
        ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag,
          9 * (((L4.filter (fun M => bc.1 ∈ M)).card - 1) *
               ((L4.filter (fun M => bc.2 ∈ M)).card - 1)) := by
    intro L hL
    let PL := P3.filter (fun q => line[ℝ, q.2.1, q.2.2.1] = L)
    let offL := (S.filter (fun p => p ∈ L)).offDiag
    let F : ℝ² × ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun bc =>
      ((S.filter (fun a => a ≠ bc.1 ∧ line[ℝ, a, bc.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, bc.1] ≠ L)) ×ˢ
       (S.filter (fun d => d ≠ bc.2 ∧ line[ℝ, d, bc.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, d, bc.2] ≠ L))).image (fun ad => (ad.1, bc.1, bc.2, ad.2))
    have hPeq : PL = offL.biUnion F := by
      ext ⟨a, b, c', d⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_filter, PL, P3, offL, F]
      constructor
      · rintro ⟨⟨⟨haS, hbS, hc'S, hdS⟩, hab, hbc, hcd, hLab, hLbc, hLcd, h12, h23⟩, hLeq⟩
        refine ⟨(b, c'), ⟨⟨hbS, hLeq ▸ left_mem_affineSpan_pair ℝ b c'⟩,
          ⟨hc'S, hLeq ▸ right_mem_affineSpan_pair ℝ b c'⟩, hbc⟩, (a, d), ⟨?_, ?_⟩, rfl⟩
        · exact ⟨haS, hab, hLab, hLeq ▸ h12⟩
        · refine ⟨hdS, hcd.symm, ?_, ?_⟩
          · rwa [Set.pair_comm d c']
          · rw [Set.pair_comm d c', ← hLeq]; exact h23.symm
      · rintro ⟨⟨b', c''⟩, ⟨⟨hb'S, hb'L⟩, ⟨hc''S, hc''L⟩, hb'c''⟩, ⟨a', d'⟩,
          ⟨⟨ha'S, ha'b', hLa'b', hne1⟩, ⟨hd'S, hd'c'', hLd'c'', hne3⟩⟩, heq⟩
        have haeq : a' = a := congrArg (fun x : ℝ² × ℝ² × ℝ² × ℝ² => x.1) heq
        have hbeq : b' = b := congrArg (fun x : ℝ² × ℝ² × ℝ² × ℝ² => x.2.1) heq
        have hceq : c'' = c' := congrArg (fun x : ℝ² × ℝ² × ℝ² × ℝ² => x.2.2.1) heq
        have hdeq : d' = d := congrArg (fun x : ℝ² × ℝ² × ℝ² × ℝ² => x.2.2.2) heq
        rw [← haeq, ← hbeq, ← hceq, ← hdeq]
        have hL4' : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
          (four_lines_finite S).mem_toFinset.mp hL
        have eL : line[ℝ, b', c''] = L := line_eq_of_mem_of_mem hL4' hb'L hc''L hb'c''
        refine ⟨⟨⟨ha'S, hb'S, hc''S, hd'S⟩, ha'b', hb'c'', hd'c''.symm,
          hLa'b', eL ▸ hL4', ?_, eL ▸ hne1, ?_⟩, eL⟩
        · rwa [Set.pair_comm c'' d']
        · rw [eL, Set.pair_comm c'' d']; exact hne3.symm
    have hFdisj : Set.PairwiseDisjoint (offL : Set (ℝ² × ℝ²)) F := by
      intro p1 _ p2 _ hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      obtain ⟨ad1, _, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨ad2, _, heq⟩ := Finset.mem_image.mp hq2
      have h1 : p2.1 = p1.1 := congrArg (fun x : ℝ² × ℝ² × ℝ² × ℝ² => x.2.1) heq
      have h2 : p2.2 = p1.2 := congrArg (fun x : ℝ² × ℝ² × ℝ² × ℝ² => x.2.2.1) heq
      exact hne (Prod.ext h1.symm h2.symm)
    have hFcard : ∀ bc ∈ offL,
        (F bc).card = 9 * (((L4.filter (fun M => bc.1 ∈ M)).card - 1) *
                           ((L4.filter (fun M => bc.2 ∈ M)).card - 1)) := by
      intro bc hbc
      obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hbc
      obtain ⟨hbS, hbL⟩ := Finset.mem_filter.mp h1
      obtain ⟨hcS, hcL⟩ := Finset.mem_filter.mp h2
      have hinj : Function.Injective (fun ad : ℝ² × ℝ² => (ad.1, bc.1, bc.2, ad.2)) := by
        intro x y hxy
        exact Prod.ext (congrArg (fun z : ℝ² × ℝ² × ℝ² × ℝ² => z.1) hxy)
          (congrArg (fun z : ℝ² × ℝ² × ℝ² × ℝ² => z.2.2.2) hxy)
      dsimp only [F]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
        off_line_neighbors_card S hL hbS hbL, off_line_neighbors_card S hL hcS hcL]
      ring
    change PL.card = _
    rw [hPeq, Finset.card_biUnion hFdisj, Finset.sum_congr rfl hFcard]
  change P3.card = _
  rw [hpartL, Finset.card_biUnion hdisjL, Finset.sum_congr rfl hfiberL]
  simp_rw [← Finset.mul_sum]
  rfl

/-- Star-packing bridge: `|P₃(S)| ≤ 12 * |L₄(S)| * (|S| - 1)²`. -/
theorem p3_le_twelve_mul_lines_mul_sq (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card ≤
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard * (S.card - 1) ^ 2 := by
  have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = (four_lines_finite S).toFinset.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  rw [p3_card_eq_exact_sum S, hnc, Finset.mul_sum]
  let L4 := (four_lines_finite S).toFinset
  have hL : ∀ L ∈ L4,
      9 * ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag,
        (((L4.filter (fun M => bc.1 ∈ M)).card - 1) *
         ((L4.filter (fun M => bc.2 ∈ M)).card - 1)) ≤
      12 * (S.card - 1) ^ 2 := by
    intro L hL
    rw [Finset.mul_sum]
    have hbc : ∀ bc ∈ (S.filter (fun p => p ∈ L)).offDiag,
        9 * ((((L4.filter (fun M => bc.1 ∈ M)).card - 1) *
              ((L4.filter (fun M => bc.2 ∈ M)).card - 1))) ≤ (S.card - 1) ^ 2 := by
      intro bc hbc
      obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hbc
      have hbS : bc.1 ∈ S := (Finset.mem_filter.mp h1).1
      have hcS : bc.2 ∈ S := (Finset.mem_filter.mp h2).1
      have hst1 : 3 * (((L4.filter (fun M => bc.1 ∈ M)).card - 1)) ≤ S.card - 1 := by
        have := star_packing_bound S hbS; dsimp only [L4]; omega
      have hst2 : 3 * (((L4.filter (fun M => bc.2 ∈ M)).card - 1)) ≤ S.card - 1 := by
        have := star_packing_bound S hcS; dsimp only [L4]; omega
      calc 9 * (((L4.filter (fun M => bc.1 ∈ M)).card - 1) *
                ((L4.filter (fun M => bc.2 ∈ M)).card - 1))
          = (3 * ((L4.filter (fun M => bc.1 ∈ M)).card - 1)) *
            (3 * ((L4.filter (fun M => bc.2 ∈ M)).card - 1)) := by ring
        _ ≤ (S.card - 1) * (S.card - 1) := Nat.mul_le_mul hst1 hst2
        _ = (S.card - 1) ^ 2 := (sq _).symm
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 :=
      line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL)
    have hoff : (S.filter (fun p => p ∈ L)).offDiag.card = 12 := by
      rw [Finset.offDiag_card, hcard4]
    calc ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag,
          9 * (((L4.filter (fun M => bc.1 ∈ M)).card - 1) *
               ((L4.filter (fun M => bc.2 ∈ M)).card - 1))
        ≤ ∑ _bc ∈ (S.filter (fun p => p ∈ L)).offDiag, (S.card - 1) ^ 2 := Finset.sum_le_sum hbc
      _ = 12 * (S.card - 1) ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hoff]
  calc ∑ L ∈ L4,
        9 * ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag,
          (((L4.filter (fun M => bc.1 ∈ M)).card - 1) *
           ((L4.filter (fun M => bc.2 ∈ M)).card - 1))
      ≤ ∑ _L ∈ L4, 12 * (S.card - 1) ^ 2 := Finset.sum_le_sum hL
    _ = L4.card * (12 * (S.card - 1) ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 12 * L4.card * (S.card - 1) ^ 2 := by ring

/-- Unconditional global 3-path cap: `|P₃(S)| ≤ |S| * (|S| - 1)³`. -/
theorem p3_global_cap (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card ≤
    S.card * (S.card - 1) ^ 3 := by
  have h1 := p3_le_twelve_mul_lines_mul_sq S
  have h2 := twelve_mul_four_lines_le S
  calc _ ≤ 12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard * (S.card - 1) ^ 2 := h1
    _ ≤ (S.card * (S.card - 1)) * (S.card - 1) ^ 2 := Nat.mul_le_mul_right _ h2
    _ = S.card * (S.card - 1) ^ 3 := by ring

/-- Unconditional heavy-endpoint line extraction: whenever `0 < c`, `1 ≤ |S|`, and
`c * |S|⁴ ≤ |P₃(S)|`, at least `(c / 24) * |S|²` four-point lines carry two distinct endpoints
`b, c' ∈ S ∩ L` with `c * |S| ≤ 6 * deg₄(b)` and `c * |S| ≤ 6 * deg₄(c')`. -/
theorem heavy_endpoint_lines_extraction (S : Finset ℝ²) {c : ℝ} (hc : 0 < c) (hS : 1 ≤ S.card)
    (hdense : c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ)) :
    (c / 24) * (S.card : ℝ) ^ 2 ≤
      (((four_lines_finite S).toFinset.filter (fun L =>
        ∃ b ∈ S, ∃ c' ∈ S, b ≠ c' ∧ b ∈ L ∧ c' ∈ L ∧
          c * (S.card : ℝ) ≤ 6 * (((four_lines_finite S).toFinset.filter (fun M => b ∈ M)).card : ℝ) ∧
          c * (S.card : ℝ) ≤ 6 * (((four_lines_finite S).toFinset.filter (fun M => c' ∈ M)).card : ℝ))).card : ℝ) := by
  let L4 := (four_lines_finite S).toFinset
  let deg (b : ℝ²) : ℕ := (L4.filter (fun M => b ∈ M)).card
  let Lh := L4.filter (fun L =>
    ∃ b ∈ S, ∃ c' ∈ S, b ≠ c' ∧ b ∈ L ∧ c' ∈ L ∧
      c * (S.card : ℝ) ≤ 6 * (deg b : ℝ) ∧ c * (S.card : ℝ) ≤ 6 * (deg c' : ℝ))
  let Lr := L4 \ Lh
  let w (L : AffineSubspace ℝ ℝ²) : ℕ :=
    9 * ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag, (deg bc.1 - 1) * (deg bc.2 - 1)
  have hid : ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card = ∑ L ∈ L4, w L := by
    rw [p3_card_eq_exact_sum S, Finset.mul_sum]
  rw [hid] at hdense
  have hsub : Lh ⊆ L4 := Finset.filter_subset _ L4
  have hsplit : ((∑ L ∈ L4, w L : ℕ) : ℝ) =
      ∑ L ∈ Lh, (w L : ℝ) + ∑ L ∈ Lr, (w L : ℝ) := by
    rw [← Finset.sum_sdiff hsub, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, add_comm]
  have hLh_bound : ∑ L ∈ Lh, (w L : ℝ) ≤ 12 * (Lh.card : ℝ) * (S.card : ℝ) ^ 2 := by
    have hterm : ∀ L ∈ Lh, (w L : ℝ) ≤ 12 * (S.card : ℝ) ^ 2 := by
      intro L hL
      have hL4 : L ∈ L4 := hsub hL
      have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 :=
        line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL4)
      have hoff : (S.filter (fun p => p ∈ L)).offDiag.card = 12 := by
        rw [Finset.offDiag_card, hcard4]
      have hnat : w L ≤ 12 * S.card ^ 2 := by
        dsimp only [w]
        rw [Finset.mul_sum]
        calc ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag, 9 * ((deg bc.1 - 1) * (deg bc.2 - 1))
            ≤ ∑ _bc ∈ (S.filter (fun p => p ∈ L)).offDiag, S.card ^ 2 := by
              refine Finset.sum_le_sum fun bc hbc => ?_
              obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hbc
              have hst1 : 3 * (deg bc.1 - 1) ≤ S.card := by
                have := star_packing_bound S (Finset.mem_filter.mp h1).1; dsimp only [deg, L4]; omega
              have hst2 : 3 * (deg bc.2 - 1) ≤ S.card := by
                have := star_packing_bound S (Finset.mem_filter.mp h2).1; dsimp only [deg, L4]; omega
              calc 9 * ((deg bc.1 - 1) * (deg bc.2 - 1))
                  = (3 * (deg bc.1 - 1)) * (3 * (deg bc.2 - 1)) := by ring
                _ ≤ S.card * S.card := Nat.mul_le_mul hst1 hst2
                _ = S.card ^ 2 := (sq _).symm
          _ = 12 * S.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hoff]
      exact_mod_cast hnat
    calc ∑ L ∈ Lh, (w L : ℝ)
        ≤ ∑ _L ∈ Lh, 12 * (S.card : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = 12 * (Lh.card : ℝ) * (S.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hLr_bound : ∑ L ∈ Lr, (w L : ℝ) ≤ (c / 2) * (S.card : ℝ) ^ 4 := by
    have hterm : ∀ L ∈ Lr, (w L : ℝ) ≤ 6 * c * (S.card : ℝ) ^ 2 := by
      intro L hL
      have hL4 : L ∈ L4 := (Finset.mem_sdiff.mp hL).1
      have hnotLh : L ∉ Lh := (Finset.mem_sdiff.mp hL).2
      have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 :=
        line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL4)
      have hoff : (S.filter (fun p => p ∈ L)).offDiag.card = 12 := by
        rw [Finset.offDiag_card, hcard4]
      dsimp only [w]
      rw [Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
      calc ∑ bc ∈ (S.filter (fun p => p ∈ L)).offDiag,
            ((9 : ℕ) : ℝ) * (((deg bc.1 - 1) * (deg bc.2 - 1) : ℕ) : ℝ)
          ≤ ∑ _bc ∈ (S.filter (fun p => p ∈ L)).offDiag, (c / 2) * (S.card : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun bc hbc => ?_
            obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hbc
            obtain ⟨hbS, hbL⟩ := Finset.mem_filter.mp h1
            obtain ⟨hcS, hcL⟩ := Finset.mem_filter.mp h2
            have h3b : 3 * (deg bc.1 : ℝ) ≤ (S.card : ℝ) := by
              have := star_packing_bound S hbS
              have hle : 3 * deg bc.1 ≤ S.card := by dsimp only [deg, L4]; omega
              exact_mod_cast hle
            have h3c : 3 * (deg bc.2 : ℝ) ≤ (S.card : ℝ) := by
              have := star_packing_bound S hcS
              have hle : 3 * deg bc.2 ≤ S.card := by dsimp only [deg, L4]; omega
              exact_mod_cast hle
            have hsub1 : ((deg bc.1 - 1 : ℕ) : ℝ) ≤ (deg bc.1 : ℝ) := by exact_mod_cast Nat.sub_le _ 1
            have hsub2 : ((deg bc.2 - 1 : ℕ) : ℝ) ≤ (deg bc.2 : ℝ) := by exact_mod_cast Nat.sub_le _ 1
            have hnn1 : (0 : ℝ) ≤ ((deg bc.1 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hnn2 : (0 : ℝ) ≤ ((deg bc.2 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hnn3 : (0 : ℝ) ≤ (deg bc.1 : ℝ) := Nat.cast_nonneg _
            have hnn4 : (0 : ℝ) ≤ (deg bc.2 : ℝ) := Nat.cast_nonneg _
            have hprod_le : ((9 : ℕ) : ℝ) * (((deg bc.1 - 1) * (deg bc.2 - 1) : ℕ) : ℝ) ≤
                9 * (deg bc.1 : ℝ) * (deg bc.2 : ℝ) := by
              push_cast
              have := mul_le_mul hsub1 hsub2 hnn2 hnn3
              linarith
            have hsmall : 6 * (deg bc.1 : ℝ) ≤ c * (S.card : ℝ) ∨
                6 * (deg bc.2 : ℝ) ≤ c * (S.card : ℝ) := by
              by_contra hboth
              push Not at hboth
              exact hnotLh (Finset.mem_filter.mpr ⟨hL4, bc.1, hbS, bc.2, hcS, hne, hbL, hcL,
                hboth.1.le, hboth.2.le⟩)
            rcases hsmall with hsb | hsc
            · have hm := mul_le_mul hsb h3c (by positivity) (by positivity)
              have h1 : 9 * (deg bc.1 : ℝ) * (deg bc.2 : ℝ) ≤ (c / 2) * (S.card : ℝ) ^ 2 := by
                linarith [show 6 * (deg bc.1 : ℝ) * (3 * (deg bc.2 : ℝ)) =
                  2 * (9 * (deg bc.1 : ℝ) * (deg bc.2 : ℝ)) by ring,
                  show c * (S.card : ℝ) * (S.card : ℝ) = 2 * ((c / 2) * (S.card : ℝ) ^ 2) by ring]
              exact hprod_le.trans h1
            · have hm := mul_le_mul h3b hsc (by positivity) (by positivity)
              have h1 : 9 * (deg bc.1 : ℝ) * (deg bc.2 : ℝ) ≤ (c / 2) * (S.card : ℝ) ^ 2 := by
                linarith [show 3 * (deg bc.1 : ℝ) * (6 * (deg bc.2 : ℝ)) =
                  2 * (9 * (deg bc.1 : ℝ) * (deg bc.2 : ℝ)) by ring,
                  show (S.card : ℝ) * (c * (S.card : ℝ)) = 2 * ((c / 2) * (S.card : ℝ) ^ 2) by ring]
              exact hprod_le.trans h1
        _ = 6 * c * (S.card : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hoff]; push_cast; ring
    have hLr_le : (Lr.card : ℝ) ≤ (S.card : ℝ) ^ 2 / 12 := by
      have h1 : Lr.card ≤ L4.card := Finset.card_le_card Finset.sdiff_subset
      have h2 := twelve_mul_four_lines_le S
      have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = L4.card :=
        Set.ncard_eq_toFinset_card _ (four_lines_finite S)
      rw [hnc] at h2
      have h3 : 12 * Lr.card ≤ S.card ^ 2 := by
        have hSsub : S.card * (S.card - 1) ≤ S.card ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
        omega
      have h3R : (12 : ℝ) * (Lr.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast h3
      linarith
    calc ∑ L ∈ Lr, (w L : ℝ)
        ≤ ∑ _L ∈ Lr, 6 * c * (S.card : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = (Lr.card : ℝ) * (6 * c * (S.card : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S.card : ℝ) ^ 2 / 12) * (6 * c * (S.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hLr_le (by positivity)
      _ = (c / 2) * (S.card : ℝ) ^ 4 := by ring
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have htot : c * (S.card : ℝ) ^ 4 ≤
      12 * (Lh.card : ℝ) * (S.card : ℝ) ^ 2 + (c / 2) * (S.card : ℝ) ^ 4 := by
    linarith [hdense, hsplit, hLh_bound, hLr_bound]
  change (c / 24) * (S.card : ℝ) ^ 2 ≤ (Lh.card : ℝ)
  nlinarith [sq_pos_of_pos hSpos]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18.H2 := by
  intro hrain hcore c hc
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    have hcap := p3_global_cap S
    have hlt_nat : S.card * (S.card - 1) ^ 3 < S.card ^ 4 := by
      have h1 : S.card - 1 < S.card := Nat.sub_lt hS Nat.one_pos
      have h2 : (S.card - 1) ^ 3 < S.card ^ 3 := Nat.pow_lt_pow_left h1 (by omega)
      have h3 : S.card * (S.card - 1) ^ 3 < S.card * S.card ^ 3 := Nat.mul_lt_mul_of_pos_left h2 hS
      have h4 : S.card * S.card ^ 3 = S.card ^ 4 := by ring
      omega
    have hlt_real : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) < (S.card : ℝ) ^ 4 := by
      exact_mod_cast lt_of_le_of_lt hcap hlt_nat
    have hS4 : (S.card : ℝ) ^ 4 ≤ c * (S.card : ℝ) ^ 4 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card) 4]
    linarith
  · push Not at hc1
    let η : ℝ := c / 24
    have hη : 0 < η := by dsimp [η]; linarith
    have hη_lt : η < 1 / 24 := by dsimp [η]; linarith
    obtain ⟨N, hH2⟩ := hcore η hη hη_lt
    refine ⟨max N 1, fun S hS hnc => ?_⟩
    by_contra hnot
    push Not at hnot
    have hSN : N ≤ S.card := (le_max_left N 1).trans hS
    have hS1 : 1 ≤ S.card := (le_max_right N 1).trans hS
    let Lh := (four_lines_finite S).toFinset.filter (fun L =>
      ∃ b ∈ S, ∃ c' ∈ S, b ≠ c' ∧ b ∈ L ∧ c' ∈ L ∧
        c * (S.card : ℝ) ≤ 6 * (((four_lines_finite S).toFinset.filter (fun M => b ∈ M)).card : ℝ) ∧
        c * (S.card : ℝ) ≤ 6 * (((four_lines_finite S).toFinset.filter (fun M => c' ∈ M)).card : ℝ))
    have hLh_card : η * (S.card : ℝ) ^ 2 ≤ (Lh.card : ℝ) :=
      heavy_endpoint_lines_extraction S hc hS1 hnot
    have hLh_sub : ∀ L ∈ Lh, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL =>
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    obtain ⟨S0, S1, S2, S3, L', _, _, _, _, hL'sub, hSunion,
        hd01, hd02, hd03, hd12, hd13, hd23, h32, hL'rain⟩ := hrain S Lh hLh_sub
    have hL'prop : ∀ L ∈ L',
        L ∈ linesWithPointsFor 4 ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset ℝ²) : Set ℝ²) ∧
        (S0.filter (fun p => p ∈ L)).card = 1 ∧
        (S1.filter (fun p => p ∈ L)).card = 1 ∧
        (S2.filter (fun p => p ∈ L)).card = 1 ∧
        (S3.filter (fun p => p ∈ L)).card = 1 ∧
        ∃ b ∈ S0 ∪ S1 ∪ S2 ∪ S3, ∃ c' ∈ S0 ∪ S1 ∪ S2 ∪ S3, b ≠ c' ∧ b ∈ L ∧ c' ∈ L ∧
          η * ((S0 ∪ S1 ∪ S2 ∪ S3).card : ℝ) ≤
            (({M ∈ linesWithPointsFor 4 ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset ℝ²) : Set ℝ²) | b ∈ M}).ncard : ℝ) ∧
          η * ((S0 ∪ S1 ∪ S2 ∪ S3).card : ℝ) ≤
            (({M ∈ linesWithPointsFor 4 ((S0 ∪ S1 ∪ S2 ∪ S3 : Finset ℝ²) : Set ℝ²) | c' ∈ M}).ncard : ℝ) := by
      intro L hL
      rw [hSunion]
      have hLh_mem : L ∈ Lh := hL'sub hL
      obtain ⟨hL4, b, hbS, c', hc'S, hne, hbL, hc'L, hbdeg, hc'deg⟩ := Finset.mem_filter.mp hLh_mem
      obtain ⟨hr0, hr1, hr2, hr3⟩ := hL'rain L hL
      refine ⟨(four_lines_finite S).mem_toFinset.mp hL4, hr0, hr1, hr2, hr3,
        b, hbS, c', hc'S, hne, hbL, hc'L, ?_, ?_⟩
      · rw [deg_ncard_eq_filter_card S b]; dsimp [η]; linarith
      · rw [deg_ncard_eq_filter_card S c']; dsimp [η]; linarith
    have hlt := hH2 S0 S1 S2 S3 L' (hSunion ▸ hSN) hd01 hd02 hd03 hd12 hd13 hd23
      (hSunion ▸ hnc) (hSunion ▸ twelve_mul_four_lines_le S) hL'prop
    rw [hSunion] at hlt
    have h32R : (3 : ℝ) * (Lh.card : ℝ) ≤ 32 * (L'.card : ℝ) := by exact_mod_cast h32
    linarith

end OMA.R_Erdos101_erdos_101_R18_H2_R1
