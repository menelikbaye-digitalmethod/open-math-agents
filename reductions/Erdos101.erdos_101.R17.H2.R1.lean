import OMAReductions.R_Erdos101_erdos_101_R17

-- Reduction Erdos101.erdos_101.R17.H2.R1 of step Erdos101.erdos_101.R17.H2
-- Credit: @TheBarLab

/-!
# Exact 4-Star Quartic-Factorial Identity, Threshold Elimination, and Heavy-Center Extraction (`R17.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R17.H2` (vanishing density `o(|S|⁵)` of rich 4-stars of
four-point lines in a five-free planar point set `S ⊆ ℝ²`) by proving unconditionally:

1. **Exact 4-star degree-falling-quartic identity (`star4_card_eq_sum_deg`)**:
   Every ordered quadruple of pairwise distinct four-point lines `(L1, L2, L3, L4)` through a
   point `b ∈ S` determines `3^4 = 81` ordered quadruples `(a1, a2, a3, a4)` with
   `a_i ∈ (S ∩ L_i) \ {b}`, giving
   `|S₄(S)| = 81 * ∑ b ∈ S, deg₄(b) * (deg₄(b) - 1) * (deg₄(b) - 2) * (deg₄(b) - 3)`.
2. **Star-packing bound and unconditional `c ≥ 1` threshold elimination (`star_packing_bound`,
   `star4_global_cap`)**:
   Each `b ∈ S` satisfies `3 * deg₄(b) ≤ |S| - 1`, hence
   `|S₄(S)| ≤ |S| * (|S| - 1) * (|S| - 4) * (|S| - 7) * (|S| - 10) < |S|⁵`, closing the entire
   regime `1 ≤ c` unconditionally for all `1 ≤ |S|`.
3. **Exact incidence double counting and quadratic line-density bridge (`incidence_double_count`,
   `twelve_mul_four_lines_le`, `star4_le_twelve_mul_lines`)**:
   `∑ b ∈ S, deg₄(b) = 4 * |L₄(S)|`, `12 * |L₄(S)| ≤ |S| * (|S| - 1)`, and
   `|S₄(S)| ≤ 12 * (|S| - 1)³ * |L₄(S)|`, so `c * |S|⁵ ≤ |S₄(S)|` unconditionally forces
   `(c / 12) * |S|² ≤ |L₄(S)|`.
4. **Unconditional heavy-center extraction (`heavy_center_extraction`)**:
   Whenever `0 < c`, `1 ≤ |S|`, and `c * |S|⁵ ≤ |S₄(S)|`, the heavy-center set
   `H = {b ∈ S | c * |S| ≤ 6 * deg₄(b)}` automatically satisfies `(c / 2) * |S| ≤ |H|`.

This splits `OMA.R_Erdos101_erdos_101_R17.H2` cleanly into:
- `H1`: Two-center common-neighbor pencil extraction from a linear-size heavy-center set `H ⊆ S`;
- `H2`: Core impossibility of quadratic four-point line density (`η |S|² ≤ |L₄(S)|`) together
  with two distinct heavy centers `u ≠ v` sharing a linear-size common-neighbor pencil grid `T ⊆ S`.
-/

namespace OMA.R_Erdos101_erdos_101_R17_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Two-center common-neighbor pencil extraction: from a linear-size heavy-center subset `H ⊆ S`
in which every `b ∈ H` lies on at least `η * |S|` four-point lines, extract distinct centers
`u, v ∈ H` and a linear-size common-neighbor set `T ⊆ S` (`|T| ≥ ρ * |S|`) whose elements each
connect to `u` and `v` via distinct four-point lines. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ S H : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      H ⊆ S → η * (S.card : ℝ) ≤ (H.card : ℝ) →
      (∀ b ∈ H, η * (S.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ)) →
      ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ∃ T : Finset ℝ², T ⊆ S ∧ ρ * (S.card : ℝ) ≤ (T.card : ℝ) ∧
        ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
          line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, u, x] ≠ line[ℝ, v, x]

/-- Core: no large five-free configuration `S ⊆ ℝ²` with quadratic four-point line density
`η * |S|² ≤ |L₄(S)|` admits two distinct heavy centers `u, v ∈ S` sharing a linear-size
common-neighbor pencil grid `T ⊆ S`. -/
def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∃ N : ℕ,
    ∀ S T : Finset ℝ², ∀ u v : ℝ²,
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) →
      η * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      u ∈ S → v ∈ S → u ≠ v →
      η * (S.card : ℝ) ≤ (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | u ∈ L}).ncard : ℝ) →
      η * (S.card : ℝ) ≤ (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | v ∈ L}).ncard : ℝ) →
      T ⊆ S →
      (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x]) →
      (T.card : ℝ) < ρ * (S.card : ℝ)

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
    ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard =
      ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card := by
  have hset : ({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L} : Set (AffineSubspace ℝ ℝ²)) =
      (((four_lines_finite S).toFinset.filter (fun L => b ∈ L) : Finset (AffineSubspace ℝ ℝ²)) :
        Set (AffineSubspace ℝ ℝ²)) := by
    ext L
    simp [(four_lines_finite S).mem_toFinset]
  rw [hset, Set.ncard_coe_finset]

/-- Star-packing bound: distinct four-point lines through `b ∈ S` partition disjoint `3`-element
subsets of `S.erase b`, giving `3 * deg₄(b) ≤ |S| - 1`. -/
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
    have hb1 : b ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hb2 : b ∈ L2 := (Finset.mem_filter.mp hL2).2
    have e1 := line_eq_of_mem_of_mem h1 (Finset.mem_filter.mp hp1').2 hb1 hpb
    have e2 := line_eq_of_mem_of_mem h2 (Finset.mem_filter.mp hp2').2 hb2 hpb
    exact hne (e1.symm.trans e2)
  have hcard : ∀ L ∈ Lb, (fib L).card = 3 := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hbL : b ∈ L := (Finset.mem_filter.mp hL).2
    have hbm : b ∈ S.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hb, hbL⟩
    rw [Finset.card_erase_of_mem hbm, line_card_eq_four hL4]
  have hbi : (Lb.biUnion fib).card = 3 * Lb.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : (Lb.biUnion fib).card ≤ (S.erase b).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hb] at hle
  exact hle

/-- Exact incidence double counting: `∑ b ∈ S, deg₄(b) = 4 * |L₄(S)|`. -/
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

lemma mul_self_sub_self (k : ℕ) : k * k - k = k * (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

lemma card_distinct_triples {α : Type*} (T : Finset α) :
    ((T ×ˢ T ×ˢ T).filter (fun t : α × α × α =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card =
      T.card * (T.card - 1) * (T.card - 2) := by
  let D : Finset (α × α × α) :=
    (T ×ˢ T ×ˢ T).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hsum : D.card = ∑ x ∈ T, (D.filter (fun t => t.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)
  have hfib : ∀ x ∈ T, (D.filter (fun t => t.1 = x)).card = (T.card - 1) * (T.card - 2) := by
    intro x hx
    let E : Finset (α × α) := (T.erase x).offDiag
    have hbij : (D.filter (fun t => t.1 = x)).card = E.card := by
      refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htD, ht1⟩ := Finset.mem_filter.mp ht
        obtain ⟨htP, h12, h13, h23⟩ := Finset.mem_filter.mp htD
        obtain ⟨_, ht23⟩ := Finset.mem_product.mp htP
        obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp ht23
        rw [ht1] at h12 h13
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr ⟨h12.symm, hb2⟩,
          Finset.mem_erase.mpr ⟨h13.symm, hb3⟩, h23⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        exact Prod.ext ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm) heq
      · intro p hp
        obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
        obtain ⟨h1ne, hp1T⟩ := Finset.mem_erase.mp hp1
        obtain ⟨h2ne, hp2T⟩ := Finset.mem_erase.mp hp2
        exact ⟨(x, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hp1T, hp2T⟩⟩,
            h1ne.symm, h2ne.symm, hne⟩, rfl⟩, rfl⟩
    rw [hbij, Finset.offDiag_card (T.erase x), Finset.card_erase_of_mem hx,
      mul_self_sub_self (T.card - 1)]
    congr 1
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_assoc]

lemma card_distinct_quads {α : Type*} (T : Finset α) :
    ((T ×ˢ T ×ˢ T ×ˢ T).filter (fun q : α × α × α × α =>
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2)).card =
      T.card * (T.card - 1) * (T.card - 2) * (T.card - 3) := by
  let Q : Finset (α × α × α × α) :=
    (T ×ˢ T ×ˢ T ×ˢ T).filter (fun q =>
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2)
  have hsum : Q.card = ∑ x ∈ T, (Q.filter (fun q => q.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
  have hfib : ∀ x ∈ T,
      (Q.filter (fun q => q.1 = x)).card = (T.card - 1) * (T.card - 2) * (T.card - 3) := by
    intro x hx
    let D := ((T.erase x) ×ˢ (T.erase x) ×ˢ (T.erase x)).filter
      (fun t : α × α × α => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    have hbij : (Q.filter (fun q => q.1 = x)).card = D.card := by
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqQ, hq1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqP, h12, h13, h14, h23, h24, h34⟩ := Finset.mem_filter.mp hqQ
        obtain ⟨_, hP2⟩ := Finset.mem_product.mp hqP
        obtain ⟨hx2, hP3⟩ := Finset.mem_product.mp hP2
        obtain ⟨hx3, hx4⟩ := Finset.mem_product.mp hP3
        rw [hq1] at h12 h13 h14
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨h12.symm, hx2⟩, Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr ⟨h13.symm, hx3⟩, Finset.mem_erase.mpr ⟨h14.symm, hx4⟩⟩⟩,
          h23, h24, h34⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        exact Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) heq
      · intro t ht
        obtain ⟨htP, h23, h24, h34⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht2, ht34⟩ := Finset.mem_product.mp htP
        obtain ⟨ht3, ht4⟩ := Finset.mem_product.mp ht34
        obtain ⟨h2ne, hx2⟩ := Finset.mem_erase.mp ht2
        obtain ⟨h3ne, hx3⟩ := Finset.mem_erase.mp ht3
        obtain ⟨h4ne, hx4⟩ := Finset.mem_erase.mp ht4
        exact ⟨(x, t), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hx2, Finset.mem_product.mpr ⟨hx3, hx4⟩⟩⟩,
            h2ne.symm, h3ne.symm, h4ne.symm, h23, h24, h34⟩, rfl⟩, rfl⟩
    rw [hbij, card_distinct_triples (T.erase x), Finset.card_erase_of_mem hx]
    congr 1
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  ring

/-- Exact 4-star degree-falling-quartic identity:
`|S₄(S)| = 81 * ∑ b ∈ S, deg₄(b) * (deg₄(b) - 1) * (deg₄(b) - 2) * (deg₄(b) - 3)`. -/
theorem star4_card_eq_sum_deg (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card =
    81 * ∑ b ∈ S,
      ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card *
      (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 1) *
      (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 2) *
      (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 3) := by
  let L4 := (four_lines_finite S).toFinset
  let S4 : Finset (ℝ² × ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])
  have hsum_b : S4.card = ∑ b ∈ S, (S4.filter (fun q => q.1 = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun q hq => (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1)
  rw [hsum_b, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  let Lb := L4.filter (fun L => b ∈ L)
  let Quads := (Lb ×ˢ Lb ×ˢ Lb ×ˢ Lb).filter (fun ls :
      AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² =>
    ls.1 ≠ ls.2.1 ∧ ls.1 ≠ ls.2.2.1 ∧ ls.1 ≠ ls.2.2.2 ∧
    ls.2.1 ≠ ls.2.2.1 ∧ ls.2.1 ≠ ls.2.2.2 ∧ ls.2.2.1 ≠ ls.2.2.2)
  let proj : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² →
      AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² :=
    fun q => (line[ℝ, q.2.1, q.1], line[ℝ, q.2.2.1, q.1],
      line[ℝ, q.2.2.2.1, q.1], line[ℝ, q.2.2.2.2, q.1])
  have hsum_ls : (S4.filter (fun q => q.1 = b)).card =
      ∑ ls ∈ Quads, ((S4.filter (fun q => q.1 = b)).filter (fun q => proj q = ls)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun q hq => ?_)
    rcases q with ⟨b0, a1, a2, a3, a4⟩
    obtain ⟨hqS4, hb0⟩ := Finset.mem_filter.mp hq
    have hb0' : b0 = b := hb0
    rw [hb0'] at hqS4 ⊢
    obtain ⟨_, _, _, _, _, hL1, hL2, hL3, hL4, h12, h13, h14, h23, h24, h34⟩ :=
      Finset.mem_filter.mp hqS4
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_,
      Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩, h12, h13, h14, h23, h24, h34⟩
    · exact Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hL1,
        right_mem_affineSpan_pair ℝ a1 b⟩
    · exact Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hL2,
        right_mem_affineSpan_pair ℝ a2 b⟩
    · exact Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hL3,
        right_mem_affineSpan_pair ℝ a3 b⟩
    · exact Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hL4,
        right_mem_affineSpan_pair ℝ a4 b⟩
  have hfib_ls : ∀ ls ∈ Quads,
      ((S4.filter (fun q => q.1 = b)).filter (fun q => proj q = ls)).card = 81 := by
    intro ls hls
    rcases ls with ⟨L1, L2, L3, L4'⟩
    obtain ⟨hlsP, h12, h13, h14, h23, h24, h34⟩ := Finset.mem_filter.mp hls
    obtain ⟨hL1, hP2⟩ := Finset.mem_product.mp hlsP
    obtain ⟨hL2, hP3⟩ := Finset.mem_product.mp hP2
    obtain ⟨hL3, hL4'⟩ := Finset.mem_product.mp hP3
    have hL1m : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL1).1
    have hL2m : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL2).1
    have hL3m : L3 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL3).1
    have hL4m : L4' ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL4').1
    have hb1 : b ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hb2 : b ∈ L2 := (Finset.mem_filter.mp hL2).2
    have hb3 : b ∈ L3 := (Finset.mem_filter.mp hL3).2
    have hb4 : b ∈ L4' := (Finset.mem_filter.mp hL4').2
    let E1 := (S.filter (fun p => p ∈ L1)).erase b
    let E2 := (S.filter (fun p => p ∈ L2)).erase b
    let E3 := (S.filter (fun p => p ∈ L3)).erase b
    let E4 := (S.filter (fun p => p ∈ L4')).erase b
    have hbij : ((S4.filter (fun q => q.1 = b)).filter (fun q => proj q = (L1, L2, L3, L4'))).card =
        (E1 ×ˢ E2 ×ˢ E3 ×ˢ E4).card := by
      refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        rcases q with ⟨b0, a1, a2, a3, a4⟩
        obtain ⟨hqb, hproj⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqS4, hb0⟩ := Finset.mem_filter.mp hqb
        have hb0' : b0 = b := hb0
        rw [hb0'] at hqS4 hproj
        obtain ⟨hqP, ha1b, ha2b, ha3b, ha4b, _⟩ := Finset.mem_filter.mp hqS4
        obtain ⟨_, hP2'⟩ := Finset.mem_product.mp hqP
        obtain ⟨ha1S, hP3'⟩ := Finset.mem_product.mp hP2'
        obtain ⟨ha2S, hP4'⟩ := Finset.mem_product.mp hP3'
        obtain ⟨ha3S, ha4S⟩ := Finset.mem_product.mp hP4'
        simp only [proj, Prod.mk.injEq] at hproj
        rcases hproj with ⟨he1, he2, he3, he4⟩
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_,
          Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
        · exact Finset.mem_erase.mpr ⟨ha1b, Finset.mem_filter.mpr ⟨ha1S, he1 ▸ left_mem_affineSpan_pair ℝ a1 b⟩⟩
        · exact Finset.mem_erase.mpr ⟨ha2b, Finset.mem_filter.mpr ⟨ha2S, he2 ▸ left_mem_affineSpan_pair ℝ a2 b⟩⟩
        · exact Finset.mem_erase.mpr ⟨ha3b, Finset.mem_filter.mpr ⟨ha3S, he3 ▸ left_mem_affineSpan_pair ℝ a3 b⟩⟩
        · exact Finset.mem_erase.mpr ⟨ha4b, Finset.mem_filter.mpr ⟨ha4S, he4 ▸ left_mem_affineSpan_pair ℝ a4 b⟩⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 : q₁.1 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
        have h2 : q₂.1 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
        exact Prod.ext (h1.trans h2.symm) heq
      · rintro ⟨a1, a2, a3, a4⟩ ha
        obtain ⟨ha1, hP2'⟩ := Finset.mem_product.mp ha
        obtain ⟨ha2, hP3'⟩ := Finset.mem_product.mp hP2'
        obtain ⟨ha3, ha4⟩ := Finset.mem_product.mp hP3'
        obtain ⟨ha1b, ha1F⟩ := Finset.mem_erase.mp ha1
        obtain ⟨ha2b, ha2F⟩ := Finset.mem_erase.mp ha2
        obtain ⟨ha3b, ha3F⟩ := Finset.mem_erase.mp ha3
        obtain ⟨ha4b, ha4F⟩ := Finset.mem_erase.mp ha4
        obtain ⟨ha1S, ha1L⟩ := Finset.mem_filter.mp ha1F
        obtain ⟨ha2S, ha2L⟩ := Finset.mem_filter.mp ha2F
        obtain ⟨ha3S, ha3L⟩ := Finset.mem_filter.mp ha3F
        obtain ⟨ha4S, ha4L⟩ := Finset.mem_filter.mp ha4F
        have e1 : line[ℝ, a1, b] = L1 := line_eq_of_mem_of_mem hL1m ha1L hb1 ha1b
        have e2 : line[ℝ, a2, b] = L2 := line_eq_of_mem_of_mem hL2m ha2L hb2 ha2b
        have e3 : line[ℝ, a3, b] = L3 := line_eq_of_mem_of_mem hL3m ha3L hb3 ha3b
        have e4 : line[ℝ, a4, b] = L4' := line_eq_of_mem_of_mem hL4m ha4L hb4 ha4b
        refine ⟨(b, a1, a2, a3, a4), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨ha1S, Finset.mem_product.mpr
            ⟨ha2S, Finset.mem_product.mpr ⟨ha3S, ha4S⟩⟩⟩⟩,
            ha1b, ha2b, ha3b, ha4b,
            e1 ▸ hL1m, e2 ▸ hL2m, e3 ▸ hL3m, e4 ▸ hL4m,
            by rw [e1, e2]; exact h12, by rw [e1, e3]; exact h13, by rw [e1, e4]; exact h14,
            by rw [e2, e3]; exact h23, by rw [e2, e4]; exact h24, by rw [e3, e4]; exact h34⟩,
          rfl⟩, ?_⟩, rfl⟩
        simp only [proj, e1, e2, e3, e4]
    have hE1 : E1.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hb1⟩), line_card_eq_four hL1m]
    have hE2 : E2.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hb2⟩), line_card_eq_four hL2m]
    have hE3 : E3.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hb3⟩), line_card_eq_four hL3m]
    have hE4 : E4.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hb4⟩), line_card_eq_four hL4m]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product, hE1, hE2, hE3, hE4]
  rw [hsum_ls, Finset.sum_congr rfl hfib_ls, Finset.sum_const, smul_eq_mul,
    card_distinct_quads Lb]
  ring

/-- Sharp global falling-quartic cap:
`|S₄(S)| ≤ |S| * (|S| - 1) * (|S| - 4) * (|S| - 7) * (|S| - 10) < |S|⁵`,
unconditionally eliminating `c ≥ 1`. -/
theorem star4_global_cap (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card ≤
    S.card * (S.card - 1) * (S.card - 4) * (S.card - 7) * (S.card - 10) := by
  rw [star4_card_eq_sum_deg S, Finset.mul_sum]
  calc
    ∑ b ∈ S, 81 *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 1) *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 2) *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 3))
      ≤ ∑ _b ∈ S, (S.card - 1) * (S.card - 4) * (S.card - 7) * (S.card - 10) := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        let d := ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card
        have hd : 3 * d ≤ S.card - 1 := star_packing_bound S hb
        have h0 : 3 * d ≤ S.card - 1 := hd
        have h1 : 3 * (d - 1) ≤ S.card - 4 := by omega
        have h2 : 3 * (d - 2) ≤ S.card - 7 := by omega
        have h3 : 3 * (d - 3) ≤ S.card - 10 := by omega
        have hmul : (3 * d) * (3 * (d - 1)) * (3 * (d - 2)) * (3 * (d - 3)) ≤
            (S.card - 1) * (S.card - 4) * (S.card - 7) * (S.card - 10) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
        have h81 : 81 * (d * (d - 1) * (d - 2) * (d - 3)) =
            (3 * d) * (3 * (d - 1)) * (3 * (d - 2)) * (3 * (d - 3)) := by ring
        rw [h81]
        exact hmul
    _ = S.card * (S.card - 1) * (S.card - 4) * (S.card - 7) * (S.card - 10) := by
        rw [Finset.sum_const, smul_eq_mul]
        ring

/-- Quadratic line-density bridge: `|S₄(S)| ≤ 12 * (|S| - 1)³ * |L₄(S)|`. -/
theorem star4_le_twelve_mul_lines (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card ≤
    12 * (S.card - 1) ^ 3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  rw [star4_card_eq_sum_deg S, Finset.mul_sum,
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
  calc
    ∑ b ∈ S, 81 *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 1) *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 2) *
        (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 3))
      ≤ ∑ b ∈ S, (3 * (S.card - 1) ^ 3) *
          ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        let d := ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card
        have hd : 3 * d ≤ S.card - 1 := star_packing_bound S hb
        have h1 : 3 * (d - 1) ≤ S.card - 1 := by omega
        have h2 : 3 * (d - 2) ≤ S.card - 1 := by omega
        have h3 : 3 * (d - 3) ≤ S.card - 1 := by omega
        have hmul : (3 * (d - 1)) * (3 * (d - 2)) * (3 * (d - 3)) ≤ (S.card - 1) ^ 3 := by
          have h := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          simpa [pow_three, mul_assoc] using h
        have h81 : 81 * (d * (d - 1) * (d - 2) * (d - 3)) =
            3 * ((3 * (d - 1)) * (3 * (d - 2)) * (3 * (d - 3))) * d := by ring
        rw [h81]
        have hstep : 3 * ((3 * (d - 1)) * (3 * (d - 2)) * (3 * (d - 3))) ≤ 3 * (S.card - 1) ^ 3 :=
          Nat.mul_le_mul_left 3 hmul
        exact Nat.mul_le_mul_right d hstep
    _ = (3 * (S.card - 1) ^ 3) * ∑ b ∈ S,
          ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card := by
        rw [← Finset.mul_sum]
    _ = 12 * (S.card - 1) ^ 3 * (four_lines_finite S).toFinset.card := by
        rw [incidence_double_count S]
        ring

/-- Unconditional heavy-center extraction: whenever `0 < c`, `1 ≤ |S|`, and `c * |S|⁵ ≤ |S₄(S)|`,
the heavy-center subset `H = {b ∈ S | c * |S| ≤ 6 * deg₄(b)}` has size `(c / 2) * |S| ≤ |H|`. -/
theorem heavy_center_extraction {S : Finset ℝ²} {c : ℝ}
    (hc : 0 < c) (hS : 1 ≤ S.card)
    (hstar : c * (S.card : ℝ) ^ 5 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ)) :
    ∃ H : Finset ℝ², H ⊆ S ∧ (c / 2) * (S.card : ℝ) ≤ (H.card : ℝ) ∧
      ∀ b ∈ H, (c / 6) * (S.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ) := by
  let deg : ℝ² → ℕ := fun b => ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card
  let H : Finset ℝ² := S.filter (fun b => c * (S.card : ℝ) ≤ 6 * (deg b : ℝ))
  have hHsub : H ⊆ S := Finset.filter_subset _ S
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hdeg_cap : ∀ b ∈ S, (3 : ℝ) * (deg b : ℝ) ≤ (S.card : ℝ) := by
    intro b hb
    have hnat : 3 * deg b ≤ S.card := (star_packing_bound S hb).trans (Nat.sub_le _ _)
    exact_mod_cast hnat
  have hstar_le_sum4 : c * (S.card : ℝ) ^ 5 ≤ ∑ b ∈ S, ((3 : ℝ) * (deg b : ℝ)) ^ 4 := by
    rw [star4_card_eq_sum_deg S] at hstar
    have hterm_nat : ∑ b ∈ S, deg b * (deg b - 1) * (deg b - 2) * (deg b - 3) ≤
        ∑ b ∈ S, deg b ^ 4 := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      have h1 : deg b - 1 ≤ deg b := Nat.sub_le _ _
      have h2 : deg b - 2 ≤ deg b := Nat.sub_le _ _
      have h3 : deg b - 3 ≤ deg b := Nat.sub_le _ _
      calc
        deg b * (deg b - 1) * (deg b - 2) * (deg b - 3)
          ≤ deg b * deg b * deg b * deg b :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3
        _ = deg b ^ 4 := by ring
    have hnat81 : 81 * ∑ b ∈ S, deg b * (deg b - 1) * (deg b - 2) * (deg b - 3) ≤
        81 * ∑ b ∈ S, deg b ^ 4 := Nat.mul_le_mul_left 81 hterm_nat
    have hreal : ((81 * ∑ b ∈ S, deg b * (deg b - 1) * (deg b - 2) * (deg b - 3) : ℕ) : ℝ) ≤
        ∑ b ∈ S, ((3 : ℝ) * (deg b : ℝ)) ^ 4 := by
      have h1 : ((81 * ∑ b ∈ S, deg b * (deg b - 1) * (deg b - 2) * (deg b - 3) : ℕ) : ℝ) ≤
          ((81 * ∑ b ∈ S, deg b ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat81
      have h2 : ((81 * ∑ b ∈ S, deg b ^ 4 : ℕ) : ℝ) = ∑ b ∈ S, ((3 : ℝ) * (deg b : ℝ)) ^ 4 := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        ring
      exact h1.trans h2.le
    exact hstar.trans hreal
  have hsplit : ∑ b ∈ S, ((3 : ℝ) * (deg b : ℝ)) ^ 4 =
      (∑ b ∈ H, ((3 : ℝ) * (deg b : ℝ)) ^ 4) +
      (∑ b ∈ S \ H, ((3 : ℝ) * (deg b : ℝ)) ^ 4) := by
    rw [add_comm, Finset.sum_sdiff hHsub]
  have hHsum : ∑ b ∈ H, ((3 : ℝ) * (deg b : ℝ)) ^ 4 ≤ (H.card : ℝ) * (S.card : ℝ) ^ 4 := by
    calc
      ∑ b ∈ H, ((3 : ℝ) * (deg b : ℝ)) ^ 4 ≤ ∑ _b ∈ H, (S.card : ℝ) ^ 4 := by
        refine Finset.sum_le_sum (fun b hb => ?_)
        exact pow_le_pow_left₀ (by positivity) (hdeg_cap b (hHsub hb)) 4
      _ = (H.card : ℝ) * (S.card : ℝ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlight_sum : ∑ b ∈ S \ H, ((3 : ℝ) * (deg b : ℝ)) ^ 4 ≤
      (c / 2) * (S.card : ℝ) ^ 5 := by
    have hlight_term : ∀ b ∈ S \ H,
        ((3 : ℝ) * (deg b : ℝ)) ^ 4 ≤ (c / 2) * (S.card : ℝ) ^ 4 := by
      intro b hb
      obtain ⟨hbS, hbnotH⟩ := Finset.mem_sdiff.mp hb
      have hlt : 6 * (deg b : ℝ) < c * (S.card : ℝ) := by
        by_contra hge
        exact hbnotH (Finset.mem_filter.mpr ⟨hbS, not_lt.mp hge⟩)
      have h1 : (3 : ℝ) * (deg b : ℝ) ≤ (c / 2) * (S.card : ℝ) := by linarith
      have h3 : ((3 : ℝ) * (deg b : ℝ)) ^ 3 ≤ (S.card : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (hdeg_cap b hbS) 3
      have hprod := mul_le_mul h1 h3 (by positivity) (by positivity)
      have hl : ((3 : ℝ) * (deg b : ℝ)) ^ 4 =
          ((3 : ℝ) * (deg b : ℝ)) * ((3 : ℝ) * (deg b : ℝ)) ^ 3 := by ring
      have hr : (c / 2) * (S.card : ℝ) * (S.card : ℝ) ^ 3 = (c / 2) * (S.card : ℝ) ^ 4 := by ring
      linarith
    have hsdiff_le : ((S \ H).card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    calc
      ∑ b ∈ S \ H, ((3 : ℝ) * (deg b : ℝ)) ^ 4 ≤ ∑ _b ∈ S \ H, ((c / 2) * (S.card : ℝ) ^ 4) :=
        Finset.sum_le_sum hlight_term
      _ = ((S \ H).card : ℝ) * ((c / 2) * (S.card : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * ((c / 2) * (S.card : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hsdiff_le (by positivity)
      _ = (c / 2) * (S.card : ℝ) ^ 5 := by ring
  have hH_card : (c / 2) * (S.card : ℝ) ≤ (H.card : ℝ) := by
    have h4pos : (0 : ℝ) < (S.card : ℝ) ^ 4 := pow_pos hSpos 4
    have hcomb : ((c / 2) * (S.card : ℝ)) * (S.card : ℝ) ^ 4 ≤
        (H.card : ℝ) * (S.card : ℝ) ^ 4 := by linarith
    exact le_of_mul_le_mul_right hcomb h4pos
  refine ⟨H, hHsub, hH_card, fun b hb => ?_⟩
  rw [deg_ncard_eq_filter_card S b]
  have hcond : c * (S.card : ℝ) ≤ 6 * (deg b : ℝ) := (Finset.mem_filter.mp hb).2
  change (c / 6) * (S.card : ℝ) ≤ (deg b : ℝ)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R17.H2 := by
  intro hextract hcore c hc
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    have hcap := star4_global_cap S
    have hlt_nat : S.card * (S.card - 1) * (S.card - 4) * (S.card - 7) * (S.card - 10) <
        S.card ^ 5 := by
      have h1 : S.card - 1 < S.card := by omega
      have h2 : S.card - 4 ≤ S.card := Nat.sub_le _ _
      have h3 : S.card - 7 ≤ S.card := Nat.sub_le _ _
      have h4 : S.card - 10 ≤ S.card := Nat.sub_le _ _
      have ha : S.card * (S.card - 1) < S.card * S.card :=
        Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have hb : S.card * (S.card - 1) * (S.card - 4) < S.card * S.card * S.card :=
        (Nat.mul_le_mul_left _ h2).trans_lt (Nat.mul_lt_mul_of_pos_right ha (by omega))
      have hd : S.card * (S.card - 1) * (S.card - 4) * (S.card - 7) <
          S.card * S.card * S.card * S.card :=
        (Nat.mul_le_mul_left _ h3).trans_lt (Nat.mul_lt_mul_of_pos_right hb (by omega))
      calc
        S.card * (S.card - 1) * (S.card - 4) * (S.card - 7) * (S.card - 10)
          ≤ S.card * (S.card - 1) * (S.card - 4) * (S.card - 7) * S.card :=
            Nat.mul_le_mul_left _ h4
        _ < S.card * S.card * S.card * S.card * S.card := Nat.mul_lt_mul_of_pos_right hd (by omega)
        _ = S.card ^ 5 := by ring
    have hlt_real : (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ) < (S.card : ℝ) ^ 5 := by
      exact_mod_cast lt_of_le_of_lt hcap hlt_nat
    have h5nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 5 := by positivity
    nlinarith
  · let η : ℝ := c / 12
    have hη : 0 < η := by positivity
    obtain ⟨ρ, hρ, N1, hN1⟩ := hextract η hη
    obtain ⟨N2, hN2⟩ := hcore η ρ hη hρ
    refine ⟨max (max N1 N2) 1, fun S hSN hnc => ?_⟩
    by_contra hnotlt
    have hstar : c * (S.card : ℝ) ^ 5 ≤
        (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
          let (b, a1, a2, a3, a4) := q
          a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
          line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
          line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
          line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
          line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
          line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
          line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ) := not_lt.mp hnotlt
    have hS1 : 1 ≤ S.card := (le_max_right _ _).trans hSN
    have hSN1 : N1 ≤ S.card := ((le_max_left _ _).trans (le_max_left _ _)).trans hSN
    have hSN2 : N2 ≤ S.card := ((le_max_right _ _).trans (le_max_left _ _)).trans hSN
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
    have hlines_dense : η * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
      have hbridge_nat := star4_le_twelve_mul_lines S
      have hsub_le : (S.card - 1) ^ 3 ≤ S.card ^ 3 :=
        Nat.pow_le_pow_left (Nat.sub_le S.card 1) 3
      have hnat2 : 12 * (S.card - 1) ^ 3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
          12 * S.card ^ 3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hsub_le)
      have hbridge : (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
          let (b, a1, a2, a3, a4) := q
          a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
          line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
          line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
          line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
          line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
          line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
          line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ) ≤
          12 * (S.card : ℝ) ^ 3 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
        exact_mod_cast hbridge_nat.trans hnat2
      have hle5 : c * (S.card : ℝ) ^ 5 ≤
          12 * (S.card : ℝ) ^ 3 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) :=
        hstar.trans hbridge
      have hmul : (η * (S.card : ℝ) ^ 2) * (12 * (S.card : ℝ) ^ 3) ≤
          ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) * (12 * (S.card : ℝ) ^ 3) := by
        dsimp [η]
        linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    obtain ⟨H, hHsub, hHcard, hHdeg⟩ := heavy_center_extraction hc hS1 hstar
    have hHcard_η : η * (S.card : ℝ) ≤ (H.card : ℝ) := by
      dsimp [η]; linarith
    have hHdeg_η : ∀ b ∈ H, η * (S.card : ℝ) ≤
        (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | b ∈ L}).ncard : ℝ) := by
      intro b hb
      have h := hHdeg b hb
      dsimp [η]
      linarith
    obtain ⟨u, huH, v, hvH, huv, T, hTS, hTcard, hTprop⟩ :=
      hN1 S H hSN1 hnc hHsub hHcard_η hHdeg_η
    have hlt := hN2 S T u v hSN2 hnc (twelve_mul_four_lines_le S) hlines_dense
      (hHsub huH) (hHsub hvH) huv (hHdeg_η u huH) (hHdeg_η v hvH) hTS hTprop
    linarith

end OMA.R_Erdos101_erdos_101_R17_H2_R1
