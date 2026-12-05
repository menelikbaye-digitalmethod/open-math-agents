import OMAReductions.R_Erdos101_erdos_101_R14

-- Reduction Erdos101.erdos_101.R14.H2.R1 of step Erdos101.erdos_101.R14.H2
-- Credit: @TheBarLab

/-!
# Complete-Quadrilateral Rigidity, Threshold Elimination, Heavy Diagonal Pair Extraction, and Projective Grid-Chart Reduction (`R14.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R14.H2` (vanishing density `o(|S|⁴)` of nondegenerate 4-cycles
of four-point lines in a five-free planar set `S ⊆ ℝ²`) by proving unconditionally:

1. **Complete-quadrilateral opposite-side distinctness (`q4_opposite_sides_ne`)**:
   Every nondegenerate 4-cycle `(a, b, c', d)` of four-point lines has pairwise distinct opposite
   sides `line[ℝ, a, b] ≠ line[ℝ, c', d]` and `line[ℝ, b, c'] ≠ line[ℝ, d, a]`.
2. **Opposite-side pair bound and unconditional `c ≥ 1` threshold elimination
   (`q4_card_le_144_mul_lines_offDiag`, `twelve_mul_four_lines_le`, `q4_global_cap`)**:
   `|Q₄(S)| ≤ 144 * |L₄(S)| * (|L₄(S)| - 1)` and `12 * |L₄(S)| ≤ |S| * (|S| - 1)`, yielding
   `|Q₄(S)| ≤ (|S| * (|S| - 1))² < |S|⁴` (eliminating all `c ≥ 1` unconditionally) and forcing
   `(c / 12) * |S|² ≤ |L₄(S)|` whenever `c * |S|⁴ ≤ |Q₄(S)|`.
3. **Diagonal codegree bound and heavy diagonal pair extraction
   (`q4_card_le_sum_codegree`, `exists_heavy_diagonal_pair`)**:
   Every `(a, b, c', d) ∈ Q₄(S)` places `(b, d)` in the off-diagonal of the common 4-line neighbor
   set `N(a, c')`, yielding `|Q₄(S)| ≤ ∑_{(u,v) ∈ S.offDiag} |N(u,v)| * (|N(u,v)| - 1)`.
   Hence `c * |S|⁴ ≤ |Q₄(S)|` forces a pair of distinct centers `u, v ∈ S` whose common 4-line
   neighbor set `T = N(u, v)` satisfies `c * |S| ≤ |T|`.

This splits `OMA.R_Erdos101_erdos_101_R14.H2` cleanly into:
- `H1`: Projective-to-affine two-center chart theorem sending `(u, v)` to the coordinate axes at
  infinity, mapping `S \ line[u, v]` to an affine set `P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3`,
  affine-line cap `≤ 4`, core `T' ⊆ P` (`|T| ≤ |T'| + 4`) of 3-row/3-column grid points, and
  at least `|L₄(S)| - 4 * |S|` four-point non-vertical affine lines `L`;
- `H2`: Impossibility of `η * |P|²` four-point non-vertical affine lines on a large five-free
  affine set `P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`.
-/

namespace OMA.R_Erdos101_erdos_101_R14_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem: sending distinct centers `u, v ∈ S` to infinity
along the horizontal and vertical directions maps `S \ line[u, v]` to an affine configuration
`(P, T', L)` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column core
`T' ⊆ P`, and `|L₄(S)| ≤ |L| + 4 * |S|`. -/
def H1 : Prop :=
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3)

/-- Core: subquadratic sparsity of four-point non-vertical affine lines on five-free planar sets
with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P T' L : Finset (ℝ × ℝ),
      N ≤ P.card →
      T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (L.card : ℝ) < η * (P.card : ℝ) ^ 2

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

/-- Complete-quadrilateral opposite-side distinctness: in any nondegenerate 4-cycle `(a, b, c', d)`
of four-point lines, opposite sides are automatically distinct. -/
theorem q4_opposite_sides_ne' {S : Finset ℝ²} {a b c' d : ℝ²}
    (hab : a ≠ b) (hbc : b ≠ c')
    (hLab : line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hLbc : line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h12 : line[ℝ, a, b] ≠ line[ℝ, b, c']) :
    line[ℝ, a, b] ≠ line[ℝ, c', d] ∧ line[ℝ, b, c'] ≠ line[ℝ, d, a] := by
  constructor
  · intro heq
    have hb : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
    have hc : c' ∈ line[ℝ, a, b] := heq ▸ left_mem_affineSpan_pair ℝ c' d
    exact h12 (line_eq_of_mem_of_mem hLab hb hc hbc).symm
  · intro heq
    have ha : a ∈ line[ℝ, b, c'] := heq ▸ right_mem_affineSpan_pair ℝ d a
    have hb : b ∈ line[ℝ, b, c'] := left_mem_affineSpan_pair ℝ b c'
    exact h12 (line_eq_of_mem_of_mem hLbc ha hb hab)

/-- Opposite-side pair bound: `|Q₄(S)| ≤ 144 * |L₄(S)| * (|L₄(S)| - 1)`. -/
theorem q4_card_le_144_mul_lines_offDiag (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
      line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
      line[ℝ, d, a] ≠ line[ℝ, a, b])).card ≤
    144 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard *
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard - 1) := by
  let L4 := (four_lines_finite S).toFinset
  let Q4 := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (a, b, c', d) := q
    a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
    line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
    line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
    line[ℝ, d, a] ≠ line[ℝ, a, b])
  let F : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    fun LL =>
      (((S.filter (fun p => p ∈ LL.1)).offDiag) ×ˢ ((S.filter (fun p => p ∈ LL.2)).offDiag)).image
        (fun p => (p.1.1, p.1.2, p.2.1, p.2.2))
  have hsub : Q4 ⊆ L4.offDiag.biUnion F := by
    intro ⟨a, b, c', d⟩ hq
    simp only [Q4, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨haS, hbS, hc'S, hdS⟩, hab, hbc, hcd, _, _, _, hLab, hLbc, hLcd, _, h12, _, _, _⟩ := hq
    have hopp : line[ℝ, a, b] ≠ line[ℝ, c', d] :=
      (q4_opposite_sides_ne' hab hbc hLab hLbc h12).1
    refine Finset.mem_biUnion.mpr ⟨(line[ℝ, a, b], line[ℝ, c', d]), ?_, ?_⟩
    · exact Finset.mem_offDiag.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hLab,
        (four_lines_finite S).mem_toFinset.mpr hLcd, hopp⟩
    · refine Finset.mem_image.mpr ⟨((a, b), (c', d)), ?_, rfl⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨haS, left_mem_affineSpan_pair ℝ a b⟩,
          Finset.mem_filter.mpr ⟨hbS, right_mem_affineSpan_pair ℝ a b⟩, hab⟩,
         Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hc'S, left_mem_affineSpan_pair ℝ c' d⟩,
          Finset.mem_filter.mpr ⟨hdS, right_mem_affineSpan_pair ℝ c' d⟩, hcd⟩⟩
  have hFcard : ∀ LL ∈ L4.offDiag, (F LL).card ≤ 144 := by
    intro LL hLL
    obtain ⟨hL1, hL2, _⟩ := Finset.mem_offDiag.mp hLL
    have hc1 : (S.filter (fun p => p ∈ LL.1)).card = 4 :=
      line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL1)
    have hc2 : (S.filter (fun p => p ∈ LL.2)).card = 4 :=
      line_card_eq_four ((four_lines_finite S).mem_toFinset.mp hL2)
    calc (F LL).card
        ≤ (((S.filter (fun p => p ∈ LL.1)).offDiag) ×ˢ
            ((S.filter (fun p => p ∈ LL.2)).offDiag)).card := Finset.card_image_le
      _ = (S.filter (fun p => p ∈ LL.1)).offDiag.card *
            (S.filter (fun p => p ∈ LL.2)).offDiag.card := Finset.card_product _ _
      _ = 144 := by rw [Finset.offDiag_card, Finset.offDiag_card, hc1, hc2]
  have hnc : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = L4.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  have hoff : L4.offDiag.card = L4.card * (L4.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : L4.card with
    | zero => simp
    | succ m => simp [Nat.mul_succ]
  rw [hnc]
  calc Q4.card
      ≤ (L4.offDiag.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ LL ∈ L4.offDiag, (F LL).card := Finset.card_biUnion_le
    _ ≤ ∑ _LL ∈ L4.offDiag, 144 := Finset.sum_le_sum hFcard
    _ = L4.offDiag.card * 144 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 144 * L4.card * (L4.card - 1) := by rw [hoff]; ring

/-- Unconditional global cap: `|Q₄(S)| ≤ (|S| * (|S| - 1))²`. -/
theorem q4_global_cap (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
      line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
      line[ℝ, d, a] ≠ line[ℝ, a, b])).card ≤
    (S.card * (S.card - 1)) ^ 2 := by
  have h1 := q4_card_le_144_mul_lines_offDiag S
  have h2 := twelve_mul_four_lines_le S
  set L := (linesWithPointsFor 4 (S : Set ℝ²)).ncard
  have h3 : 144 * L * (L - 1) ≤ (12 * L) ^ 2 := by
    have hsub : L - 1 ≤ L := Nat.sub_le L 1
    calc 144 * L * (L - 1)
        ≤ 144 * L * L := Nat.mul_le_mul_left (144 * L) hsub
      _ = (12 * L) ^ 2 := by ring
  have h4 : (12 * L) ^ 2 ≤ (S.card * (S.card - 1)) ^ 2 := Nat.pow_le_pow_left h2 2
  exact h1.trans (h3.trans h4)

/-- Diagonal codegree upper bound: `|Q₄(S)| ≤ ∑_{(u,v) ∈ S.offDiag} |N(u, v)| * (|N(u, v)| - 1)`. -/
theorem q4_card_le_sum_codegree (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
      line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
      line[ℝ, d, a] ≠ line[ℝ, a, b])).card ≤
    ∑ uv ∈ S.offDiag,
      (S.filter (fun x => x ≠ uv.1 ∧ x ≠ uv.2 ∧
        line[ℝ, uv.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, uv.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, uv.1, x] ≠ line[ℝ, uv.2, x])).card *
      ((S.filter (fun x => x ≠ uv.1 ∧ x ≠ uv.2 ∧
        line[ℝ, uv.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, uv.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, uv.1, x] ≠ line[ℝ, uv.2, x])).card - 1) := by
  let Q4 := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (a, b, c', d) := q
    a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
    line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
    line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
    line[ℝ, d, a] ≠ line[ℝ, a, b])
  let N (u v : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x])
  let G : ℝ² × ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
    fun uv => (N uv.1 uv.2).offDiag.image (fun bd => (uv.1, bd.1, uv.2, bd.2))
  have hsub : Q4 ⊆ S.offDiag.biUnion G := by
    intro ⟨a, b, c', d⟩ hq
    simp only [Q4, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨haS, hbS, hc'S, hdS⟩, hab, hbc, hcd, hda, hac, hbd, hLab, hLbc, hLcd, hLda,
      h12, _, h34, _⟩ := hq
    refine Finset.mem_biUnion.mpr ⟨(a, c'), Finset.mem_offDiag.mpr ⟨haS, hc'S, hac⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨(b, d), Finset.mem_offDiag.mpr ⟨?_, ?_, hbd⟩, rfl⟩
    · refine Finset.mem_filter.mpr ⟨hbS, hab.symm, hbc, hLab, ?_, ?_⟩
      · rwa [Set.pair_comm c' b]
      · rw [Set.pair_comm c' b]; exact h12
    · refine Finset.mem_filter.mpr ⟨hdS, hda, hcd.symm, ?_, hLcd, ?_⟩
      · rwa [Set.pair_comm a d]
      · rw [Set.pair_comm a d]; exact h34.symm
  have hGcard : ∀ uv ∈ S.offDiag, (G uv).card ≤ (N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) := by
    intro uv _
    have hoff : (N uv.1 uv.2).offDiag.card = (N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) := by
      rw [Finset.offDiag_card]
      cases h : (N uv.1 uv.2).card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    exact Finset.card_image_le.trans_eq hoff
  calc Q4.card
      ≤ (S.offDiag.biUnion G).card := Finset.card_le_card hsub
    _ ≤ ∑ uv ∈ S.offDiag, (G uv).card := Finset.card_biUnion_le
    _ ≤ ∑ uv ∈ S.offDiag, (N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) :=
        Finset.sum_le_sum hGcard

/-- Unconditional heavy diagonal pair extraction: whenever `0 < c`, `1 ≤ |S|`, and
`c * |S|⁴ ≤ |Q₄(S)|`, there exist distinct centers `u, v ∈ S` whose common 4-line neighbor set
`T ⊆ S` satisfies `c * |S| ≤ |T|`. -/
theorem exists_heavy_diagonal_pair (S : Finset ℝ²) {c : ℝ} (hc : 0 < c) (hS : 1 ≤ S.card)
    (hdense : c * (S.card : ℝ) ^ 4 ≤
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
        line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ)) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ T : Finset ℝ², T ⊆ S ∧ c * (S.card : ℝ) ≤ (T.card : ℝ) ∧
      ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x] := by
  let N (u v : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x])
  by_contra hno
  have hall : ∀ uv ∈ S.offDiag, ((N uv.1 uv.2).card : ℝ) < c * (S.card : ℝ) := by
    intro uv huv
    obtain ⟨hu, hv, huv_ne⟩ := Finset.mem_offDiag.mp huv
    by_contra hge
    push Not at hge
    exact hno ⟨uv.1, hu, uv.2, hv, huv_ne, N uv.1 uv.2, Finset.filter_subset _ S, hge,
      fun x hx => (Finset.mem_filter.mp hx).2⟩
  have hsum_nat := q4_card_le_sum_codegree S
  have hsum_real : c * (S.card : ℝ) ^ 4 ≤
      ∑ uv ∈ S.offDiag, (((N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) : ℕ) : ℝ) := by
    have hle : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, b, c', d) := q
        a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
        line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
        line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
        line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ) ≤
        ((∑ uv ∈ S.offDiag, (N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [Nat.cast_sum] at hle
    exact hdense.trans hle
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  have hterm : ∀ uv ∈ S.offDiag,
      (((N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) : ℕ) : ℝ) ≤ c * (S.card : ℝ) ^ 2 := by
    intro uv huv
    have hlt := hall uv huv
    have hleS : ((N uv.1 uv.2).card - 1 : ℕ) ≤ S.card :=
      (Nat.sub_le _ 1).trans (Finset.card_le_card (Finset.filter_subset _ S))
    have hleS' : (((N uv.1 uv.2).card - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hleS
    have hnn : (0 : ℝ) ≤ ((N uv.1 uv.2).card : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (((N uv.1 uv.2).card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hsum_ub : ∑ uv ∈ S.offDiag, (((N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) : ℕ) : ℝ) ≤
      (S.offDiag.card : ℝ) * (c * (S.card : ℝ) ^ 2) := by
    calc ∑ uv ∈ S.offDiag, (((N uv.1 uv.2).card * ((N uv.1 uv.2).card - 1) : ℕ) : ℝ)
        ≤ ∑ _uv ∈ S.offDiag, c * (S.card : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = (S.offDiag.card : ℝ) * (c * (S.card : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hoff_lt : (S.offDiag.card : ℝ) < (S.card : ℝ) ^ 2 := by
    have hlt : S.offDiag.card < S.card ^ 2 := by
      rw [Finset.offDiag_card, sq]
      have hpos_sq : S.card ≤ S.card * S.card := Nat.le_mul_self S.card
      omega
    exact_mod_cast hlt
  have hstrict : (S.offDiag.card : ℝ) * (c * (S.card : ℝ) ^ 2) < c * (S.card : ℝ) ^ 4 := by
    have hpos : (0 : ℝ) < c * (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R14.H2 := by
  intro hchart hcore c hc
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    have hcap := q4_global_cap S
    have hlt_nat : (S.card * (S.card - 1)) ^ 2 < S.card ^ 4 := by
      have h1 : S.card - 1 < S.card := Nat.sub_lt hS Nat.one_pos
      have h2 : S.card * (S.card - 1) < S.card * S.card := Nat.mul_lt_mul_of_pos_left h1 hS
      have h3 : (S.card * (S.card - 1)) ^ 2 < (S.card * S.card) ^ 2 :=
        Nat.pow_lt_pow_left h2 (by omega)
      have h4 : (S.card * S.card) ^ 2 = S.card ^ 4 := by ring
      omega
    have hlt_real : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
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
      exact_mod_cast lt_of_le_of_lt hcap hlt_nat
    have hS4 : (S.card : ℝ) ^ 4 ≤ c * (S.card : ℝ) ^ 4 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card) 4]
    linarith
  · push Not at hc1
    let η : ℝ := c / 24
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨N2, hH2⟩ := hcore η hη
    let N0 : ℕ := max (N2 + 4) (⌈96 / c⌉₊ + 9)
    refine ⟨N0, fun S hS hnc => ?_⟩
    by_contra hnot
    push Not at hnot
    have hS_ge_N2 : N2 + 4 ≤ S.card := (le_max_left _ _).trans hS
    have hS_ge_ceil : ⌈96 / c⌉₊ + 9 ≤ S.card := (le_max_right _ _).trans hS
    have hS1 : 1 ≤ S.card := by omega
    have hS_big : (96 : ℝ) ≤ c * (S.card : ℝ) := by
      have h1 : (96 / c : ℝ) ≤ (S.card : ℝ) := by
        have h2 : (⌈96 / c⌉₊ : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : ⌈96 / c⌉₊ ≤ S.card)
        exact (Nat.le_ceil _).trans h2
      have hmul := mul_le_mul_of_nonneg_left h1 hc.le
      have heq : c * (96 / c) = 96 := by field_simp [hc.ne']
      linarith
    have hL4_dense : (c / 12) * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
      have h1 := q4_card_le_144_mul_lines_offDiag S
      have h2 := twelve_mul_four_lines_le S
      set L := (linesWithPointsFor 4 (S : Set ℝ²)).ncard
      have hnat : 144 * L * (L - 1) ≤ 12 * S.card ^ 2 * L := by
        have hsub : L - 1 ≤ L := Nat.sub_le L 1
        have hSsub : S.card * (S.card - 1) ≤ S.card ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
        have h12L : 12 * L ≤ S.card ^ 2 := h2.trans hSsub
        calc 144 * L * (L - 1)
            ≤ 144 * L * L := Nat.mul_le_mul_left (144 * L) hsub
          _ = 12 * (12 * L) * L := by ring
          _ ≤ 12 * S.card ^ 2 * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 12 h12L)
      have hreal : c * (S.card : ℝ) ^ 4 ≤ 12 * (S.card : ℝ) ^ 2 * (L : ℝ) := by
        have hle : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
            let (a, b, c', d) := q
            a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
            line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
            line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
            line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
            line[ℝ, d, a] ≠ line[ℝ, a, b])).card : ℝ) ≤
            ((12 * S.card ^ 2 * L : ℕ) : ℝ) := by
          exact_mod_cast h1.trans hnat
        push_cast at hle
        exact hnot.trans hle
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
      nlinarith [sq_pos_of_pos hSpos]
    obtain ⟨u, huS, v, hvS, huv, T, hTS, hTcard, hTprop⟩ :=
      exists_heavy_diagonal_pair S hc hS1 hnot
    obtain ⟨P, T', L, hPleS, hSleP, hT'P, hTleT', hL4le, hvert, hhoriz, haff4, hL4, hgrid⟩ :=
      hchart S T u v hnc huS hvS huv hTS hTprop
    have hPN2 : N2 ≤ P.card := by omega
    have hPleS_R : (P.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hPleS
    have hTleT'_R : (T.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hTleT'
    have hT'_dense : η * (P.card : ℝ) ≤ (T'.card : ℝ) := by
      dsimp [η]
      nlinarith
    have hL4le_R : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
        (L.card : ℝ) + 4 * (S.card : ℝ) := by exact_mod_cast hL4le
    have hL_dense : η * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
      have h4S : 4 * (S.card : ℝ) ≤ (c / 24) * (S.card : ℝ) ^ 2 := by
        have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hP2le : (P.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
        have hPnn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      dsimp [η]
      nlinarith
    have hlt := hH2 P T' L hPN2 hT'P hT'_dense hvert hhoriz haff4 hL4 hgrid
    linarith

end OMA.R_Erdos101_erdos_101_R14_H2_R1
