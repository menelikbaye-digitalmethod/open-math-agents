import FormalConjectures.ErdosProblems.«101»

-- Reduction Erdos101.erdos_101.R23 of Erdős Problem 101
-- Credit: @TheBarLab

/-!
# Erdős 101: Unconditional Cauchy–Schwarz Two-Center Pencil-Grid Extraction and Projective Grid-Chart Reduction (`R23`)

We reduce `Erdos101.erdos_101` directly at depth 0 by proving unconditionally from first principles:

1. **Star-packing bound, incidence double counting, and unconditional `ε ≥ 1 / 12` elimination
   (`star_packing_bound`, `incidence_double_count`, `twelve_mul_four_lines_le`)**:
   Every `b ∈ S` satisfies `3 * deg₄(b) ≤ |S| - 1`, `∑ b ∈ S, deg₄(b) = 4 * |L₄(S)|`, and
   `12 * |L₄(S)| ≤ |S| * (|S| - 1)`, closing the entire regime `1 / 12 ≤ ε` unconditionally.
2. **Double-counted V-triple energy identity (`vtriple_card_eq_hinge_sum`,
   `vtriple_card_eq_common_neighbor_sum`)**:
   Counting nondegenerate 2-paths `(u, b, v)` of distinct four-point lines both by the hinge `b`
   and by the endpoint pair `(u, v) ∈ S.offDiag` yields the exact identity
   `∑ p ∈ S.offDiag, |N(p.1, p.2)| = 9 * ∑ b ∈ S, deg₄(b) * (deg₄(b) - 1)`,
   where `N(u, v) ⊆ S` is the common 4-line neighbor set of `u` and `v`.
3. **Unconditional Cauchy–Schwarz two-center pencil-grid extraction
   (`exists_heavy_two_centers_of_dense_lines`)**:
   Whenever `0 < ε`, `⌈1 / (2 * ε)⌉₊ + 2 ≤ |S|`, and `ε * |S|² ≤ |L₄(S)|`, Cauchy–Schwarz
   forces `∑ b ∈ S, deg₄(b) * (deg₄(b) - 1) ≥ 8 * ε² * |S|³`, hence
   `∑ p ∈ S.offDiag, |N(p.1, p.2)| ≥ 72 * ε² * |S|³`, so averaging over `S.offDiag` produces
   distinct centers `u, v ∈ S` whose common 4-line neighbor set `T = N(u, v)` has linear size
   `72 * ε² * |S| ≤ |T|`.

This splits `Erdos101.erdos_101` cleanly into:
- `H1`: Projective-to-affine two-center chart sending `(u, v)` to the horizontal and vertical
  directions at infinity, mapping `S \ line[u, v]` to an affine configuration `(P, T', L)` in
  `ℝ × ℝ` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column grid core
  `T' ⊆ P` (`|T| ≤ |T'| + 4`), and `|L₄(S)| ≤ |L| + 4 * |S|`;
- `H2`: Core affine 3-row/3-column grid-core sparsity: for every `η > 0`, no sufficiently large
  five-free affine set `P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column
  grid core `T' ⊆ P` (`η * |P| ≤ |T'|`) spans `η * |P|²` four-point non-vertical affine lines.
-/

namespace OMA.R_Erdos101_erdos_101_R23

open EuclideanGeometry Filter Asymptotics
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem: sending distinct centers `u, v ∈ S` to infinity
along the horizontal and vertical directions maps `S \ line[u, v]` to an affine configuration
`(P, T', L)` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column grid core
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

/-- Exact hinge identity for nondegenerate V-triples:
`|V₃(S)| = 9 * ∑ b ∈ S, deg₄(b) * (deg₄(b) - 1)`. -/
theorem vtriple_card_eq_hinge_sum (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (u, b, v) := t
      u ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      line[ℝ, u, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, b] ≠ line[ℝ, v, b])).card =
    9 * ∑ b ∈ S,
      ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card *
      (((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card - 1) := by
  let L4 := (four_lines_finite S).toFinset
  let V3 : Finset (ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S).filter (fun t =>
      let (u, b, v) := t
      u ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      line[ℝ, u, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, b] ≠ line[ℝ, v, b])
  have hsum_b : V3.card = ∑ b ∈ S, (V3.filter (fun t => t.2.1 = b)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun t ht => ?_)
    exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).1
  rw [hsum_b, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  let Lb := L4.filter (fun L => b ∈ L)
  let proj : ℝ² × ℝ² × ℝ² → AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² :=
    fun t => (line[ℝ, t.1, t.2.1], line[ℝ, t.2.2, t.2.1])
  have hsum_ls : (V3.filter (fun t => t.2.1 = b)).card =
      ∑ p ∈ Lb.offDiag, ((V3.filter (fun t => t.2.1 = b)).filter (fun t => proj t = p)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun t ht => ?_)
    rcases t with ⟨u, b0, v⟩
    obtain ⟨htV, hb0⟩ := Finset.mem_filter.mp ht
    have hb0' : b0 = b := hb0
    rw [hb0'] at htV ⊢
    obtain ⟨_, _, _, _, hLu, hLv, hne⟩ := Finset.mem_filter.mp htV
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hLu,
        right_mem_affineSpan_pair ℝ u b⟩,
       Finset.mem_filter.mpr ⟨(four_lines_finite S).mem_toFinset.mpr hLv,
        right_mem_affineSpan_pair ℝ v b⟩, hne⟩
  have hfib_ls : ∀ p ∈ Lb.offDiag,
      ((V3.filter (fun t => t.2.1 = b)).filter (fun t => proj t = p)).card = 9 := by
    intro p hp
    rcases p with ⟨L1, L2⟩
    obtain ⟨hL1, hL2, h12⟩ := Finset.mem_offDiag.mp hp
    have hL1m : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL1).1
    have hL2m : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL2).1
    have hb1 : b ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hb2 : b ∈ L2 := (Finset.mem_filter.mp hL2).2
    let E1 := (S.filter (fun x => x ∈ L1)).erase b
    let E2 := (S.filter (fun x => x ∈ L2)).erase b
    have hbij : ((V3.filter (fun t => t.2.1 = b)).filter (fun t => proj t = (L1, L2))).card =
        (E1 ×ˢ E2).card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        rcases t with ⟨u, b0, v⟩
        obtain ⟨htb, hpr⟩ := Finset.mem_filter.mp ht
        obtain ⟨htV, hb0⟩ := Finset.mem_filter.mp htb
        have hb0' : b0 = b := hb0
        rw [hb0'] at htV hpr
        obtain ⟨htP, _, hbu, hbv, _⟩ := Finset.mem_filter.mp htV
        obtain ⟨huS, hbvS⟩ := Finset.mem_product.mp htP
        obtain ⟨_, hvS⟩ := Finset.mem_product.mp hbvS
        simp only [proj, Prod.mk.injEq] at hpr
        rcases hpr with ⟨he1, he2⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hbu.symm, Finset.mem_filter.mpr ⟨huS, he1 ▸ left_mem_affineSpan_pair ℝ u b⟩⟩,
           Finset.mem_erase.mpr ⟨hbv.symm, Finset.mem_filter.mpr ⟨hvS, he2 ▸ left_mem_affineSpan_pair ℝ v b⟩⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁.2.1 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
        have h2 : t₂.2.1 = b := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
        obtain ⟨hf, hs⟩ := Prod.mk.inj heq
        exact Prod.ext hf (Prod.ext (h1.trans h2.symm) hs)
      · rintro ⟨u, v⟩ huv
        obtain ⟨huE, hvE⟩ := Finset.mem_product.mp huv
        obtain ⟨hub, huF⟩ := Finset.mem_erase.mp huE
        obtain ⟨hvb, hvF⟩ := Finset.mem_erase.mp hvE
        obtain ⟨huS, huL⟩ := Finset.mem_filter.mp huF
        obtain ⟨hvS, hvL⟩ := Finset.mem_filter.mp hvF
        have e1 : line[ℝ, u, b] = L1 := line_eq_of_mem_of_mem hL1m huL hb1 hub
        have e2 : line[ℝ, v, b] = L2 := line_eq_of_mem_of_mem hL2m hvL hb2 hvb
        have huv_ne : u ≠ v := by
          intro hEq
          rw [hEq] at e1
          exact h12 (e1.symm.trans e2)
        refine ⟨(u, b, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨huS, Finset.mem_product.mpr ⟨hb, hvS⟩⟩,
            huv_ne, hub.symm, hvb.symm, e1 ▸ hL1m, e2 ▸ hL2m,
            by rw [e1, e2]; exact h12⟩, rfl⟩, ?_⟩, rfl⟩
        simp only [proj, e1, e2]
    have hE1 : E1.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hb1⟩), line_card_eq_four hL1m]
    have hE2 : E2.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hb2⟩), line_card_eq_four hL2m]
    rw [hbij, Finset.card_product, hE1, hE2]
  have hoff : Lb.offDiag.card = Lb.card * (Lb.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : Lb.card with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  rw [hsum_ls, Finset.sum_congr rfl hfib_ls, Finset.sum_const, smul_eq_mul, hoff, mul_comm]

/-- Endpoint double counting of nondegenerate V-triples:
`|V₃(S)| = ∑ p ∈ S.offDiag, |N(p.1, p.2)|`. -/
theorem vtriple_card_eq_common_neighbor_sum (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (u, b, v) := t
      u ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      line[ℝ, u, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, b] ≠ line[ℝ, v, b])).card =
    ∑ p ∈ S.offDiag,
      (S.filter (fun b =>
        b ≠ p.1 ∧ b ≠ p.2 ∧
        line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.1, b] ≠ line[ℝ, p.2, b])).card := by
  let V3 : Finset (ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S).filter (fun t =>
      let (u, b, v) := t
      u ≠ v ∧ b ≠ u ∧ b ≠ v ∧
      line[ℝ, u, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, b] ≠ line[ℝ, v, b])
  have hsum : V3.card = ∑ p ∈ S.offDiag, (V3.filter (fun t => (t.1, t.2.2) = p)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun t ht => ?_)
    rcases t with ⟨u, b, v⟩
    obtain ⟨hmem, huv, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, hbv⟩ := Finset.mem_product.mp hmem
    obtain ⟨_, hv⟩ := Finset.mem_product.mp hbv
    exact Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩
  rw [hsum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rcases p with ⟨u, v⟩
  obtain ⟨huS, hvS, huv⟩ := Finset.mem_offDiag.mp hp
  refine Finset.card_bij (fun t _ => t.2.1) ?_ ?_ ?_
  · intro t ht
    rcases t with ⟨u0, b, v0⟩
    obtain ⟨htV, hpair⟩ := Finset.mem_filter.mp ht
    have hu0 : u0 = u := congrArg Prod.fst hpair
    have hv0 : v0 = v := congrArg Prod.snd hpair
    rw [hu0, hv0] at htV
    obtain ⟨hmem, _, hbu, hbv, hLu, hLv, hne⟩ := Finset.mem_filter.mp htV
    have hbS : b ∈ S := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
    exact Finset.mem_filter.mpr ⟨hbS, hbu, hbv, hLu, hLv, hne⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : (t₁.1, t₁.2.2) = (u, v) := (Finset.mem_filter.mp ht₁).2
    have h2 : (t₂.1, t₂.2.2) = (u, v) := (Finset.mem_filter.mp ht₂).2
    exact Prod.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      (Prod.ext heq ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm))
  · intro b hb
    obtain ⟨hbS, hbu, hbv, hLu, hLv, hne⟩ := Finset.mem_filter.mp hb
    exact ⟨(u, b, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨huS, Finset.mem_product.mpr ⟨hbS, hvS⟩⟩,
        huv, hbu, hbv, hLu, hLv, hne⟩, rfl⟩, rfl⟩

/-- Unconditional Cauchy–Schwarz two-center pencil-grid extraction:
whenever `0 < ε`, `⌈1 / (2 * ε)⌉₊ + 2 ≤ |S|`, and `ε * |S|² ≤ |L₄(S)|`, there exist distinct
centers `u, v ∈ S` whose common 4-line neighbor set `T = N(u, v)` has size `72 * ε² * |S| ≤ |T|`. -/
theorem exists_heavy_two_centers_of_dense_lines {S : Finset ℝ²} {ε : ℝ}
    (hε : 0 < ε) (hSbig : ⌈1 / (2 * ε)⌉₊ + 2 ≤ S.card)
    (hdense : ε * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ)) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      ∃ T : Finset ℝ², T ⊆ S ∧ 72 * ε ^ 2 * (S.card : ℝ) ≤ (T.card : ℝ) ∧
        ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
          line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, u, x] ≠ line[ℝ, v, x] := by
  let deg : ℝ² → ℕ := fun b => ((four_lines_finite S).toFinset.filter (fun L => b ∈ L)).card
  have hS2 : 2 ≤ S.card := by omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have h1_le_2εS : (1 : ℝ) ≤ 2 * ε * (S.card : ℝ) := by
    have hceil : 1 / (2 * ε) ≤ (⌈1 / (2 * ε)⌉₊ : ℝ) := Nat.le_ceil (1 / (2 * ε))
    have hSle : (⌈1 / (2 * ε)⌉₊ : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : ⌈1 / (2 * ε)⌉₊ ≤ S.card)
    have h1 : 1 / (2 * ε) ≤ (S.card : ℝ) := hceil.trans hSle
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp h1
    linarith
  have hsum_deg : ∑ b ∈ S, (deg b : ℝ) = 4 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    have hnat := incidence_double_count S
    rw [← Set.ncard_eq_toFinset_card _ (four_lines_finite S)] at hnat
    have hreal : ((∑ b ∈ S, deg b : ℕ) : ℝ) = ((4 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa using hreal
  have hsum_deg_ge : 4 * ε * (S.card : ℝ) ^ 2 ≤ ∑ b ∈ S, (deg b : ℝ) := by linarith
  have hcs : (∑ b ∈ S, (deg b : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ b ∈ S, (deg b : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, ((deg a : ℝ) - (deg b : ℝ)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ a ∈ S, ∑ b ∈ S, ((deg a : ℝ) - (deg b : ℝ)) ^ 2 =
        2 * ((S.card : ℝ) * ∑ b ∈ S, (deg b : ℝ) ^ 2 - (∑ b ∈ S, (deg b : ℝ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hdiff_ge : 8 * ε ^ 2 * (S.card : ℝ) ^ 4 ≤
      (S.card : ℝ) * ∑ b ∈ S, ((deg b * (deg b - 1) : ℕ) : ℝ) := by
    have hterm_eq : ∀ b ∈ S, ((deg b * (deg b - 1) : ℕ) : ℝ) = (deg b : ℝ) ^ 2 - (deg b : ℝ) := by
      intro b _
      cases h : deg b with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    have hsum_eq : ∑ b ∈ S, ((deg b * (deg b - 1) : ℕ) : ℝ) =
        (∑ b ∈ S, (deg b : ℝ) ^ 2) - (∑ b ∈ S, (deg b : ℝ)) := by
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib]
    rw [hsum_eq, mul_sub]
    have h1 : (S.card : ℝ) ≤ 2 * ε * (S.card : ℝ) ^ 2 := by nlinarith
    have h2 : 2 * ε * (S.card : ℝ) ^ 2 ≤ (∑ b ∈ S, (deg b : ℝ)) - (S.card : ℝ) := by linarith
    have h3 : 8 * ε ^ 2 * (S.card : ℝ) ^ 4 ≤
        (∑ b ∈ S, (deg b : ℝ)) * ((∑ b ∈ S, (deg b : ℝ)) - (S.card : ℝ)) := by
      have hprod := mul_le_mul hsum_deg_ge h2 (by positivity) (by linarith)
      linarith
    have h4 : (∑ b ∈ S, (deg b : ℝ)) * ((∑ b ∈ S, (deg b : ℝ)) - (S.card : ℝ)) =
        (∑ b ∈ S, (deg b : ℝ)) ^ 2 - (S.card : ℝ) * (∑ b ∈ S, (deg b : ℝ)) := by ring
    linarith
  have hhinge_ge : 8 * ε ^ 2 * (S.card : ℝ) ^ 3 ≤
      ∑ b ∈ S, ((deg b * (deg b - 1) : ℕ) : ℝ) := by
    have hmul : (S.card : ℝ) * (8 * ε ^ 2 * (S.card : ℝ) ^ 3) ≤
        (S.card : ℝ) * ∑ b ∈ S, ((deg b * (deg b - 1) : ℕ) : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hSpos
  let Nset : ℝ² × ℝ² → Finset ℝ² := fun p =>
    S.filter (fun b =>
      b ≠ p.1 ∧ b ≠ p.2 ∧
      line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, p.2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, p.1, b] ≠ line[ℝ, p.2, b])
  have hNsum_eq : ∑ p ∈ S.offDiag, ((Nset p).card : ℝ) =
      9 * ∑ b ∈ S, ((deg b * (deg b - 1) : ℕ) : ℝ) := by
    have hnat : ∑ p ∈ S.offDiag, (Nset p).card = 9 * ∑ b ∈ S, deg b * (deg b - 1) :=
      (vtriple_card_eq_common_neighbor_sum S).symm.trans (vtriple_card_eq_hinge_sum S)
    have hreal : ((∑ p ∈ S.offDiag, (Nset p).card : ℕ) : ℝ) =
        ((9 * ∑ b ∈ S, deg b * (deg b - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sum] using hreal
  have hNsum_ge : 72 * ε ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ S.offDiag, ((Nset p).card : ℝ) := by
    linarith
  have hoff_ne : S.offDiag.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩⟩
  have hex_pair : ∃ p ∈ S.offDiag, 72 * ε ^ 2 * (S.card : ℝ) ≤ ((Nset p).card : ℝ) := by
    by_contra hall
    have hlt_each : ∀ p ∈ S.offDiag, ((Nset p).card : ℝ) < 72 * ε ^ 2 * (S.card : ℝ) := by
      intro p hp
      exact lt_of_not_ge (fun hge => hall ⟨p, hp, hge⟩)
    have hlt := Finset.sum_lt_sum_of_nonempty hoff_ne hlt_each
    have hoff_le : (S.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have hnat : S.offDiag.card ≤ S.card * S.card := by
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _
      have hreal : (S.offDiag.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hrhs : ∑ _p ∈ S.offDiag, (72 * ε ^ 2 * (S.card : ℝ)) ≤ 72 * ε ^ 2 * (S.card : ℝ) ^ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hoff_le (by positivity : (0 : ℝ) ≤ 72 * ε ^ 2 * (S.card : ℝ))
      linarith
    linarith
  obtain ⟨⟨u, v⟩, huv, hTcard⟩ := hex_pair
  obtain ⟨huS, hvS, huv_ne⟩ := Finset.mem_offDiag.mp huv
  refine ⟨u, huS, v, hvS, huv_ne, Nset (u, v), Finset.filter_subset _ S, hTcard, ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro hchart hcore
  apply IsLittleO.of_bound
  intro ε hε
  by_cases hbig : 1 / 12 ≤ ε
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hupper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, hUcard, hUfin, _, rfl⟩
      let S := hUfin.toFinset
      have hScoe : (S : Set ℝ²) = U := hUfin.coe_toFinset
      have hScard : S.card = n := (Set.ncard_eq_toFinset_card U hUfin).symm.trans hUcard
      have h12 : 12 * (linesWithPointsFor 4 U).ncard ≤ n * n := by
        rw [← hScoe]
        have h := twelve_mul_four_lines_le S
        rw [hScard] at h
        exact h.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have h12R : (12 : ℝ) * ((linesWithPointsFor 4 U).ncard : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hR : (12 : ℝ) * ((linesWithPointsFor 4 U).ncard : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
          exact_mod_cast h12
        linarith
      exact Nat.le_floor (by nlinarith)
    exact (Nat.cast_le.mpr hupper).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))
  · let η : ℝ := min (ε / 2) (36 * ε ^ 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨N0, hN0⟩ := hcore η hη
    let M : ℕ := max (max (N0 + 4) (⌈1 / (2 * ε)⌉₊ + 2))
      (max (⌈8 / ε⌉₊ + 4) (⌈4 / (36 * ε ^ 2)⌉₊ + 4))
    filter_upwards [eventually_ge_atTop M] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hupper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, hUcard, hUfin, hU5, rfl⟩
      let S := hUfin.toFinset
      have hScoe : (S : Set ℝ²) = U := hUfin.coe_toFinset
      have hScard : S.card = n := (Set.ncard_eq_toFinset_card U hUfin).symm.trans hUcard
      have hS5 : NonCollinearFor 5 (S : Set ℝ²) := hScoe.symm ▸ hU5
      apply Nat.le_floor
      by_contra hnotle
      have hdense : ε * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
        rw [hScoe, hScard]
        exact (lt_of_not_ge hnotle).le
      have hSM : M ≤ S.card := hScard.symm ▸ hn
      have hSbig : ⌈1 / (2 * ε)⌉₊ + 2 ≤ S.card :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hSM
      have hS_8 : (8 : ℝ) ≤ ε * (S.card : ℝ) := by
        have hceil : 8 / ε ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil (8 / ε)
        have hle : (⌈8 / ε⌉₊ : ℝ) ≤ (S.card : ℝ) := by
          have h1 : ⌈8 / ε⌉₊ + 4 ≤ S.card := ((le_max_left _ _).trans (le_max_right _ _)).trans hSM
          exact_mod_cast (by omega : ⌈8 / ε⌉₊ ≤ S.card)
        have h2 := (div_le_iff₀ hε).mp (hceil.trans hle)
        linarith
      have hS_4 : (4 : ℝ) ≤ 36 * ε ^ 2 * (S.card : ℝ) := by
        have hceil : 4 / (36 * ε ^ 2) ≤ (⌈4 / (36 * ε ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈4 / (36 * ε ^ 2)⌉₊ : ℝ) ≤ (S.card : ℝ) := by
          have h1 : ⌈4 / (36 * ε ^ 2)⌉₊ + 4 ≤ S.card :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans hSM
          exact_mod_cast (by omega : ⌈4 / (36 * ε ^ 2)⌉₊ ≤ S.card)
        have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 36 * ε ^ 2)).mp (hceil.trans hle)
        linarith
      obtain ⟨u, huS, v, hvS, huv, T, hTS, hTcard, hTprop⟩ :=
        exists_heavy_two_centers_of_dense_lines hε hSbig hdense
      obtain ⟨P, T', L, hPleS, hSleP, hT'sub, hTleT', hLbound, hv3, hh3, haff4, hL4, hT'grid⟩ :=
        hchart S T u v hS5 huS hvS huv hTS hTprop
      have hPN0 : N0 ≤ P.card := by
        have h1 : N0 + 4 ≤ S.card := ((le_max_left _ _).trans (le_max_left _ _)).trans hSM
        omega
      have hPleS_R : (P.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hPleS
      have hTleT'_R : (T.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hTleT'
      have hLbound_R : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
          (L.card : ℝ) + 4 * (S.card : ℝ) := by exact_mod_cast hLbound
      have hη_le1 : η ≤ ε / 2 := min_le_left _ _
      have hη_le2 : η ≤ 36 * ε ^ 2 := min_le_right _ _
      have hT'_dense : η * (P.card : ℝ) ≤ (T'.card : ℝ) := by
        have h1 : 36 * ε ^ 2 * (S.card : ℝ) ≤ (T'.card : ℝ) := by linarith
        have h2 : η * (P.card : ℝ) ≤ 36 * ε ^ 2 * (S.card : ℝ) :=
          mul_le_mul hη_le2 hPleS_R (Nat.cast_nonneg _) (by positivity)
        exact h2.trans h1
      have hL_dense : η * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
        have h4S : 4 * (S.card : ℝ) ≤ (ε / 2) * (S.card : ℝ) ^ 2 := by nlinarith
        have h1 : (ε / 2) * (S.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by linarith
        have hP2leS2 : (P.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith
        have h2 : η * (P.card : ℝ) ^ 2 ≤ (ε / 2) * (S.card : ℝ) ^ 2 :=
          mul_le_mul hη_le1 hP2leS2 (sq_nonneg _) (by positivity)
        exact h2.trans h1
      have hL_lt := hN0 P T' L hPN0 hT'sub hT'_dense hv3 hh3 haff4 hL4 hT'grid
      linarith
    exact (Nat.cast_le.mpr hupper).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R23
