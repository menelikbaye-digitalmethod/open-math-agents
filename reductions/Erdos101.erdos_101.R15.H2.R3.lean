import OMAReductions.R_Erdos101_erdos_101_R15

-- Reduction Erdos101.erdos_101.R15.H2.R3 of step Erdos101.erdos_101.R15.H2
-- Credit: @zzzfu411

/-!
# Convex-Ordered Linear Space, Endpoint/Interior Balance, and Dyadic Degree-Shell Reduction (`R15.H2.R3`)

Reduces `OMA.R_Erdos101_erdos_101_R15.H2` (vanishing `o(|S|³)` density of nondegenerate 2-paths
of four-point lines in a five-free planar point set `S ⊆ ℝ²`) into two components orthogonal to
two-center pencil extraction (`.R1`) and `(2, 2)` bipartition with Bézout cubic exclusion (`.R2`):
1. `H1`: Pure finite dyadic popular-degree shell extraction: given any dense 4-tuple system
   `Q` on `S` with `|Q| ≥ η |S|²`, star cap `3 deg_Q(p) ≤ |S|`, and exact incidence sum
   `∑_{p ∈ S} deg_Q(p) = 4 |Q|`, extract a linear-size near-regular subset `W ⊆ S` and scale
   `D` (`ρ |S| ≤ |W|`, `ρ |S| ≤ D`, `3 D ≤ |S|`) such that `D ≤ deg_Q(p) < 2 D` on `W`.
2. `H2`: Open geometric core: sparsity `|Q| < η |S|²` of convex-ordered five-free four-tuple
   linear spaces equipped with endpoint/interior incidence conservation (`∑ deg_end = 2 |Q|`,
   `∑ deg_int = 2 |Q|`), Cauchy-Schwarz hinge energy (`16 |Q|² ≤ |S| ∑ deg_Q²`), and a uniform
   dyadic popular-degree shell `(W, D)`.

Inside this reduction file we prove the complete geometric and combinatorial bridge:
- finite representation of `linesWithPointsFor 4 S`, two-point line uniqueness, star-ray
  disjointness `|adj(b)| = 3 deg(b) ≤ |S| - 1`, exact incidence sum `∑ deg(b) = 4 |L₄(S)|`, and
  the quadratic V-triple bridge `|V₃(S)| ≤ 12 |S| |L₄(S)|`;
- constructive convex linear ordering (`0 < t₁ < t₂ < 1`) along every four-point line by sorting
  its four affine lineMap coordinates via iterated `Finset.min'`, producing an injective family
  `Q` of convex-ordered quadruples with `|Q| = |L₄(S)|`;
- exact endpoint and interior incidence conservation (`∑ deg_end = 2 |Q|`, `∑ deg_int = 2 |Q|`),
  total degree conservation (`∑ deg_Q = 4 |Q|`), linear-space pair uniqueness, and Cauchy-Schwarz
  hinge energy `16 |Q|² ≤ |S| ∑ deg_Q²`.
-/

namespace OMA.R_Erdos101_erdos_101_R15_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Pure finite dyadic popular-degree shell extraction: from quadratic 4-tuple density
`|Q| ≥ η |S|²`, star cap `3 deg_Q(p) ≤ |S|`, and exact total incidence `4 |Q|`, extract a
linear-size subset `W ⊆ S` and scale `D` with `D ≤ deg_Q(p) < 2 D` for all `p ∈ W`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)), N ≤ S.card →
      η * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      (∀ p ∈ S, 3 * (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ≤ S.card) →
      (∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card = 4 * Q.card) →
      ∃ (W : Finset ℝ²) (D : ℕ),
        W ⊆ S ∧ ρ * (S.card : ℝ) ≤ (W.card : ℝ) ∧
        ρ * (S.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ S.card ∧
        ∀ p ∈ W,
          D ≤ (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ∧
          (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card < 2 * D

/-- Open geometric core: sparsity of convex-ordered five-free four-tuple linear spaces equipped
with endpoint/interior incidence balance, Cauchy-Schwarz hinge energy, and a uniform dyadic
popular-degree shell `(W, D)`. -/
def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∃ N : ℕ,
    ∀ (S W : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (D : ℕ),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card = 2 * Q.card) →
      (∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card = 2 * Q.card) →
      16 * Q.card ^ 2 ≤ S.card *
        ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ^ 2 →
      W ⊆ S → ρ * (S.card : ℝ) ≤ (W.card : ℝ) → ρ * (S.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ S.card →
      (∀ p ∈ W,
        D ≤ (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ∧
        (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card < 2 * D) →
      (Q.card : ℝ) < η * (S.card : ℝ) ^ 2

lemma mem_fourLines_iff (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    L ∈ ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²)) ↔
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_, h⟩
    rcases h.1 with ⟨p, hp, q, hq, _, rfl⟩
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

lemma card_on_fourLine (S : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun x => x ∈ L)).card = 4 := by
  have hset : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [and_comm]
  have hnc := hL.2
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

lemma line_eq_of_mem_pair_line {p q a b : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    refine affineSpan_le.mpr ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hdir_le : (line[ℝ, a, b]).direction ≤ (line[ℝ, p, q]).direction :=
    AffineSubspace.direction_le hle
  have hfin_ab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have hfin_pq : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, a, b]).direction = (line[ℝ, p, q]).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin_ab, hfin_pq])
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
    ⟨a, left_mem_affineSpan_pair ℝ a b⟩ hle

lemma line_eq_of_mem_fourLine (S : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a b : ℝ²}
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  rcases hL.1 with ⟨p, _, q, _, hpq, rfl⟩
  exact line_eq_of_mem_pair_line hpq hab ha hb

lemma card_adj_eq_three_mul_deg (S : Finset ℝ²) {b : ℝ²} (hb : b ∈ S) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    let L4b := L4.filter (fun L => b ∈ L)
    let adj := S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    adj.card = 3 * L4b.card ∧ 3 * L4b.card ≤ S.card := by
  intro L4 L4b adj
  have hbiUnion : adj = L4b.biUnion (fun L => (S.filter (fun x => x ∈ L)).erase b) := by
    ext x
    simp only [adj, L4b, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨hxS, hxb, hline⟩
      refine ⟨line[ℝ, b, x], ⟨(mem_fourLines_iff S _).mpr hline, left_mem_affineSpan_pair ℝ b x⟩,
        hxb, hxS, right_mem_affineSpan_pair ℝ b x⟩
    · rintro ⟨L, ⟨hL4, hbL⟩, hxb, hxS, hxL⟩
      have hLmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (mem_fourLines_iff S L).mp hL4
      have heq : line[ℝ, b, x] = L := line_eq_of_mem_fourLine S hLmem hbL hxL hxb.symm
      exact ⟨hxS, hxb, heq.symm ▸ hLmem⟩
  have hdisj : (L4b : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (S.filter (fun x => x ∈ L)).erase b) := by
    intro L1 hL1 L2 hL2 hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hL1' := Finset.mem_filter.mp hL1
    have hL2' := Finset.mem_filter.mp hL2
    have hx1' := Finset.mem_erase.mp hx1
    have hx2' := Finset.mem_erase.mp hx2
    have hxL1 : x ∈ L1 := (Finset.mem_filter.mp hx1'.2).2
    have hxL2 : x ∈ L2 := (Finset.mem_filter.mp hx2'.2).2
    have h1 := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L1).mp hL1'.1) hL1'.2 hxL1 hx1'.1.symm
    have h2 := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L2).mp hL2'.1) hL2'.2 hxL2 hx1'.1.symm
    exact hne (h1.symm.trans h2)
  have hcard : adj.card = 3 * L4b.card := by
    rw [hbiUnion, Finset.card_biUnion hdisj]
    have hconst : ∀ L ∈ L4b, ((S.filter (fun x => x ∈ L)).erase b).card = 3 := by
      intro L hL
      have hL' := Finset.mem_filter.mp hL
      have hLmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (mem_fourLines_iff S L).mp hL'.1
      have hbmem : b ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hb, hL'.2⟩
      rw [Finset.card_erase_of_mem hbmem, card_on_fourLine S hLmem]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : 3 * L4b.card ≤ S.card := by
    rw [← hcard]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨hcard, hle⟩

lemma incidence_sum_fourLines (S : Finset ℝ²) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card = 4 * L4.card := by
  intro L4
  have hdouble : ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card =
      ∑ L ∈ L4, (S.filter (fun b => b ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hdouble]
  have hconst : ∀ L ∈ L4, (S.filter (fun b => b ∈ L)).card = 4 := by
    intro L hL
    exact card_on_fourLine S ((mem_fourLines_iff S L).mp hL)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_vtriples_le_twelve_mul_lines (S : Finset ℝ²) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
      let (a, b, c') := t
      a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'])).card) ≤
      12 * S.card * L4.card := by
  intro L4
  let adj (b : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let V3 := (S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
    let (a, b, c') := t
    a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b] ≠ line[ℝ, b, c'])
  have hsub : V3 ⊆ S.biUnion (fun b => adj b ×ˢ ({b} : Finset ℝ²) ×ˢ adj b) := by
    intro t ht
    rcases t with ⟨a, b, c'⟩
    obtain ⟨hmem, hab, hbc, _, hLab, hLbc, _⟩ := Finset.mem_filter.mp ht
    simp only [Finset.mem_product] at hmem
    rcases hmem with ⟨haS, hbS, hcS⟩
    refine Finset.mem_biUnion.mpr ⟨b, hbS, ?_⟩
    simp only [Finset.mem_product, Finset.mem_singleton, adj, Finset.mem_filter]
    refine ⟨⟨haS, hab, ?_⟩, trivial, ⟨hcS, hbc.symm, hLbc⟩⟩
    rwa [Set.pair_comm]
  have hV3_le : V3.card ≤ ∑ b ∈ S, (adj b).card ^ 2 := by
    calc V3.card
      _ ≤ (S.biUnion (fun b => adj b ×ˢ ({b} : Finset ℝ²) ×ˢ adj b)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ S, (adj b ×ˢ ({b} : Finset ℝ²) ×ˢ adj b).card :=
          Finset.card_biUnion_le
      _ = ∑ b ∈ S, (adj b).card ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro b _
          simp only [Finset.card_product, Finset.card_singleton, one_mul]
          ring
  have hterm_le : ∑ b ∈ S, (adj b).card ^ 2 ≤ ∑ b ∈ S, S.card * (3 * (L4.filter (fun L => b ∈ L)).card) := by
    refine Finset.sum_le_sum ?_
    intro b hb
    obtain ⟨heq, hle⟩ := card_adj_eq_three_mul_deg S hb
    rw [heq]
    calc (3 * (L4.filter (fun L => b ∈ L)).card) ^ 2
      _ = (3 * (L4.filter (fun L => b ∈ L)).card) * (3 * (L4.filter (fun L => b ∈ L)).card) := by ring
      _ ≤ S.card * (3 * (L4.filter (fun L => b ∈ L)).card) := Nat.mul_le_mul_right _ hle
  have hsum_eq : ∑ b ∈ S, S.card * (3 * (L4.filter (fun L => b ∈ L)).card) =
      12 * S.card * L4.card := by
    have hinc := incidence_sum_fourLines S
    calc ∑ b ∈ S, S.card * (3 * (L4.filter (fun L => b ∈ L)).card)
      _ = ∑ b ∈ S, (3 * S.card) * (L4.filter (fun L => b ∈ L)).card := by
          refine Finset.sum_congr rfl ?_
          intro b _
          ring
      _ = (3 * S.card) * ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card :=
          (Finset.mul_sum ..).symm
      _ = (3 * S.card) * (4 * L4.card) := by rw [hinc]
      _ = 12 * S.card * L4.card := by ring
  exact (hV3_le.trans hterm_le).trans_eq hsum_eq

lemma exists_sorted_four_reals {T : Finset ℝ} (hT : T.card = 4) :
    ∃ r0 r1 r2 r3 : ℝ, r0 < r1 ∧ r1 < r2 ∧ r2 < r3 ∧ T = {r0, r1, r2, r3} := by
  have hne0 : T.Nonempty := Finset.card_pos.mp (by omega)
  let r0 := T.min' hne0
  have hr0 : r0 ∈ T := Finset.min'_mem T hne0
  let T1 := T.erase r0
  have hcard1 : T1.card = 3 := by rw [Finset.card_erase_of_mem hr0, hT]
  have hne1 : T1.Nonempty := Finset.card_pos.mp (by omega)
  let r1 := T1.min' hne1
  have hr1 : r1 ∈ T1 := Finset.min'_mem T1 hne1
  have hr01 : r0 < r1 := by
    have hle : r0 ≤ r1 := Finset.min'_le T r1 (Finset.mem_erase.mp hr1).2
    have hne : r1 ≠ r0 := (Finset.mem_erase.mp hr1).1
    exact lt_of_le_of_ne hle hne.symm
  let T2 := T1.erase r1
  have hcard2 : T2.card = 2 := by rw [Finset.card_erase_of_mem hr1, hcard1]
  have hne2 : T2.Nonempty := Finset.card_pos.mp (by omega)
  let r2 := T2.min' hne2
  have hr2 : r2 ∈ T2 := Finset.min'_mem T2 hne2
  have hr12 : r1 < r2 := by
    have hle : r1 ≤ r2 := Finset.min'_le T1 r2 (Finset.mem_erase.mp hr2).2
    have hne : r2 ≠ r1 := (Finset.mem_erase.mp hr2).1
    exact lt_of_le_of_ne hle hne.symm
  let T3 := T2.erase r2
  have hcard3 : T3.card = 1 := by rw [Finset.card_erase_of_mem hr2, hcard2]
  obtain ⟨r3, hT3⟩ := Finset.card_eq_one.mp hcard3
  have hr3 : r3 ∈ T3 := by rw [hT3]; simp
  have hr23 : r2 < r3 := by
    have hle : r2 ≤ r3 := Finset.min'_le T2 r3 (Finset.mem_erase.mp hr3).2
    have hne : r3 ≠ r2 := (Finset.mem_erase.mp hr3).1
    exact lt_of_le_of_ne hle hne.symm
  have heq : T = {r0, r1, r2, r3} := by
    have h2 : T2 = insert r2 {r3} := by rw [← hT3]; exact (Finset.insert_erase hr2).symm
    have h1 : T1 = insert r1 T2 := (Finset.insert_erase hr1).symm
    have h0 : T = insert r0 T1 := (Finset.insert_erase hr0).symm
    rw [h0, h1, h2]
  exact ⟨r0, r1, r2, r3, hr01, hr12, hr23, heq⟩

lemma exists_convex_ordering_fourLine (S : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ q : ℝ² × ℝ² × ℝ² × ℝ²,
      S.filter (fun x => x ∈ L) = {q.1, q.2.1, q.2.2.1, q.2.2.2} ∧
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2 := by
  have hcard4 : (S.filter (fun x => x ∈ L)).card = 4 := card_on_fourLine S hL
  rcases hL.1 with ⟨p, _, q, _, hpq, rfl⟩
  let SL := S.filter (fun x => x ∈ line[ℝ, p, q])
  let coord (x : ℝ²) : ℝ :=
    if h : x ∈ line[ℝ, p, q] then (mem_affineSpan_pair_iff_exists_lineMap_eq.mp h).choose else 0
  have hlineMap_coord : ∀ x ∈ SL, AffineMap.lineMap p q (coord x) = x := by
    intro x hx
    have hxL : x ∈ line[ℝ, p, q] := (Finset.mem_filter.mp hx).2
    simp only [coord, dif_pos hxL]
    exact (mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL).choose_spec
  have hcoord_inj : Set.InjOn coord (SL : Set ℝ²) := by
    intro x hx y hy heq
    rw [← hlineMap_coord x hx, ← hlineMap_coord y hy, heq]
  have hTcard : (SL.image coord).card = 4 := by
    rw [Finset.card_image_of_injOn hcoord_inj]
    exact hcard4
  obtain ⟨r0, r1, r2, r3, hr01, hr12, hr23, hTeq⟩ := exists_sorted_four_reals hTcard
  let p0 := AffineMap.lineMap p q r0
  let p1 := AffineMap.lineMap p q r1
  let p2 := AffineMap.lineMap p q r2
  let p3 := AffineMap.lineMap p q r3
  have hmem_of_r : ∀ r ∈ SL.image coord, AffineMap.lineMap p q r ∈ SL := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    rw [hlineMap_coord x hx]
    exact hx
  have hp0_SL : p0 ∈ SL := hmem_of_r r0 (by rw [hTeq]; simp)
  have hp1_SL : p1 ∈ SL := hmem_of_r r1 (by rw [hTeq]; simp)
  have hp2_SL : p2 ∈ SL := hmem_of_r r2 (by rw [hTeq]; simp)
  have hp3_SL : p3 ∈ SL := hmem_of_r r3 (by rw [hTeq]; simp)
  have hlineMap_inj : Function.Injective (AffineMap.lineMap p q : ℝ → ℝ²) := by
    intro a b hab
    by_contra hne
    have hsub : (a - b) • (q - p) = 0 := by
      have h1 : a • (q - p) + p = b • (q - p) + p := by
        simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] using hab
      have h2 : a • (q - p) = b • (q - p) := add_right_cancel h1
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hqp
    · exact hne (sub_eq_zero.mp h0)
    · exact hpq (sub_eq_zero.mp hqp).symm
  have hne01 : p0 ≠ p1 := fun h => ne_of_lt hr01 (hlineMap_inj h)
  have hne02 : p0 ≠ p2 := fun h => ne_of_lt (hr01.trans hr12) (hlineMap_inj h)
  have hne03 : p0 ≠ p3 := fun h => ne_of_lt ((hr01.trans hr12).trans hr23) (hlineMap_inj h)
  have hne12 : p1 ≠ p2 := fun h => ne_of_lt hr12 (hlineMap_inj h)
  have hne13 : p1 ≠ p3 := fun h => ne_of_lt (hr12.trans hr23) (hlineMap_inj h)
  have hne23 : p2 ≠ p3 := fun h => ne_of_lt hr23 (hlineMap_inj h)
  have hsub4 : ({p0, p1, p2, p3} : Finset ℝ²) ⊆ SL := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard_four : ({p0, p1, p2, p3} : Finset ℝ²).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03])]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13])]
    rw [Finset.card_pair hne23]
  have hSL_eq : SL = {p0, p1, p2, p3} :=
    (Finset.eq_of_subset_of_card_le hsub4 (by rw [hcard_four]; exact hcard4.le)).symm
  let t1 : ℝ := (r1 - r0) / (r3 - r0)
  let t2 : ℝ := (r2 - r0) / (r3 - r0)
  have hden : 0 < r3 - r0 := by linarith
  have hden_ne : r3 - r0 ≠ 0 := ne_of_gt hden
  have ht1_pos : 0 < t1 := div_pos (by linarith) hden
  have ht12 : t1 < t2 := div_lt_div_of_pos_right (by linarith) hden
  have ht2_lt1 : t2 < 1 := (div_lt_one hden).mpr (by linarith)
  have hp1_eq : p1 = (1 - t1) • p0 + t1 • p3 := by
    ext i
    simp only [p0, p1, p3, t1, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [hden_ne]
    ring
  have hp2_eq : p2 = (1 - t2) • p0 + t2 • p3 := by
    ext i
    simp only [p0, p2, p3, t2, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [hden_ne]
    ring
  refine ⟨(p0, p1, p2, p3), hSL_eq,
    (Finset.mem_filter.mp hp0_SL).1, (Finset.mem_filter.mp hp1_SL).1,
    (Finset.mem_filter.mp hp2_SL).1, (Finset.mem_filter.mp hp3_SL).1,
    hne01, hne02, hne03, hne12, hne13, hne23,
    t1, t2, ht1_pos, ht12, ht2_lt1, hp1_eq, hp2_eq⟩

lemma ordered_quad_incidence_identities (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²))
    (hQ : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) :
    (∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card = 2 * Q.card) ∧
    (∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card = 2 * Q.card) ∧
    (∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card = 4 * Q.card) ∧
    16 * Q.card ^ 2 ≤ S.card *
      ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ^ 2 := by
  have hend : ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card = 2 * Q.card := by
    have hdouble : ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card =
        ∑ q ∈ Q, (S.filter (fun p => p = q.1 ∨ p = q.2.2.2)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hdouble]
    have hconst : ∀ q ∈ Q, (S.filter (fun p => p = q.1 ∨ p = q.2.2.2)).card = 2 := by
      intro q hq
      have h := hQ q hq
      have hfilt : S.filter (fun p => p = q.1 ∨ p = q.2.2.2) = {q.1, q.2.2.2} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun hp => hp.2
        · rintro (rfl | rfl)
          · exact ⟨h.1, Or.inl rfl⟩
          · exact ⟨h.2.2.2.1, Or.inr rfl⟩
      rw [hfilt, Finset.card_pair h.2.2.2.2.2.2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hint : ∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card = 2 * Q.card := by
    have hdouble : ∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card =
        ∑ q ∈ Q, (S.filter (fun p => p = q.2.1 ∨ p = q.2.2.1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hdouble]
    have hconst : ∀ q ∈ Q, (S.filter (fun p => p = q.2.1 ∨ p = q.2.2.1)).card = 2 := by
      intro q hq
      have h := hQ q hq
      have hfilt : S.filter (fun p => p = q.2.1 ∨ p = q.2.2.1) = {q.2.1, q.2.2.1} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun hp => hp.2
        · rintro (rfl | rfl)
          · exact ⟨h.2.1, Or.inl rfl⟩
          · exact ⟨h.2.2.1, Or.inr rfl⟩
      rw [hfilt, Finset.card_pair h.2.2.2.2.2.2.2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have htot : ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card =
      4 * Q.card := by
    have hdouble : ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card =
        ∑ q ∈ Q, (S.filter (fun p => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hdouble]
    have hconst : ∀ q ∈ Q, (S.filter (fun p => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card = 4 := by
      intro q hq
      have h := hQ q hq
      have hfilt : S.filter (fun p => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
          {q.1, q.2.1, q.2.2.1, q.2.2.2} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun hp => hp.2
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨h.1, Or.inl rfl⟩
          · exact ⟨h.2.1, Or.inr (Or.inl rfl)⟩
          · exact ⟨h.2.2.1, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨h.2.2.2.1, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [hfilt]
      rw [Finset.card_insert_of_notMem (by simp [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1])]
      rw [Finset.card_insert_of_notMem (by simp [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1])]
      rw [Finset.card_pair h.2.2.2.2.2.2.2.2.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have henergy : 16 * Q.card ^ 2 ≤ S.card *
      ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun p => (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card)
    rw [htot] at hcs
    calc 16 * Q.card ^ 2
      _ = (4 * Q.card) ^ 2 := by ring
      _ ≤ S.card * ∑ p ∈ S,
            (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ^ 2 := hcs
  exact ⟨hend, hint, htot, henergy⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R15.H2 := by
  intro h1 h2 c hc
  obtain ⟨ρ, hρ, N1, hshell⟩ := h1 (c / 12) (by positivity)
  obtain ⟨N2, hsparse⟩ := h2 (c / 12) ρ (by positivity) hρ
  refine ⟨max 1 (max N1 N2), fun S hN h5 => ?_⟩
  have hSpos : 0 < S.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
  have hN1 : N1 ≤ S.card := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : N2 ≤ S.card := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  by_contra hnot
  have hge : c * (S.card : ℝ) ^ 3 ≤
      (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
        let (a, b, c') := t
        a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ) := le_of_not_gt hnot
  let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
    (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hL4_ge : (c / 12) * (S.card : ℝ) ^ 2 ≤ (L4.card : ℝ) := by
    have hV3_le : (((S ×ˢ S ×ˢ S).filter (fun t : ℝ² × ℝ² × ℝ² =>
        let (a, b, c') := t
        a ≠ b ∧ b ≠ c' ∧ a ≠ c' ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'])).card : ℝ) ≤
        12 * (S.card : ℝ) * (L4.card : ℝ) := by
      exact_mod_cast card_vtriples_le_twelve_mul_lines S
    have hcomb : c * (S.card : ℝ) ^ 3 ≤ 12 * (S.card : ℝ) * (L4.card : ℝ) := hge.trans hV3_le
    have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
    have hpos12 : (0 : ℝ) < 12 * (S.card : ℝ) := by positivity
    have hmul : ((c / 12) * (S.card : ℝ) ^ 2) * (12 * (S.card : ℝ)) ≤
        (L4.card : ℝ) * (12 * (S.card : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_right hmul hpos12
  let pick (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if h : L ∈ linesWithPointsFor 4 (S : Set ℝ²) then
      (exists_convex_ordering_fourLine S h).choose
    else (0, 0, 0, 0)
  have hpick_spec : ∀ L ∈ L4,
      let q := pick L
      S.filter (fun x => x ∈ L) = {q.1, q.2.1, q.2.2.1, q.2.2.2} ∧
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2 := by
    intro L hL
    have hLm : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (mem_fourLines_iff S L).mp hL
    dsimp only [pick]
    rw [dif_pos hLm]
    exact (exists_convex_ordering_fourLine S hLm).choose_spec
  have hpick_inj : Set.InjOn pick (L4 : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have hs1 := hpick_spec L1 hL1
    have hs2 := hpick_spec L2 hL2
    have hset : S.filter (fun x => x ∈ L1) = S.filter (fun x => x ∈ L2) := by
      rw [hs1.1, heq, ← hs2.1]
    have hne : (pick L1).1 ≠ (pick L1).2.1 := hs1.2.2.2.2.2.1
    have hu1 : (pick L1).1 ∈ S.filter (fun x => x ∈ L1) := by rw [hs1.1]; simp
    have hv1 : (pick L1).2.1 ∈ S.filter (fun x => x ∈ L1) := by rw [hs1.1]; simp
    have hu2 : (pick L1).1 ∈ S.filter (fun x => x ∈ L2) := hset ▸ hu1
    have hv2 : (pick L1).2.1 ∈ S.filter (fun x => x ∈ L2) := hset ▸ hv1
    have h1 := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L1).mp hL1)
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2 hne
    have h2 := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L2).mp hL2)
      (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 hne
    exact h1.symm.trans h2
  let Q := L4.image pick
  have hQcard : Q.card = L4.card := Finset.card_image_of_injOn hpick_inj
  have hQge : (c / 12) * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
    rw [hQcard]
    exact hL4_ge
  have hQord : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2 := by
    intro q hq
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hq
    exact (hpick_spec L hL).2
  have hQdist : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro q hq
    have h := hQord q hq
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  have hQuniq : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r := by
    intro q hq r hr h2
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp hr
    have hs1 := (hpick_spec L1 hL1).1
    have hs2 := (hpick_spec L2 hL2).1
    rw [← hs1, ← hs2] at h2
    have hgt1 : 1 < ((S.filter (fun x => x ∈ L1)) ∩ (S.filter (fun x => x ∈ L2))).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hu1 : u ∈ L1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hu2 : u ∈ L2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    have hv1 : v ∈ L1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
    have hv2 : v ∈ L2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    have h1 := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L1).mp hL1) hu1 hv1 huv
    have h2' := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L2).mp hL2) hu2 hv2 huv
    have hLeq : L1 = L2 := h1.symm.trans h2'
    rw [hLeq]
  have hdeg_eq : ∀ p ∈ S,
      (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card =
      (L4.filter (fun L => p ∈ L)).card := by
    intro p hp
    have hfilt_eq : Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
        (L4.filter (fun L => p ∈ L)).image pick := by
      ext q
      simp only [Q, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨L, hL, rfl⟩, hpq⟩
        have hs := (hpick_spec L hL).1
        have hpSL : p ∈ S.filter (fun x => x ∈ L) := by
          rw [hs]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hpq
        exact ⟨L, ⟨hL, (Finset.mem_filter.mp hpSL).2⟩, rfl⟩
      · rintro ⟨L, ⟨hL, hpL⟩, rfl⟩
        have hs := (hpick_spec L hL).1
        have hpSL : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
        rw [hs] at hpSL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpSL
        exact ⟨⟨L, hL, rfl⟩, hpSL⟩
    rw [hfilt_eq]
    exact Finset.card_image_of_injOn (hpick_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have hstar : ∀ p ∈ S, 3 * (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ≤ S.card := by
    intro p hp
    rw [hdeg_eq p hp]
    exact (card_adj_eq_three_mul_deg S hp).2
  obtain ⟨hend, hint, htot, henergy⟩ := ordered_quad_incidence_identities S Q hQdist
  obtain ⟨W, D, hWS, hWcard, hDge, hDle, hWdeg⟩ := hshell S Q hN1 hQge hstar htot
  have hlt := hsparse S W Q D hN2 h5 hQord hQuniq hend hint henergy hWS hWcard hDge hDle hWdeg
  exact hlt.not_ge hQge

end OMA.R_Erdos101_erdos_101_R15_H2_R3
