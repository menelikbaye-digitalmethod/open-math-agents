import OMAReductions.R_Erdos101_erdos_101_R17

-- Reduction Erdos101.erdos_101.R17.H2.R3 of step Erdos101.erdos_101.R17.H2
-- Credit: @zzzfu411

/-!
# Four-Partite Transversal Coloring and Partial-Quasigroup Reduction for Rich 4-Stars (`R17.H2.R3`)

Reduces `OMA.R_Erdos101_erdos_101_R17.H2` (vanishing `o(|S|⁵)` density of rich 4-stars of
four-point lines in a five-free planar set `S ⊆ ℝ²`) into two components orthogonal to
two-center pencil extraction:
1. `H1`: Pure finite 4-partite transversal coloring lemma: every 4-uniform hypergraph
   `F ⊆ S.powersetCard 4` admits pairwise disjoint vertex classes `V₀, V₁, V₂, V₃ ⊆ S` such that
   at least a `3 / 32 = 4! / 4⁴` fraction of edges of `F` meet each class in exactly one vertex.
2. `H2`: Open geometric core: sparsity `|Q| < ρ |S|²` of collinear 4-partite partial quasigroups
   `Q ⊆ V₀ × V₁ × V₂ × V₃` inside a five-free set `S` where all four vertex classes have linear
   size `|V_i| ≥ ρ |S|` and any two coordinates of a quadruple `q ∈ Q` uniquely determine `q`.

Inside this reduction file we prove the complete geometric and combinatorial bridge:
- finite representation of `linesWithPointsFor 4 S`, two-point line uniqueness, and bijection
  with the collinear linear 4-uniform hypergraph `F ⊆ S.powersetCard 4`;
- star-ray disjointness establishing `|adj(b)| = 3 deg(b) ≤ |S| - 1`, exact incidence double
  counting `∑_{b ∈ S} deg(b) = 4 |F|`, quartic star upper bound `|R₄(S)| ≤ 81 ∑ deg(b)⁴`, and
  the quadratic line-density bridge `|R₄(S)| ≤ 12 |S|³ |F|`;
- explicit construction of the collinear partial quasigroup `Q ⊆ V₀ × V₁ × V₂ × V₃` from the
  transversal edges `T ⊆ F`, proof of `|T| ≤ |Q|`, all six two-coordinate uniqueness laws, and
  linear lower bounds `(c / 128) |S| ≤ |V_i|` for all four classes `V₀, V₁, V₂, V₃`.
-/

namespace OMA.R_Erdos101_erdos_101_R17_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Pure finite 4-partite transversal extraction: every 4-uniform family `F ⊆ S.powersetCard 4`
admits four pairwise disjoint subsets `V₀, V₁, V₂, V₃ ⊆ S` such that at least `3 / 32` of the
edges in `F` meet each `V_i` in a single vertex. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (F : Finset (Finset ℝ²)), F ⊆ S.powersetCard 4 →
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      3 * F.card ≤ 32 * (F.filter (fun e =>
        (e ∩ V0).card = 1 ∧ (e ∩ V1).card = 1 ∧
        (e ∩ V2).card = 1 ∧ (e ∩ V3).card = 1)).card

/-- Open geometric core: no large five-free planar set `S` supports four pairwise disjoint linear-size
classes `V₀, V₁, V₂, V₃ ⊆ S` (`|V_i| ≥ ρ |S|`) and a collinear 4-partite partial quasigroup
`Q ⊆ V₀ × V₁ × V₂ × V₃` of size `|Q| ≥ ρ |S|²` in which any two coordinates determine the tuple. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S V0 V1 V2 V3 : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
    Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
    Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
    ρ * (S.card : ℝ) ≤ (V0.card : ℝ) → ρ * (S.card : ℝ) ≤ (V1.card : ℝ) →
    ρ * (S.card : ℝ) ≤ (V2.card : ℝ) → ρ * (S.card : ℝ) ≤ (V3.card : ℝ) →
    ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²), Q ⊆ V0 ×ˢ V1 ×ˢ V2 ×ˢ V3 →
      (∀ q ∈ Q, Collinear ℝ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set ℝ²)) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
        q = r) →
      (Q.card : ℝ) < ρ * (S.card : ℝ) ^ 2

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

lemma collinear_line_coe (a b : ℝ²) :
    Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
  rw [collinear_iff_finrank_le_one]
  have hvs : vectorSpan ℝ (line[ℝ, a, b] : Set ℝ²) = (line[ℝ, a, b]).direction := by
    rw [← direction_affineSpan, AffineSubspace.affineSpan_coe]
  rw [hvs, direction_affineSpan, vectorSpan_pair]
  by_cases h : a -ᵥ b = 0
  · rw [h]
    have hbot : (ℝ ∙ (0 : ℝ²)) = ⊥ := le_antisymm (Submodule.span_le.mpr (by simp)) bot_le
    rw [hbot]
    simp
  · rw [finrank_span_singleton h]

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

lemma card_rich_four_stars_le_twelve_mul_lines (S : Finset ℝ²) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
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
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card) ≤
      12 * S.card ^ 3 * L4.card := by
  intro L4
  let adj (b : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let R4 := (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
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
  have hsub : R4 ⊆ S.biUnion (fun b => ({b} : Finset ℝ²) ×ˢ (adj b ×ˢ adj b ×ˢ adj b ×ˢ adj b)) := by
    intro q hq
    rcases q with ⟨b, a1, a2, a3, a4⟩
    obtain ⟨hmem, h1, h2, h3, h4, hL1, hL2, hL3, hL4, _, _, _, _, _, _⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_product] at hmem
    rcases hmem with ⟨hbS, ha1S, ha2S, ha3S, ha4S⟩
    refine Finset.mem_biUnion.mpr ⟨b, hbS, ?_⟩
    simp only [Finset.mem_product, Finset.mem_singleton, adj, Finset.mem_filter]
    refine ⟨trivial, ⟨ha1S, h1, ?_⟩, ⟨ha2S, h2, ?_⟩, ⟨ha3S, h3, ?_⟩, ⟨ha4S, h4, ?_⟩⟩
    · rwa [Set.pair_comm]
    · rwa [Set.pair_comm]
    · rwa [Set.pair_comm]
    · rwa [Set.pair_comm]
  have hR4_le : R4.card ≤ ∑ b ∈ S, (adj b).card ^ 4 := by
    calc R4.card
      _ ≤ (S.biUnion (fun b => ({b} : Finset ℝ²) ×ˢ (adj b ×ˢ adj b ×ˢ adj b ×ˢ adj b))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ S, (({b} : Finset ℝ²) ×ˢ (adj b ×ˢ adj b ×ˢ adj b ×ˢ adj b)).card :=
          Finset.card_biUnion_le
      _ = ∑ b ∈ S, (adj b).card ^ 4 := by
          refine Finset.sum_congr rfl ?_
          intro b _
          simp only [Finset.card_product, Finset.card_singleton, one_mul]
          ring
  have hterm_le : ∑ b ∈ S, (adj b).card ^ 4 ≤ ∑ b ∈ S, S.card ^ 3 * (3 * (L4.filter (fun L => b ∈ L)).card) := by
    refine Finset.sum_le_sum ?_
    intro b hb
    obtain ⟨heq, hle⟩ := card_adj_eq_three_mul_deg S hb
    rw [heq]
    have hpow3 : (3 * (L4.filter (fun L => b ∈ L)).card) ^ 3 ≤ S.card ^ 3 :=
      Nat.pow_le_pow_left hle 3
    calc (3 * (L4.filter (fun L => b ∈ L)).card) ^ 4
      _ = (3 * (L4.filter (fun L => b ∈ L)).card) ^ 3 * (3 * (L4.filter (fun L => b ∈ L)).card) := by ring
      _ ≤ S.card ^ 3 * (3 * (L4.filter (fun L => b ∈ L)).card) :=
          Nat.mul_le_mul_right _ hpow3
  have hsum_eq : ∑ b ∈ S, S.card ^ 3 * (3 * (L4.filter (fun L => b ∈ L)).card) =
      12 * S.card ^ 3 * L4.card := by
    have hinc := incidence_sum_fourLines S
    calc ∑ b ∈ S, S.card ^ 3 * (3 * (L4.filter (fun L => b ∈ L)).card)
      _ = ∑ b ∈ S, (3 * S.card ^ 3) * (L4.filter (fun L => b ∈ L)).card := by
          refine Finset.sum_congr rfl ?_
          intro b _
          ring
      _ = (3 * S.card ^ 3) * ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card :=
          (Finset.mul_sum ..).symm
      _ = (3 * S.card ^ 3) * (4 * L4.card) := by rw [hinc]
      _ = 12 * S.card ^ 3 * L4.card := by ring
  exact (hR4_le.trans hterm_le).trans_eq hsum_eq

lemma fourSubset_family_props (S : Finset ℝ²) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    let F := L4.image (fun L => S.filter (fun x => x ∈ L))
    F ⊆ S.powersetCard 4 ∧
    F.card = L4.card ∧
    (∀ e ∈ F, Collinear ℝ (e : Set ℝ²)) ∧
    (∀ e1 ∈ F, ∀ e2 ∈ F, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1) := by
  intro L4 F
  have hFsub : F ⊆ S.powersetCard 4 := by
    intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, card_on_fourLine S ((mem_fourLines_iff S L).mp hL)⟩
  have hinj : Set.InjOn (fun L : AffineSubspace ℝ ℝ² => S.filter (fun x => x ∈ L)) (L4 : Set _) := by
    intro L1 hL1 L2 hL2 heq
    dsimp only at heq
    have hL1m := (mem_fourLines_iff S L1).mp hL1
    have hL2m := (mem_fourLines_iff S L2).mp hL2
    have hgt1 : 1 < (S.filter (fun x => x ∈ L1)).card := by rw [card_on_fourLine S hL1m]; omega
    obtain ⟨u, hu1, v, hv1, huv⟩ := Finset.one_lt_card.mp hgt1
    have hu2 : u ∈ S.filter (fun x => x ∈ L2) := heq ▸ hu1
    have hv2 : v ∈ S.filter (fun x => x ∈ L2) := heq ▸ hv1
    have h1 := line_eq_of_mem_fourLine S hL1m (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2 huv
    have h2 := line_eq_of_mem_fourLine S hL2m (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv
    exact h1.symm.trans h2
  have hFcard : F.card = L4.card := Finset.card_image_of_injOn hinj
  have hFcol : ∀ e ∈ F, Collinear ℝ (e : Set ℝ²) := by
    intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    rcases ((mem_fourLines_iff S L).mp hL).1 with ⟨p, _, q, _, _, rfl⟩
    refine (collinear_line_coe p q).subset ?_
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hFlin : ∀ e1 ∈ F, ∀ e2 ∈ F, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1 := by
    intro e1 he1 e2 he2 hne
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp he2
    by_contra hgt
    have hgt1 : 1 < ((S.filter (fun x => x ∈ L1)) ∩ (S.filter (fun x => x ∈ L2))).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hu1 : u ∈ L1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
    have hu2 : u ∈ L2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    have hv1 : v ∈ L1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
    have hv2 : v ∈ L2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    have h1 := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L1).mp hL1) hu1 hv1 huv
    have h2 := line_eq_of_mem_fourLine S ((mem_fourLines_iff S L2).mp hL2) hu2 hv2 huv
    have hLeq : L1 = L2 := h1.symm.trans h2
    exact hne (by rw [hLeq])
  exact ⟨hFsub, hFcard, hFcol, hFlin⟩

lemma transversal_to_quasigroup (S V0 V1 V2 V3 : Finset ℝ²) (F : Finset (Finset ℝ²))
    (hFsub : F ⊆ S.powersetCard 4)
    (hFcol : ∀ e ∈ F, Collinear ℝ (e : Set ℝ²))
    (hFlin : ∀ e1 ∈ F, ∀ e2 ∈ F, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1)
    (h01 : Disjoint V0 V1) (h02 : Disjoint V0 V2) (h03 : Disjoint V0 V3)
    (h12 : Disjoint V1 V2) (h13 : Disjoint V1 V3) (h23 : Disjoint V2 V3) :
    let T := F.filter (fun e =>
      (e ∩ V0).card = 1 ∧ (e ∩ V1).card = 1 ∧ (e ∩ V2).card = 1 ∧ (e ∩ V3).card = 1)
    let Q := (V0 ×ˢ V1 ×ˢ V2 ×ˢ V3).filter
      (fun q : ℝ² × ℝ² × ℝ² × ℝ² => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∈ T)
    T.card ≤ Q.card ∧
    (∀ q ∈ Q, Collinear ℝ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set ℝ²)) ∧
    (∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r) ∧
    Q.card ≤ V0.card * V1.card ∧ Q.card ≤ V2.card * V3.card := by
  intro T Q
  have hT_sub_img : T ⊆ Q.image (fun q : ℝ² × ℝ² × ℝ² × ℝ² => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²)) := by
    intro e he
    obtain ⟨heF, h0, h1, h2, h3⟩ := Finset.mem_filter.mp he
    obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp h0
    obtain ⟨p1, hp1⟩ := Finset.card_eq_one.mp h1
    obtain ⟨p2, hp2⟩ := Finset.card_eq_one.mp h2
    obtain ⟨p3, hp3⟩ := Finset.card_eq_one.mp h3
    have hp0_mem : p0 ∈ e ∩ V0 := by rw [hp0]; simp
    have hp1_mem : p1 ∈ e ∩ V1 := by rw [hp1]; simp
    have hp2_mem : p2 ∈ e ∩ V2 := by rw [hp2]; simp
    have hp3_mem : p3 ∈ e ∩ V3 := by rw [hp3]; simp
    obtain ⟨hp0e, hp0V⟩ := Finset.mem_inter.mp hp0_mem
    obtain ⟨hp1e, hp1V⟩ := Finset.mem_inter.mp hp1_mem
    obtain ⟨hp2e, hp2V⟩ := Finset.mem_inter.mp hp2_mem
    obtain ⟨hp3e, hp3V⟩ := Finset.mem_inter.mp hp3_mem
    have hne01 : p0 ≠ p1 := fun h => Finset.disjoint_left.mp h01 hp0V (h ▸ hp1V)
    have hne02 : p0 ≠ p2 := fun h => Finset.disjoint_left.mp h02 hp0V (h ▸ hp2V)
    have hne03 : p0 ≠ p3 := fun h => Finset.disjoint_left.mp h03 hp0V (h ▸ hp3V)
    have hne12 : p1 ≠ p2 := fun h => Finset.disjoint_left.mp h12 hp1V (h ▸ hp2V)
    have hne13 : p1 ≠ p3 := fun h => Finset.disjoint_left.mp h13 hp1V (h ▸ hp3V)
    have hne23 : p2 ≠ p3 := fun h => Finset.disjoint_left.mp h23 hp2V (h ▸ hp3V)
    have hsub4 : ({p0, p1, p2, p3} : Finset ℝ²) ⊆ e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({p0, p1, p2, p3} : Finset ℝ²).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03])]
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13])]
      rw [Finset.card_pair hne23]
    have he4 : e.card = 4 := (Finset.mem_powersetCard.mp (hFsub heF)).2
    have heq : ({p0, p1, p2, p3} : Finset ℝ²) = e :=
      Finset.eq_of_subset_of_card_le hsub4 (by omega)
    refine Finset.mem_image.mpr ⟨(p0, p1, p2, p3), ?_, heq⟩
    refine Finset.mem_filter.mpr ⟨?_, heq.symm ▸ he⟩
    simp only [Finset.mem_product]
    exact ⟨hp0V, hp1V, hp2V, hp3V⟩
  have hT_le_Q : T.card ≤ Q.card :=
    (Finset.card_le_card hT_sub_img).trans Finset.card_image_le
  have hQcol : ∀ q ∈ Q, Collinear ℝ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set ℝ²) := by
    intro q hq
    have hmemF : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∈ F :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).1
    have hcol := hFcol _ hmemF
    have hcoe : (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) : Set ℝ²) =
        ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set ℝ²) := by
      ext x; simp
    exact hcoe ▸ hcol
  have hQeq_of_set_eq : ∀ q ∈ Q, ∀ r ∈ Q,
      ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) = ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) →
      q = r := by
    intro q hq r hr hset
    rcases q with ⟨q0, q1, q2, q3⟩
    rcases r with ⟨r0, r1, r2, r3⟩
    have hqV := (Finset.mem_filter.mp hq).1
    have hrV := (Finset.mem_filter.mp hr).1
    simp only [Finset.mem_product] at hqV hrV
    rcases hqV with ⟨hq0, hq1, hq2, hq3⟩
    rcases hrV with ⟨hr0, hr1, hr2, hr3⟩
    have hmem0 : q0 ∈ ({r0, r1, r2, r3} : Finset ℝ²) := hset ▸ by simp
    have hmem1 : q1 ∈ ({r0, r1, r2, r3} : Finset ℝ²) := hset ▸ by simp
    have hmem2 : q2 ∈ ({r0, r1, r2, r3} : Finset ℝ²) := hset ▸ by simp
    have hmem3 : q3 ∈ ({r0, r1, r2, r3} : Finset ℝ²) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1 hmem2 hmem3
    have e0 : q0 = r0 := by
      rcases hmem0 with h | h | h | h
      · exact h
      · exact (Finset.disjoint_left.mp h01 hq0 (h ▸ hr1)).elim
      · exact (Finset.disjoint_left.mp h02 hq0 (h ▸ hr2)).elim
      · exact (Finset.disjoint_left.mp h03 hq0 (h ▸ hr3)).elim
    have e1 : q1 = r1 := by
      rcases hmem1 with h | h | h | h
      · exact (Finset.disjoint_right.mp h01 hq1 (h ▸ hr0)).elim
      · exact h
      · exact (Finset.disjoint_left.mp h12 hq1 (h ▸ hr2)).elim
      · exact (Finset.disjoint_left.mp h13 hq1 (h ▸ hr3)).elim
    have e2 : q2 = r2 := by
      rcases hmem2 with h | h | h | h
      · exact (Finset.disjoint_right.mp h02 hq2 (h ▸ hr0)).elim
      · exact (Finset.disjoint_right.mp h12 hq2 (h ▸ hr1)).elim
      · exact h
      · exact (Finset.disjoint_left.mp h23 hq2 (h ▸ hr3)).elim
    have e3 : q3 = r3 := by
      rcases hmem3 with h | h | h | h
      · exact (Finset.disjoint_right.mp h03 hq3 (h ▸ hr0)).elim
      · exact (Finset.disjoint_right.mp h13 hq3 (h ▸ hr1)).elim
      · exact (Finset.disjoint_right.mp h23 hq3 (h ▸ hr2)).elim
      · exact h
    simp [e0, e1, e2, e3]
  have hQuniq : ∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r := by
    intro q hq r hr hpair
    have hqF : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∈ F :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).1
    have hrF : ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) ∈ F :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).1
    have hqV := (Finset.mem_filter.mp hq).1
    simp only [Finset.mem_product] at hqV
    rcases hqV with ⟨hq0, hq1, hq2, hq3⟩
    have htwo : 2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
        ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card := by
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hne : q.1 ≠ q.2.1 := fun h => Finset.disjoint_left.mp h01 hq0 (h ▸ hq1)
        calc 2 = ({q.1, q.2.1} : Finset ℝ²).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [ha, hb])
      · have hne : q.1 ≠ q.2.2.1 := fun h => Finset.disjoint_left.mp h02 hq0 (h ▸ hq2)
        calc 2 = ({q.1, q.2.2.1} : Finset ℝ²).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [ha, hb])
      · have hne : q.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp h03 hq0 (h ▸ hq3)
        calc 2 = ({q.1, q.2.2.2} : Finset ℝ²).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [ha, hb])
      · have hne : q.2.1 ≠ q.2.2.1 := fun h => Finset.disjoint_left.mp h12 hq1 (h ▸ hq2)
        calc 2 = ({q.2.1, q.2.2.1} : Finset ℝ²).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [ha, hb])
      · have hne : q.2.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp h13 hq1 (h ▸ hq3)
        calc 2 = ({q.2.1, q.2.2.2} : Finset ℝ²).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [ha, hb])
      · have hne : q.2.2.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp h23 hq2 (h ▸ hq3)
        calc 2 = ({q.2.2.1, q.2.2.2} : Finset ℝ²).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [ha, hb])
    have hset : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) =
        ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) := by
      by_contra hne
      have h1 := hFlin _ hqF _ hrF hne
      omega
    exact hQeq_of_set_eq q hq r hr hset
  have hQ01 : Q.card ≤ V0.card * V1.card := by
    have hinj : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.1)) (Q : Set _) := by
      intro q hq r hr heq
      have hpair : q.1 = r.1 ∧ q.2.1 = r.2.1 := Prod.mk.inj heq
      exact hQuniq q hq r hr (Or.inl hpair)
    have hsub : Q.image (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.1)) ⊆ V0 ×ˢ V1 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqV := (Finset.mem_filter.mp hq).1
      simp only [Finset.mem_product] at hqV ⊢
      exact ⟨hqV.1, hqV.2.1⟩
    calc Q.card
      _ = (Q.image (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (V0 ×ˢ V1).card := Finset.card_le_card hsub
      _ = V0.card * V1.card := Finset.card_product V0 V1
  have hQ23 : Q.card ≤ V2.card * V3.card := by
    have hinj : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.2.1, q.2.2.2)) (Q : Set _) := by
      intro q hq r hr heq
      have hpair : q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2 := Prod.mk.inj heq
      exact hQuniq q hq r hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpair)))))
    have hsub : Q.image (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.2.1, q.2.2.2)) ⊆ V2 ×ˢ V3 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqV := (Finset.mem_filter.mp hq).1
      simp only [Finset.mem_product] at hqV ⊢
      exact ⟨hqV.2.2.1, hqV.2.2.2⟩
    calc Q.card
      _ = (Q.image (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.2.1, q.2.2.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (V2 ×ˢ V3).card := Finset.card_le_card hsub
      _ = V2.card * V3.card := Finset.card_product V2 V3
  exact ⟨hT_le_Q, hQcol, hQuniq, hQ01, hQ23⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R17.H2 := by
  intro h1 h2 c hc
  obtain ⟨N, hN⟩ := h2 (c / 128) (by positivity)
  refine ⟨max N 1, fun S hS h5 => ?_⟩
  have hSN : N ≤ S.card := (le_max_left _ _).trans hS
  have hSpos : 0 < S.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hS)
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  by_contra hnot
  have hge : c * (S.card : ℝ) ^ 5 ≤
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
        line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ) := le_of_not_gt hnot
  let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
    (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let F := L4.image (fun L => S.filter (fun x => x ∈ L))
  obtain ⟨hFsub, hFcard, hFcol, hFlin⟩ := fourSubset_family_props S
  have hFge : (c / 12) * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    have hR4_le : (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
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
        12 * (S.card : ℝ) ^ 3 * (L4.card : ℝ) := by
      exact_mod_cast card_rich_four_stars_le_twelve_mul_lines S
    have hcomb : c * (S.card : ℝ) ^ 5 ≤ 12 * (S.card : ℝ) ^ 3 * (F.card : ℝ) := by
      rw [hFcard]
      exact hge.trans hR4_le
    have hpos12 : (0 : ℝ) < 12 * (S.card : ℝ) ^ 3 := by positivity
    have hmul : ((c / 12) * (S.card : ℝ) ^ 2) * (12 * (S.card : ℝ) ^ 3) ≤
        (F.card : ℝ) * (12 * (S.card : ℝ) ^ 3) := by
      linarith
    exact le_of_mul_le_mul_right hmul hpos12
  obtain ⟨V0, V1, V2, V3, hV0, hV1, hV2, hV3, h01, h02, h03, h12, h13, h23, h32⟩ := h1 S F hFsub
  let T := F.filter (fun e =>
    (e ∩ V0).card = 1 ∧ (e ∩ V1).card = 1 ∧ (e ∩ V2).card = 1 ∧ (e ∩ V3).card = 1)
  let Q := (V0 ×ˢ V1 ×ˢ V2 ×ˢ V3).filter
    (fun q : ℝ² × ℝ² × ℝ² × ℝ² => ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∈ T)
  obtain ⟨hT_le_Q, hQcol, hQuniq, hQ01, hQ23⟩ :=
    transversal_to_quasigroup S V0 V1 V2 V3 F hFsub hFcol hFlin h01 h02 h03 h12 h13 h23
  have hQge : (c / 128) * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
    have h32Q : (3 : ℝ) * (F.card : ℝ) ≤ 32 * (Q.card : ℝ) := by
      have hnat : 3 * F.card ≤ 32 * Q.card := h32.trans (Nat.mul_le_mul_left 32 hT_le_Q)
      exact_mod_cast hnat
    linarith
  have hV0_le : (V0.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hV0
  have hV1_le : (V1.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hV1
  have hV2_le : (V2.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hV2
  have hV3_le : (V3.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hV3
  have hQ01R : (Q.card : ℝ) ≤ (V0.card : ℝ) * (V1.card : ℝ) := by exact_mod_cast hQ01
  have hQ23R : (Q.card : ℝ) ≤ (V2.card : ℝ) * (V3.card : ℝ) := by exact_mod_cast hQ23
  have hV0_ge : (c / 128) * (S.card : ℝ) ≤ (V0.card : ℝ) := by
    have hmul : (c / 128) * (S.card : ℝ) * (S.card : ℝ) ≤ (V0.card : ℝ) * (S.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) V0.card]
    exact le_of_mul_le_mul_right hmul hSposR
  have hV1_ge : (c / 128) * (S.card : ℝ) ≤ (V1.card : ℝ) := by
    have hmul : (c / 128) * (S.card : ℝ) * (S.card : ℝ) ≤ (V1.card : ℝ) * (S.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) V1.card]
    exact le_of_mul_le_mul_right hmul hSposR
  have hV2_ge : (c / 128) * (S.card : ℝ) ≤ (V2.card : ℝ) := by
    have hmul : (c / 128) * (S.card : ℝ) * (S.card : ℝ) ≤ (V2.card : ℝ) * (S.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) V2.card]
    exact le_of_mul_le_mul_right hmul hSposR
  have hV3_ge : (c / 128) * (S.card : ℝ) ≤ (V3.card : ℝ) := by
    have hmul : (c / 128) * (S.card : ℝ) * (S.card : ℝ) ≤ (V3.card : ℝ) * (S.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) V3.card]
    exact le_of_mul_le_mul_right hmul hSposR
  have hlt := hN S V0 V1 V2 V3 hSN h5 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23
    hV0_ge hV1_ge hV2_ge hV3_ge Q (Finset.filter_subset _ _) hQcol hQuniq
  exact hlt.not_ge hQge

end OMA.R_Erdos101_erdos_101_R17_H2_R3
