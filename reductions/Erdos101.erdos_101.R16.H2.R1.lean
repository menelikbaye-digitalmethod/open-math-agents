import OMAReductions.R_Erdos101_erdos_101_R16

-- Reduction Erdos101.erdos_101.R16.H2.R1 of step Erdos101.erdos_101.R16.H2
-- Credit: @zzzfu411

/-!
# Degree-Threshold Reduction of Rich 3-Stars to Dense Double-Pencil Pairs (`R16.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R16.H2` (vanishing density of rich 3-stars of four-point lines
under `NonCollinearFor 5`) into two components:
1. `H1`: Pure finite Cauchy-Schwarz common-neighbor supersaturation: a linear-size subset `H ⊆ S`
   in which every vertex has linear neighborhood `adj b ⊆ S` yields quadratically many ordered
   distinct pairs `(b₁, b₂) ∈ H × H` with linearly many common neighbors in `adj b₁ ∩ adj b₂`.
2. `H2`: Open geometric core: under `NonCollinearFor 5`, the number of ordered distinct pairs
   `(b₁, b₂) ∈ S × S` sharing at least `ρ |S|` non-collinear common four-point-line neighbors
   `x ∈ S` (with both `line[ℝ, b₁, x]` and `line[ℝ, b₂, x]` in `linesWithPointsFor 4 S`) is
   strictly less than `ρ |S|²` for large `|S|`.

Inside this reduction file we prove the full geometric and combinatorial bridge:
- finite representation of `linesWithPointsFor 4 S`, exact four-point intersection cardinality,
  and two-point line uniqueness;
- pairwise disjointness of four-point-line rays through any `b ∈ S`, establishing the exact
  four-point-line neighborhood identity `|adj(b)| = 3 deg(b)` and the linear-space cap
  `3 deg(b) ≤ |S| - 1`;
- the cubic 3-star upper bound `|R₃(S)| ≤ 27 ∑_{b ∈ S} deg(b)³`;
- degree-threshold splitting at `η = min (c / 54) (1 / 2)` producing a linear-size set of
  high-degree centers;
- elimination of the at most `4` collinear points on `line[ℝ, b₁, b₂]` via `NonCollinearFor 5`
  to pass from `H1` to a contradiction with `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R16_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Finite Cauchy-Schwarz common-neighbor supersaturation: if `H ⊆ S` has size at least `β |S|`
and every `b ∈ H` has a neighborhood `adj b ⊆ S` of size at least `α |S|`, then at least
`ρ |S|²` ordered distinct pairs `(b₁, b₂) ∈ H × H` satisfy `|adj b₁ ∩ adj b₂| ≥ ρ |S|`. -/
def H1 : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S H : Finset ℝ²), N ≤ S.card → H ⊆ S → β * (S.card : ℝ) ≤ (H.card : ℝ) →
      ∀ adj : ℝ² → Finset ℝ²,
        (∀ b ∈ H, adj b ⊆ S ∧ α * (S.card : ℝ) ≤ ((adj b).card : ℝ)) →
        ρ * (S.card : ℝ) ^ 2 ≤
          (((H ×ˢ H).filter (fun p : ℝ² × ℝ² =>
            p.1 ≠ p.2 ∧ ρ * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))).card : ℝ)

/-- Open geometric core: with no five collinear points, fewer than `ρ |S|²` ordered distinct pairs
`(b₁, b₂) ∈ S × S` share at least `ρ |S|` non-collinear common four-point-line neighbors. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S).filter (fun p : ℝ² × ℝ² =>
      p.1 ≠ p.2 ∧
      ρ * (S.card : ℝ) ≤
        ((S.filter (fun x : ℝ² =>
          ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²) ∧
          line[ℝ, p.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, p.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) <
      ρ * (S.card : ℝ) ^ 2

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

lemma card_collinear_le_four (S : Finset ℝ²) (h5 : NonCollinearFor 5 (S : Set ℝ²))
    {a b : ℝ²} (hab : a ≠ b) :
    (S.filter (fun x => Collinear ℝ ({a, b, x} : Set ℝ²))).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (S.filter (fun x => Collinear ℝ ({a, b, x} : Set ℝ²))).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge5
  have hAS : (A : Set ℝ²) ⊆ (S : Set ℝ²) := by
    intro x hx
    exact (Finset.mem_filter.mp (hAsub hx)).1
  have hAline : (A : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := by
    intro x hx
    have hcol : Collinear ℝ ({a, b, x} : Set ℝ²) := (Finset.mem_filter.mp (hAsub hx)).2
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab
  have hAcol : Collinear ℝ (A : Set ℝ²) := (collinear_line_coe a b).subset hAline
  exact h5 (A : Set ℝ²) hAS A.finite_toSet (by rw [Set.ncard_coe_finset]; exact hAcard) hAcol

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

lemma card_rich_three_stars_le (S : Finset ℝ²) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card) ≤
      27 * ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card ^ 3 := by
  intro L4
  let adj (b : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let R3 := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (b, a1, a2, a3) := q
    a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
    line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
    line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
    line[ℝ, a2, b] ≠ line[ℝ, a3, b])
  have hsub : R3 ⊆ S.biUnion (fun b => ({b} : Finset ℝ²) ×ˢ (adj b ×ˢ adj b ×ˢ adj b)) := by
    intro q hq
    rcases q with ⟨b, a1, a2, a3⟩
    obtain ⟨hmem, h1, h2, h3, hL1, hL2, hL3, _, _, _⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_product] at hmem
    rcases hmem with ⟨hbS, ha1S, ha2S, ha3S⟩
    refine Finset.mem_biUnion.mpr ⟨b, hbS, ?_⟩
    simp only [Finset.mem_product, Finset.mem_singleton, adj, Finset.mem_filter]
    refine ⟨trivial, ⟨ha1S, h1, ?_⟩, ⟨ha2S, h2, ?_⟩, ⟨ha3S, h3, ?_⟩⟩
    · rwa [Set.pair_comm]
    · rwa [Set.pair_comm]
    · rwa [Set.pair_comm]
  have hcard_le : R3.card ≤ ∑ b ∈ S, (adj b).card ^ 3 := by
    calc R3.card
      _ ≤ (S.biUnion (fun b => ({b} : Finset ℝ²) ×ˢ (adj b ×ˢ adj b ×ˢ adj b))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ S, (({b} : Finset ℝ²) ×ˢ (adj b ×ˢ adj b ×ˢ adj b)).card :=
          Finset.card_biUnion_le
      _ = ∑ b ∈ S, (adj b).card ^ 3 := by
          refine Finset.sum_congr rfl ?_
          intro b _
          simp only [Finset.card_product, Finset.card_singleton, one_mul]
          ring
  have hsum_eq : ∑ b ∈ S, (adj b).card ^ 3 = 27 * ∑ b ∈ S, (L4.filter (fun L => b ∈ L)).card ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hdeg := (card_adj_eq_three_mul_deg S hb).1
    rw [hdeg]
    ring
  exact hcard_le.trans_eq hsum_eq

lemma high_deg_centers_of_dense_three_stars (S : Finset ℝ²) {c : ℝ} (hc : 0 < c)
    (hSpos : 0 < S.card)
    (hge : c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ)) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    let η : ℝ := min (c / 54) (1 / 2)
    (c / 2) * (S.card : ℝ) ≤
      ((S.filter (fun b => η * (S.card : ℝ) ≤ ((L4.filter (fun L => b ∈ L)).card : ℝ))).card : ℝ) := by
  intro L4 η
  let deg (b : ℝ²) : ℕ := (L4.filter (fun L => b ∈ L)).card
  let S_hi := S.filter (fun b => η * (S.card : ℝ) ≤ (deg b : ℝ))
  let S_lo := S.filter (fun b => ¬ (η * (S.card : ℝ) ≤ (deg b : ℝ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_c : η ≤ c / 54 := min_le_left _ _
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_cube : 27 * η ^ 3 ≤ c / 2 := by
    have hη_le_one : η ≤ 1 := hη_le_half.trans (by norm_num)
    have hsq : η ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hR3 : c * (S.card : ℝ) ^ 4 ≤ 27 * ∑ b ∈ S, ((deg b : ℝ) ^ 3) := by
    have hnat : (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ) ≤
        ((27 * ∑ b ∈ S, deg b ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast card_rich_three_stars_le S
    have hcast : ((27 * ∑ b ∈ S, deg b ^ 3 : ℕ) : ℝ) = 27 * ∑ b ∈ S, ((deg b : ℝ) ^ 3) := by
      push_cast
      rfl
    exact hge.trans (hcast ▸ hnat)
  have hsplit : ∑ b ∈ S, ((deg b : ℝ) ^ 3) =
      ∑ b ∈ S_hi, ((deg b : ℝ) ^ 3) + ∑ b ∈ S_lo, ((deg b : ℝ) ^ 3) := by
    exact (Finset.sum_filter_add_sum_filter_not S
      (fun b => η * (S.card : ℝ) ≤ (deg b : ℝ)) (fun b => (deg b : ℝ) ^ 3)).symm
  have hlo : 27 * ∑ b ∈ S_lo, ((deg b : ℝ) ^ 3) ≤ (c / 2) * (S.card : ℝ) ^ 4 := by
    have hterm : ∑ b ∈ S_lo, ((deg b : ℝ) ^ 3) ≤ ∑ _b ∈ S_lo, (η * (S.card : ℝ)) ^ 3 := by
      refine Finset.sum_le_sum ?_
      intro b hb
      have hlt : (deg b : ℝ) < η * (S.card : ℝ) := not_le.mp (Finset.mem_filter.mp hb).2
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 3
    have hSlo_le : (S_lo.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc 27 * ∑ b ∈ S_lo, ((deg b : ℝ) ^ 3)
      _ ≤ 27 * ∑ _b ∈ S_lo, (η * (S.card : ℝ)) ^ 3 := by gcongr
      _ = 27 * ((S_lo.card : ℝ) * (η * (S.card : ℝ)) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 27 * ((S.card : ℝ) * (η * (S.card : ℝ)) ^ 3) := by
          have hpow_nn : 0 ≤ (η * (S.card : ℝ)) ^ 3 := by positivity
          gcongr
      _ = (27 * η ^ 3) * (S.card : ℝ) ^ 4 := by ring
      _ ≤ (c / 2) * (S.card : ℝ) ^ 4 := by
          have h4_nn : 0 ≤ (S.card : ℝ) ^ 4 := by positivity
          gcongr
  have hhi : 27 * ∑ b ∈ S_hi, ((deg b : ℝ) ^ 3) ≤ (S_hi.card : ℝ) * (S.card : ℝ) ^ 3 := by
    calc 27 * ∑ b ∈ S_hi, ((deg b : ℝ) ^ 3)
      _ = ∑ b ∈ S_hi, (3 * (deg b : ℝ)) ^ 3 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro b _
          ring
      _ ≤ ∑ _b ∈ S_hi, (S.card : ℝ) ^ 3 := by
          refine Finset.sum_le_sum ?_
          intro b hb
          have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
          have h3d : (3 * (deg b : ℝ)) ≤ (S.card : ℝ) := by
            exact_mod_cast (card_adj_eq_three_mul_deg S hbS).2
          exact pow_le_pow_left₀ (by positivity) h3d 3
      _ = (S_hi.card : ℝ) * (S.card : ℝ) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb : c * (S.card : ℝ) ^ 4 ≤
      (S_hi.card : ℝ) * (S.card : ℝ) ^ 3 + (c / 2) * (S.card : ℝ) ^ 4 := by
    rw [hsplit, mul_add] at hR3
    linarith
  have hpos_n3 : (0 : ℝ) < (S.card : ℝ) ^ 3 := by
    have hpos_n : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
    positivity
  have hmul : (c / 2) * (S.card : ℝ) * (S.card : ℝ) ^ 3 ≤ (S_hi.card : ℝ) * (S.card : ℝ) ^ 3 := by
    nlinarith
  exact le_of_mul_le_mul_right hmul hpos_n3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R16.H2 := by
  intro h1 h2 c hc
  let η : ℝ := min (c / 54) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨ρ1, hρ1, N1, hpair⟩ := h1 (3 * η) (c / 2) (by positivity) (by positivity)
  obtain ⟨N2, hsparse⟩ := h2 (ρ1 / 2) (by positivity)
  refine ⟨max N1 (max N2 (Nat.ceil (8 / ρ1) + 1)), fun S hN h5 => ?_⟩
  have hN1 : N1 ≤ S.card := (le_max_left _ _).trans hN
  have hN2 : N2 ≤ S.card := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : Nat.ceil (8 / ρ1) + 1 ≤ S.card :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hSpos : 0 < S.card := by omega
  have hfour : (4 : ℝ) ≤ (ρ1 / 2) * (S.card : ℝ) := by
    have hceil : 8 / ρ1 ≤ (S.card : ℝ) := by
      have h1' : (Nat.ceil (8 / ρ1) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : Nat.ceil (8 / ρ1) ≤ S.card)
      exact (Nat.le_ceil (8 / ρ1)).trans h1'
    have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ ρ1 / 2)
    have hsimp : (ρ1 / 2) * (8 / ρ1) = 4 := by field_simp; ring
    linarith
  by_contra hnot
  have hge : c * (S.card : ℝ) ^ 4 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ) := le_of_not_gt hnot
  let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
    (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let S_hi := S.filter (fun b => η * (S.card : ℝ) ≤ ((L4.filter (fun L => b ∈ L)).card : ℝ))
  let adj (b : ℝ²) : Finset ℝ² :=
    S.filter (fun x => x ≠ b ∧ line[ℝ, b, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hShi_card : (c / 2) * (S.card : ℝ) ≤ (S_hi.card : ℝ) :=
    high_deg_centers_of_dense_three_stars S hc hSpos hge
  have hadj : ∀ b ∈ S_hi, adj b ⊆ S ∧ (3 * η) * (S.card : ℝ) ≤ ((adj b).card : ℝ) := by
    intro b hb
    obtain ⟨hbS, hbdeg⟩ := Finset.mem_filter.mp hb
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hcard_eq : ((adj b).card : ℝ) = 3 * ((L4.filter (fun L => b ∈ L)).card : ℝ) := by
      exact_mod_cast (card_adj_eq_three_mul_deg S hbS).1
    rw [hcard_eq]
    linarith
  have hgood := hpair S S_hi hN1 (Finset.filter_subset _ _) hShi_card adj hadj
  have hsub_pairs :
      (S_hi ×ˢ S_hi).filter (fun p : ℝ² × ℝ² =>
        p.1 ≠ p.2 ∧ ρ1 * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ)) ⊆
      (S ×ˢ S).filter (fun p : ℝ² × ℝ² =>
        p.1 ≠ p.2 ∧
        (ρ1 / 2) * (S.card : ℝ) ≤
          ((S.filter (fun x : ℝ² =>
            ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²) ∧
            line[ℝ, p.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, p.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)) := by
    intro p hp
    obtain ⟨hp_mem, hp_ne, hp_cnt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hp1).1, (Finset.mem_filter.mp hp2).1⟩, hp_ne, ?_⟩
    let common := adj p.1 ∩ adj p.2
    let nc := common.filter (fun x => ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²))
    let col := common.filter (fun x => Collinear ℝ ({p.1, p.2, x} : Set ℝ²))
    have hpart : common.card = nc.card + col.card := by
      have h := Finset.sum_filter_add_sum_filter_not common
        (fun x => Collinear ℝ ({p.1, p.2, x} : Set ℝ²)) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
      change col.card + nc.card = common.card at h
      omega
    have hcol_le : col.card ≤ 4 := by
      have hcol_sub : col ⊆ S.filter (fun x => Collinear ℝ ({p.1, p.2, x} : Set ℝ²)) := by
        intro x hx
        obtain ⟨hx_c, hx_col⟩ := Finset.mem_filter.mp hx
        have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_inter.mp hx_c).1).1
        exact Finset.mem_filter.mpr ⟨hxS, hx_col⟩
      exact (Finset.card_le_card hcol_sub).trans (card_collinear_le_four S h5 hp_ne)
    have hnc_sub : nc ⊆ S.filter (fun x : ℝ² =>
        ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²) ∧
        line[ℝ, p.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²)) := by
      intro x hx
      obtain ⟨hx_c, hx_nc⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx_c
      obtain ⟨hxS, _, hL1⟩ := Finset.mem_filter.mp hx1
      obtain ⟨_, _, hL2⟩ := Finset.mem_filter.mp hx2
      exact Finset.mem_filter.mpr ⟨hxS, hx_nc, hL1, hL2⟩
    have hnc_le : (nc.card : ℝ) ≤
        ((S.filter (fun x : ℝ² =>
          ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²) ∧
          line[ℝ, p.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, p.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hnc_sub
    have hpart_r : (common.card : ℝ) = (nc.card : ℝ) + (col.card : ℝ) := by exact_mod_cast hpart
    have hcol_r : (col.card : ℝ) ≤ 4 := by exact_mod_cast hcol_le
    linarith
  have hlower : (ρ1 / 2) * (S.card : ℝ) ^ 2 ≤
      (((S ×ˢ S).filter (fun p : ℝ² × ℝ² =>
        p.1 ≠ p.2 ∧
        (ρ1 / 2) * (S.card : ℝ) ≤
          ((S.filter (fun x : ℝ² =>
            ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²) ∧
            line[ℝ, p.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, p.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) := by
    have hcard_mono :
        (((S_hi ×ˢ S_hi).filter (fun p : ℝ² × ℝ² =>
          p.1 ≠ p.2 ∧ ρ1 * (S.card : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ))).card : ℝ) ≤
        (((S ×ˢ S).filter (fun p : ℝ² × ℝ² =>
          p.1 ≠ p.2 ∧
          (ρ1 / 2) * (S.card : ℝ) ≤
            ((S.filter (fun x : ℝ² =>
              ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²) ∧
              line[ℝ, p.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
              line[ℝ, p.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_pairs
    have hhalf : (ρ1 / 2) * (S.card : ℝ) ^ 2 ≤ ρ1 * (S.card : ℝ) ^ 2 := by nlinarith [sq_nonneg (S.card : ℝ)]
    exact hhalf.trans (hgood.trans hcard_mono)
  exact (hsparse S hN2 h5).not_ge hlower

end OMA.R_Erdos101_erdos_101_R16_H2_R1
