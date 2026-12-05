import OMAReductions.R_Erdos101_erdos_101_R22

-- Reduction Erdos101.erdos_101.R22.H2.R2 of step Erdos101.erdos_101.R22.H2
-- Credit: @zzzfu411

/-!
# Minimum-Degree Core Pruning and Linear-Space Structure for Five-Free Four-Point Lines (`R22.H2.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R22.H2` into two components:
1. `H1`: Pure finite 4-uniform hypergraph minimum-degree core extraction: any family
   `F ⊆ S.powersetCard 4` of size `|F| ≥ ε |S|²` contains an induced sub-hypergraph `(W, Q)`
   (`W ⊆ S`, `Q ⊆ F`, every `e ∈ Q` contained in `W`) with `|Q| ≥ (ε / 2) |S|²` and minimum
   vertex degree `deg_Q(p) ≥ (ε / 2) |S|` for every `p ∈ W`.
2. `H2`: Open geometric core: sparsity `|Q| < η |W|²` (`0 < η < 1 / 28`) for five-free planar
   point sets `W` equipped with a collinear linear 4-uniform hypergraph `Q ⊆ W.powersetCard 4`
   having uniform minimum degree `η |W|`, star cap `3 deg_Q(p) ≤ |W| - 1`, incidence identity
   `∑ deg_Q = 4 |Q|`, and pair-packing bound `12 |Q| ≤ |W| (|W| - 1)`.

Inside this reduction file we prove the full geometric and hypergraph bridge:
- bijection between `linesWithPointsFor 4 S` and its collinear 4-subset family
  `F ⊆ S.powersetCard 4`, establishing `|F| = (linesWithPointsFor 4 S).ncard` and the linear-space
  property `|e₁ ∩ e₂| ≤ 1` for distinct `e₁, e₂ ∈ F`;
- star-ray disjointness `3 deg_Q(p) ≤ |W| - 1`, exact double counting `∑_{p ∈ W} deg_Q(p) = 4 |Q|`,
  and pair-packing `12 |Q| ≤ |W| (|W| - 1)` for every linear 4-uniform hypergraph `(W, Q)`;
- linear core size lower bound `(3 ε / 2) |S| ≤ |W|` so that large `|S|` forces large `|W|`.
-/

namespace OMA.R_Erdos101_erdos_101_R22_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Pure finite 4-uniform hypergraph minimum-degree core extraction: any `F ⊆ S.powersetCard 4`
with `|F| ≥ ε |S|²` contains an induced sub-hypergraph `(W, Q)` with `|Q| ≥ (ε / 2) |S|²` and
`deg_Q(p) ≥ (ε / 2) |S|` for every `p ∈ W`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (S : Finset ℝ²) (F : Finset (Finset ℝ²)),
    F ⊆ S.powersetCard 4 → ε * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) →
    ∃ (W : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      W ⊆ S ∧ Q ⊆ F ∧ (∀ e ∈ Q, e ⊆ W) ∧
      (ε / 2) * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
      ∀ p ∈ W, (ε / 2) * (S.card : ℝ) ≤ ((Q.filter (fun e => p ∈ e)).card : ℝ)

/-- Open geometric core: sparsity of five-free collinear linear 4-uniform hypergraphs `(W, Q)`
with uniform minimum degree `η |W|`, star degree cap, exact incidence sum, and pair-packing. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 28 → ∃ M : ℕ,
    ∀ (W : Finset ℝ²) (Q : Finset (Finset ℝ²)), M ≤ W.card →
      NonCollinearFor 5 (W : Set ℝ²) →
      Q ⊆ W.powersetCard 4 →
      (∀ e ∈ Q, Collinear ℝ (e : Set ℝ²)) →
      (∀ e1 ∈ Q, ∀ e2 ∈ Q, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1) →
      (∀ p ∈ W, η * (W.card : ℝ) ≤ ((Q.filter (fun e => p ∈ e)).card : ℝ)) →
      (∀ p ∈ W, 3 * (Q.filter (fun e => p ∈ e)).card ≤ W.card - 1) →
      (∑ p ∈ W, (Q.filter (fun e => p ∈ e)).card = 4 * Q.card) →
      12 * Q.card ≤ W.card * (W.card - 1) →
      (Q.card : ℝ) < η * (W.card : ℝ) ^ 2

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

lemma card_fourLines_eq_ncard (S : Finset ℝ²) :
    (((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))).card =
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
    (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hcoe : (L4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) := by
    ext L
    exact mem_fourLines_iff S L
  exact (Set.ncard_coe_finset L4).symm.trans (congrArg Set.ncard hcoe)

lemma card_on_fourLine (S : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun x => x ∈ L)).card = 4 := by
  have hset : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [and_comm]
  have hnc := hL.2
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

lemma line_eq_of_mem_fourLine (S : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {u v : ℝ²}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    line[ℝ, u, v] = L := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  exact OMA.R_Erdos101_erdos_101_R22.line_eq_of_mem_of_mem_of_ne huv hu hv

lemma fourSubset_family_props (S : Finset ℝ²) :
    let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
      (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
    let F := L4.image (fun L => S.filter (fun x => x ∈ L))
    F ⊆ S.powersetCard 4 ∧
    F.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard ∧
    (∀ e ∈ F, Collinear ℝ (e : Set ℝ²)) ∧
    (∀ e1 ∈ F, ∀ e2 ∈ F, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1) := by
  intro L4 F
  have hFsub : F ⊆ S.powersetCard 4 := by
    intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    have hLmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (mem_fourLines_iff S L).mp hL
    exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, card_on_fourLine S hLmem⟩
  have hinj : Set.InjOn (fun L : AffineSubspace ℝ ℝ² => S.filter (fun x => x ∈ L)) (L4 : Set _) := by
    intro L1 hL1 L2 hL2 heq
    have hL1m : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (mem_fourLines_iff S L1).mp hL1
    have hL2m : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (mem_fourLines_iff S L2).mp hL2
    have hc4 : (S.filter (fun x => x ∈ L1)).card = 4 := card_on_fourLine S hL1m
    have hgt1 : 1 < (S.filter (fun x => x ∈ L1)).card := by omega
    obtain ⟨u, hu1, v, hv1, huv⟩ := Finset.one_lt_card.mp hgt1
    dsimp only at heq
    have hu2 : u ∈ S.filter (fun x => x ∈ L2) := heq ▸ hu1
    have hv2 : v ∈ S.filter (fun x => x ∈ L2) := heq ▸ hv1
    have h1 := line_eq_of_mem_fourLine S hL1m (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2 huv
    have h2 := line_eq_of_mem_fourLine S hL2m (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv
    exact h1.symm.trans h2
  have hFcard : F.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
    rw [Finset.card_image_of_injOn hinj, card_fourLines_eq_ncard]
  have hFcol : ∀ e ∈ F, Collinear ℝ (e : Set ℝ²) := by
    intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    have hLmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (mem_fourLines_iff S L).mp hL
    rcases hLmem.1 with ⟨p, _, q, _, _, rfl⟩
    refine OMA.R_Erdos101_erdos_101_R22.collinear_subset_line (p := p) (q := q) ?_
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

lemma linear_four_hypergraph_star_cap (W : Finset ℝ²) (Q : Finset (Finset ℝ²))
    (hQsub : Q ⊆ W.powersetCard 4)
    (hQlin : ∀ e1 ∈ Q, ∀ e2 ∈ Q, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1)
    {p : ℝ²} (hp : p ∈ W) :
    3 * (Q.filter (fun e => p ∈ e)).card ≤ W.card - 1 := by
  let Qp := Q.filter (fun e => p ∈ e)
  have hdisj : (Qp : Set (Finset ℝ²)).PairwiseDisjoint (fun e => e.erase p) := by
    intro e1 he1 e2 he2 hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hxp : x ≠ p := (Finset.mem_erase.mp hx1).1
    have hxe1 : x ∈ e1 := (Finset.mem_erase.mp hx1).2
    have hxe2 : x ∈ e2 := (Finset.mem_erase.mp hx2).2
    have he1' := Finset.mem_filter.mp he1
    have he2' := Finset.mem_filter.mp he2
    have hpair : ({p, x} : Finset ℝ²) ⊆ e1 ∩ e2 := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨he1'.2, he2'.2⟩
      · exact Finset.mem_inter.mpr ⟨hxe1, hxe2⟩
    have h2 : 2 ≤ (e1 ∩ e2).card := by
      calc 2 = ({p, x} : Finset ℝ²).card := (Finset.card_pair hxp.symm).symm
        _ ≤ (e1 ∩ e2).card := Finset.card_le_card hpair
    have h1 := hQlin e1 he1'.1 e2 he2'.1 hne
    omega
  have hsub : Qp.biUnion (fun e => e.erase p) ⊆ W.erase p := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    have hxe' := Finset.mem_erase.mp hxe
    have heW : e ⊆ W := (Finset.mem_powersetCard.mp (hQsub (Finset.mem_filter.mp he).1)).1
    exact Finset.mem_erase.mpr ⟨hxe'.1, heW hxe'.2⟩
  have hcard_eq : (Qp.biUnion (fun e => e.erase p)).card = 3 * Qp.card := by
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ e ∈ Qp, (e.erase p).card = 3 := by
      intro e he
      have he' := Finset.mem_filter.mp he
      have he4 : e.card = 4 := (Finset.mem_powersetCard.mp (hQsub he'.1)).2
      rw [Finset.card_erase_of_mem he'.2, he4]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  calc 3 * Qp.card
    _ = (Qp.biUnion (fun e => e.erase p)).card := hcard_eq.symm
    _ ≤ (W.erase p).card := Finset.card_le_card hsub
    _ = W.card - 1 := Finset.card_erase_of_mem hp

lemma linear_four_hypergraph_incidence_sum (W : Finset ℝ²) (Q : Finset (Finset ℝ²))
    (hQsub : Q ⊆ W.powersetCard 4) :
    ∑ p ∈ W, (Q.filter (fun e => p ∈ e)).card = 4 * Q.card := by
  have hdouble : ∑ p ∈ W, (Q.filter (fun e => p ∈ e)).card =
      ∑ e ∈ Q, (W.filter (fun p => p ∈ e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hdouble]
  have hconst : ∀ e ∈ Q, (W.filter (fun p => p ∈ e)).card = 4 := by
    intro e he
    obtain ⟨heW, he4⟩ := Finset.mem_powersetCard.mp (hQsub he)
    have hfilt : W.filter (fun p => p ∈ e) = e := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hp => heW hp
    rw [hfilt, he4]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

lemma linear_four_hypergraph_pair_packing (W : Finset ℝ²) (Q : Finset (Finset ℝ²))
    (hQsub : Q ⊆ W.powersetCard 4)
    (hQlin : ∀ e1 ∈ Q, ∀ e2 ∈ Q, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1) :
    12 * Q.card ≤ W.card * (W.card - 1) := by
  have hsum := linear_four_hypergraph_incidence_sum W Q hQsub
  calc 12 * Q.card
    _ = 3 * (4 * Q.card) := by ring
    _ = 3 * ∑ p ∈ W, (Q.filter (fun e => p ∈ e)).card := by rw [hsum]
    _ = ∑ p ∈ W, 3 * (Q.filter (fun e => p ∈ e)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ W, (W.card - 1) :=
        Finset.sum_le_sum (fun p hp => linear_four_hypergraph_star_cap W Q hQsub hQlin hp)
    _ = W.card * (W.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R22.H2 := by
  intro h1 h2 ε hε hε14
  obtain ⟨M, hM⟩ := h2 (ε / 2) (by linarith) (by linarith)
  refine ⟨max 1 (Nat.ceil ((M : ℝ) / (3 * ε / 2)) + 1), fun S hN h5 _ _ => ?_⟩
  have hSpos : 0 < S.card := by
    have h1le : 1 ≤ S.card := (le_max_left _ _).trans hN
    omega
  have hNceil : (M : ℝ) ≤ (3 * ε / 2) * (S.card : ℝ) := by
    have h2le : Nat.ceil ((M : ℝ) / (3 * ε / 2)) + 1 ≤ S.card := (le_max_right _ _).trans hN
    have hleR : ((M : ℝ) / (3 * ε / 2)) ≤ (S.card : ℝ) := by
      have hcast : (Nat.ceil ((M : ℝ) / (3 * ε / 2)) : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((M : ℝ) / (3 * ε / 2)) ≤ S.card)
      exact (Nat.le_ceil _).trans hcast
    have hpos : (0 : ℝ) < 3 * ε / 2 := by positivity
    exact (div_le_iff₀ hpos).mp hleR |> fun h => by linarith
  by_contra hnot
  have hge : ε * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) :=
    le_of_not_gt hnot
  let L4 := ((S ×ˢ S).image (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])).filter
    (fun M => M ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let F := L4.image (fun L => S.filter (fun x => x ∈ L))
  obtain ⟨hFsub, hFcard, hFcol, hFlin⟩ := fourSubset_family_props S
  have hFge : ε * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    rw [hFcard]
    exact hge
  obtain ⟨W, Q, hWS, hQF, hQW, hQcard, hmindeg⟩ := h1 ε hε S F hFsub hFge
  have hQsub : Q ⊆ W.powersetCard 4 := by
    intro e he
    have he4 : e.card = 4 := (Finset.mem_powersetCard.mp (hFsub (hQF he))).2
    exact Finset.mem_powersetCard.mpr ⟨hQW e he, he4⟩
  have hW5 : NonCollinearFor 5 (W : Set ℝ²) := h5.subset (Finset.coe_subset.mpr hWS)
  have hQcol : ∀ e ∈ Q, Collinear ℝ (e : Set ℝ²) := fun e he => hFcol e (hQF he)
  have hQlin : ∀ e1 ∈ Q, ∀ e2 ∈ Q, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1 :=
    fun e1 he1 e2 he2 hne => hFlin e1 (hQF he1) e2 (hQF he2) hne
  have hWstar : ∀ p ∈ W, 3 * (Q.filter (fun e => p ∈ e)).card ≤ W.card - 1 :=
    fun p hp => linear_four_hypergraph_star_cap W Q hQsub hQlin hp
  have hWsum : ∑ p ∈ W, (Q.filter (fun e => p ∈ e)).card = 4 * Q.card :=
    linear_four_hypergraph_incidence_sum W Q hQsub
  have hWpack : 12 * Q.card ≤ W.card * (W.card - 1) :=
    linear_four_hypergraph_pair_packing W Q hQsub hQlin
  have hQpos : 0 < Q.card := by
    have hposR : (0 : ℝ) < (Q.card : ℝ) := by
      have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
      have hε2 : (0 : ℝ) < (ε / 2) * (S.card : ℝ) ^ 2 := by positivity
      exact lt_of_lt_of_le hε2 hQcard
    exact Nat.cast_pos.mp hposR
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hQpos
  have he0_pos : 0 < e0.card := by
    have he0_4 : e0.card = 4 := (Finset.mem_powersetCard.mp (hQsub he0)).2
    omega
  obtain ⟨p0, hp0e⟩ := Finset.card_pos.mp he0_pos
  have hp0W : p0 ∈ W := hQW e0 he0 hp0e
  have hMW : M ≤ W.card := by
    have hdeg0 : (ε / 2) * (S.card : ℝ) ≤ ((Q.filter (fun e => p0 ∈ e)).card : ℝ) := hmindeg p0 hp0W
    have hstar0 : 3 * ((Q.filter (fun e => p0 ∈ e)).card : ℝ) ≤ (W.card : ℝ) := by
      have hnat : 3 * (Q.filter (fun e => p0 ∈ e)).card ≤ W.card :=
        (hWstar p0 hp0W).trans (Nat.sub_le W.card 1)
      exact_mod_cast hnat
    have hWR : (M : ℝ) ≤ (W.card : ℝ) := by linarith
    exact_mod_cast hWR
  have hWleS : (W.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hWS
  have hWmindeg : ∀ p ∈ W, (ε / 2) * (W.card : ℝ) ≤ ((Q.filter (fun e => p ∈ e)).card : ℝ) := by
    intro p hp
    have h1' : (ε / 2) * (W.card : ℝ) ≤ (ε / 2) * (S.card : ℝ) := by nlinarith
    exact h1'.trans (hmindeg p hp)
  have hQgeW : (ε / 2) * (W.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
    have hsq : (W.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
    have h1' : (ε / 2) * (W.card : ℝ) ^ 2 ≤ (ε / 2) * (S.card : ℝ) ^ 2 := by nlinarith
    exact h1'.trans hQcard
  have hlt := hM W Q hMW hW5 hQsub hQcol hQlin hWmindeg hWstar hWsum hWpack
  exact hlt.not_ge hQgeW

end OMA.R_Erdos101_erdos_101_R22_H2_R2
