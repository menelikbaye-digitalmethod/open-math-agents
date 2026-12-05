import OMAReductions.R_Erdos101_erdos_101_R5

/-!
# Focal-triangle three-web fiber packing, transversal grid injection, and dyadic web bucketing

Reduces `OMA.R_Erdos101_erdos_101_R5.H2` (regularized focal-triangle three-web sparsity) via
extremal fiber-packing and degree-bucketing inequalities without any coordinate change.

Unconditionally proved below:
1. `focal_ray_fiber_le_three`: every focal ray `L ∈ W.image (fun p => line[ℝ, qk, p])` carries
   `qk ∈ V \ W`, so `L` meets `W` in at most `3` points, yielding
   `W.card ≤ 3 * (W.image (fun p => line[ℝ, qk, p])).card`.
2. `focal_pencil_le_third`: distinct four-point rays through `qk` partition disjoint `3`-point
   subsets of `V.erase qk`, giving
   `3 * (W.image (fun p => line[ℝ, qk, p])).card ≤ V.card - 1`.
3. `three_web_transversal_grid_cap`: any two focal rays `(line[ℝ, q1, p], line[ℝ, q2, p])`
   uniquely determine `p ∈ W` (since `p ∉ line[ℝ, q1, q2]`), yielding the exact transversal
   grid bound `W.card ≤ P1.card * P2.card` (and symmetrically for `(P2, P3)` and `(P3, P1)`).

This splits `OMA.R_Erdos101_erdos_101_R5.H2` into:
- `H1`: dyadic four-point-line degree bucketing on the web `W` (`∃ W' ⊆ W, ∃ D : ℕ` with
  `η |V| ≤ D`, `3 * D ≤ |V|`, `c |V| ≤ |W'|`, and `D ≤ deg_4(p) < 2 * D` for all `p ∈ W'`);
- `H2`: linear-size impossibility (`|W| < η |V|`) for focal-triangle three-webs equipped with
  the exact fiber-packing pinch `|W| ≤ 3 * |Pk| ≤ |V| - 1`, transversal grid caps
  `|W| ≤ |Pi| * |Pj|`, and a dyadic `D`-near-regular web sub-bucket `W' ⊆ W`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5

open EuclideanGeometry
open scoped Classical Finset

/-- Dyadic four-point-line degree bucketing on the focal-triangle three-web `W ⊆ V`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      η * (V.card : ℝ) ≤ W.card →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      ∃ (W' : Finset ℝ²) (D : ℕ), W' ⊆ W ∧
        c * (V.card : ℝ) ≤ W'.card ∧
        η * (V.card : ℝ) ≤ D ∧
        3 * D ≤ V.card ∧
        ∀ p ∈ W',
          D ≤ ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card ∧
          ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card < 2 * D

/-- Linear-size impossibility for focal-triangle three-webs equipped with exact `[1, 3]`-fiber
packing caps `|W| ≤ 3 * |Pk| ≤ |V| - 1`, transversal grid caps `|W| ≤ |Pi| * |Pj|`, and a
dyadic `D`-near-regular web sub-bucket `W' ⊆ W`. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ (V W W' : Finset ℝ²) (D : ℕ), N ≤ V.card → W ⊆ V → W' ⊆ W →
      NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        Disjoint (W.image (fun p => line[ℝ, q1, p])) (W.image (fun p => line[ℝ, q2, p])) →
        Disjoint (W.image (fun p => line[ℝ, q2, p])) (W.image (fun p => line[ℝ, q3, p])) →
        Disjoint (W.image (fun p => line[ℝ, q3, p])) (W.image (fun p => line[ℝ, q1, p])) →
        W.card ≤ 3 * (W.image (fun p => line[ℝ, q1, p])).card →
        W.card ≤ 3 * (W.image (fun p => line[ℝ, q2, p])).card →
        W.card ≤ 3 * (W.image (fun p => line[ℝ, q3, p])).card →
        3 * (W.image (fun p => line[ℝ, q1, p])).card ≤ V.card - 1 →
        3 * (W.image (fun p => line[ℝ, q2, p])).card ≤ V.card - 1 →
        3 * (W.image (fun p => line[ℝ, q3, p])).card ≤ V.card - 1 →
        W.card ≤ (W.image (fun p => line[ℝ, q1, p])).card *
          (W.image (fun p => line[ℝ, q2, p])).card →
        c * (V.card : ℝ) ≤ W'.card →
        η * (V.card : ℝ) ≤ D →
        3 * D ≤ V.card →
        (∀ p ∈ W',
          D ≤ ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card ∧
          ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card < 2 * D) →
        (W.card : ℝ) < η * (V.card : ℝ)

/-- Every focal ray `L ∈ W.image (fun p => line[ℝ, q, p])` contains `q ∈ V \ W`, hence hits at
most `3` points of `W`, yielding `W.card ≤ 3 * (W.image (fun p => line[ℝ, q, p])).card`. -/
theorem focal_ray_fiber_le_three {V W : Finset ℝ²} {q : ℝ²} (hWV : W ⊆ V) (hqV : q ∈ V)
    (hqW : q ∉ W) (h4 : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    W.card ≤ 3 * (W.image (fun p => line[ℝ, q, p])).card := by
  let P := W.image (fun p => line[ℝ, q, p])
  have hcover : W ⊆ P.biUnion (fun L => W.filter (fun p => p ∈ L)) := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨line[ℝ, q, p], Finset.mem_image_of_mem _ hp,
      Finset.mem_filter.mpr ⟨hp, right_mem_affineSpan_pair ℝ q p⟩⟩
  have hfib : ∀ L ∈ P, (W.filter (fun p => p ∈ L)).card ≤ 3 := by
    intro L hL
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hL
    have hsub : W.filter (fun x => x ∈ line[ℝ, q, p]) ⊆
        (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q := by
      intro x hx
      obtain ⟨hxW, hxL⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun hxq => hqW (hxq ▸ hxW),
        Finset.mem_filter.mpr ⟨hWV hxW, hxL⟩⟩
    have h4L := OMA.R_Erdos101_erdos_101_R5.four_points (h4 p hpW)
    have hqmem : q ∈ V.filter (fun x => x ∈ line[ℝ, q, p]) :=
      Finset.mem_filter.mpr ⟨hqV, left_mem_affineSpan_pair ℝ q p⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hqmem, h4L] at hle
    exact hle
  calc
    W.card ≤ (P.biUnion (fun L => W.filter (fun p => p ∈ L))).card := Finset.card_le_card hcover
    _ ≤ ∑ L ∈ P, (W.filter (fun p => p ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ P, 3 := Finset.sum_le_sum hfib
    _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Distinct four-point rays through `q ∈ V` partition disjoint `3`-point subsets of `V.erase q`,
giving `3 * (W.image (fun p => line[ℝ, q, p])).card ≤ V.card - 1`. -/
theorem focal_pencil_le_third {V W : Finset ℝ²} {q : ℝ²} (hqV : q ∈ V)
    (h4 : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    3 * (W.image (fun p => line[ℝ, q, p])).card ≤ V.card - 1 := by
  let P := W.image (fun p => line[ℝ, q, p])
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (V.filter (fun x => x ∈ L)).erase q
  have hP4 : ∀ L ∈ P, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ q ∈ L := by
    intro L hL
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨h4 p hpW, left_mem_affineSpan_pair ℝ q p⟩
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    obtain ⟨hxq, hx1'⟩ := Finset.mem_erase.mp hx1
    have hx2' := (Finset.mem_erase.mp hx2).2
    have h1 := hP4 L1 hL1
    have h2 := hP4 L2 hL2
    exact hne ((OMA.R_Erdos101_erdos_101_R5.line_through h1.1 h1.2 (Finset.mem_filter.mp hx1').2 hxq.symm).symm.trans
      (OMA.R_Erdos101_erdos_101_R5.line_through h2.1 h2.2 (Finset.mem_filter.mp hx2').2 hxq.symm))
  have hcard : ∀ L ∈ P, (others L).card = 3 := by
    intro L hL
    have h := hP4 L hL
    dsimp only [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hqV, h.2⟩),
      OMA.R_Erdos101_erdos_101_R5.four_points h.1]
  have hsub : P.biUnion others ⊆ V.erase q := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxq, hxV⟩ := Finset.mem_erase.mp hxL
    exact Finset.mem_erase.mpr ⟨hxq, (Finset.mem_filter.mp hxV).1⟩
  calc
    3 * P.card = ∑ L ∈ P, (others L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (P.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (V.erase q).card := Finset.card_le_card hsub
    _ = V.card - 1 := Finset.card_erase_of_mem hqV

/-- Three-web transversality grid cap: since every `p ∈ W` lies off `line[ℝ, q1, q2]`, the map
`p ↦ (line[ℝ, q1, p], line[ℝ, q2, p])` is injective on `W`, yielding `W.card ≤ P1.card * P2.card`. -/
theorem three_web_transversal_grid_cap {W : Finset ℝ²} {q1 q2 : ℝ²} (hq12 : q1 ≠ q2)
    (hoff : ∀ p ∈ W, p ∉ line[ℝ, q1, q2]) :
    W.card ≤ (W.image (fun p => line[ℝ, q1, p])).card *
      (W.image (fun p => line[ℝ, q2, p])).card := by
  let P1 := W.image (fun p => line[ℝ, q1, p])
  let P2 := W.image (fun p => line[ℝ, q2, p])
  let pairOf (p : ℝ²) : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² :=
    (line[ℝ, q1, p], line[ℝ, q2, p])
  have hinj : Set.InjOn pairOf (W : Set ℝ²) := by
    intro p hp r hr heq
    by_contra hpr
    have h1 : line[ℝ, q1, p] = line[ℝ, q1, r] := congrArg Prod.fst heq
    have h2 : line[ℝ, q2, p] = line[ℝ, q2, r] := congrArg Prod.snd heq
    have hp1 : p ∈ line[ℝ, q1, r] := h1 ▸ right_mem_affineSpan_pair ℝ q1 p
    have hr1 : r ∈ line[ℝ, q1, r] := right_mem_affineSpan_pair ℝ q1 r
    have hq1_in : q1 ∈ line[ℝ, p, r] := by
      have heq1 : line[ℝ, p, r] = line[ℝ, q1, r] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hr1 hpr
      rw [heq1]; exact left_mem_affineSpan_pair ℝ q1 r
    have hp2 : p ∈ line[ℝ, q2, r] := h2 ▸ right_mem_affineSpan_pair ℝ q2 p
    have hr2 : r ∈ line[ℝ, q2, r] := right_mem_affineSpan_pair ℝ q2 r
    have hq2_in : q2 ∈ line[ℝ, p, r] := by
      have heq2 : line[ℝ, p, r] = line[ℝ, q2, r] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hr2 hpr
      rw [heq2]; exact left_mem_affineSpan_pair ℝ q2 r
    have hline_eq : line[ℝ, q1, q2] = line[ℝ, p, r] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hq1_in hq2_in hq12
    exact hoff p hp (hline_eq.symm ▸ left_mem_affineSpan_pair ℝ p r)
  have hsub : W.image pairOf ⊆ P1 ×ˢ P2 := by
    intro ab hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hab
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    W.card = (W.image pairOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P1 ×ˢ P2).card := Finset.card_le_card hsub
    _ = P1.card * P2.card := Finset.card_product P1 P2

/-- Main reduction: dyadic web-degree bucketing (`H1`) and focal-triangle three-web fiber-packing
/ transversal-grid sparsity (`H2`) imply `OMA.R_Erdos101_erdos_101_R5.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5.H2 := by
  intro h1 h2 η hη
  obtain ⟨c, hc, N1, hbucket⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 η c hη hc
  refine ⟨max N1 N2, fun V W hVN hWV h5 q1 q2 q3 hq1 hq2 hq3 hnc hW d12 d23 d31
    _p1 _p2 _p3 hWdeg => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨W', D, hW'W, hW'card, hDge, hDle, hW'deg⟩ :=
    hbucket V W ((le_max_left _ _).trans hVN) hWV h5 hge hWdeg
  have hq1W : q1 ∉ W := fun h => (hW q1 h).1 (left_mem_affineSpan_pair ℝ q1 q2)
  have hq2W : q2 ∉ W := fun h => (hW q2 h).1 (right_mem_affineSpan_pair ℝ q1 q2)
  have hq3W : q3 ∉ W := fun h => (hW q3 h).2.1 (right_mem_affineSpan_pair ℝ q2 q3)
  have hf1 := focal_ray_fiber_le_three hWV hq1 hq1W (fun p hp => (hW p hp).2.2.2.1)
  have hf2 := focal_ray_fiber_le_three hWV hq2 hq2W (fun p hp => (hW p hp).2.2.2.2.1)
  have hf3 := focal_ray_fiber_le_three hWV hq3 hq3W (fun p hp => (hW p hp).2.2.2.2.2)
  have hp1 := focal_pencil_le_third hq1 (fun p hp => (hW p hp).2.2.2.1)
  have hp2 := focal_pencil_le_third hq2 (fun p hp => (hW p hp).2.2.2.2.1)
  have hp3 := focal_pencil_le_third hq3 (fun p hp => (hW p hp).2.2.2.2.2)
  have hq12 : q1 ≠ q2 := by
    intro h
    apply hnc
    rw [h]
    have heq : ({q2, q2, q3} : Set ℝ²) = {q2, q3} := by ext x; simp
    rw [heq]
    exact collinear_pair ℝ q2 q3
  have hgrid := three_web_transversal_grid_cap hq12 (fun p hp => (hW p hp).1)
  have hlt := hsparse V W W' D ((le_max_right _ _).trans hVN) hWV hW'W h5
    q1 q2 q3 hq1 hq2 hq3 hnc hW d12 d23 d31 hf1 hf2 hf3 hp1 hp2 hp3 hgrid
    hW'card hDge hDle hW'deg
  exact hlt.not_ge hge

end OMA.R_Erdos101_erdos_101_R5_H2_R5
