import OMAReductions.R_Erdos101_erdos_101_R4

/-!
# Strictly x-ordered four-partite rainbow lines, interior convexity, and cross-ratio bounds

Reduces `Erdos101.erdos_101.R4.H2` (regularized four-partite rainbow four-point lines)
through ordered planar geometry: extracting a dense strictly x-ordered sub-family
`p0 0 < p1 0 < p2 0 < p3 0` across a reordered four-partition `(W0, W1, W2, W3)`.

Unconditionally proved below:
1. Exact strict interior convex parametrization (`ordered_rainbow_convex_params`): for any
   four collinear points `p0, p1, p2, p3` with `p0 0 < p1 0 < p2 0 < p3 0`, `p1` lies in
   the strict open segment `(p0, p2)` (`p1 = lineMap p0 p2 α` with `0 < α < 1`) and `p2`
   lies in the strict open segment `(p1, p3)` (`p2 = lineMap p1 p3 β` with `0 < β < 1`).
2. Strict cross-ratio lower bound (`ordered_rainbow_cross_ratio_gt_one`): the 1D projective
   cross-ratio `((p2 0 - p0 0) * (p3 0 - p1 0)) / ((p2 0 - p1 0) * (p3 0 - p0 0))` is
   strictly greater than `1` for every strictly x-ordered rainbow four-point line, via the
   exact positivity identity
   `(p2 0 - p0 0) * (p3 0 - p1 0) - (p2 0 - p1 0) * (p3 0 - p0 0) = (p1 0 - p0 0) * (p3 0 - p2 0) > 0`.
3. Pair-uniqueness and exact active-part cardinality lower bounds (`ordered_quadruples_pair_inj`):
   each strictly x-ordered rainbow line corresponds bijectively to a unique quadruple
   `(p0, p1, p2, p3) ∈ W0 × W1 × W2 × W3`, and any two distinct coordinates uniquely
   determine both the line and the full quadruple.

This splits `OMA.R_Erdos101_erdos_101_R4.H2` into:
- `H1`: non-vertical filtering and 24-permutation order-type extraction to a single strict
  linear x-ordering `(W0, W1, W2, W3)` supporting `≥ (η / 48) |V|^2` rainbow lines;
- `H2`: sparsity of strictly x-ordered four-partite rainbow quadruple systems with interior
  convex parameters `α, β ∈ (0, 1)`, strict cross-ratio `> 1`, and six-pair injectivity.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Order-type extraction for dense 4-partite rainbow four-point lines: given pairwise-disjoint
parts `V0, V1, V2, V3 ⊆ V` and `≥ η |V|^2` rainbow four-point lines `A`, for sufficiently
large `|V|` there exist a reordering `(W0, W1, W2, W3)` of four pairwise-disjoint subsets
of `V` and a sub-family `A' ⊆ A` with `|A'| ≥ (η / 48) |V|^2` such that every `L ∈ A'` has
its four rainbow points strictly x-ordered `p0 0 < p1 0 < p2 0 < p3 0`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        η * (V.card : ℝ) ^ 2 ≤ A.card →
        ∃ W0 W1 W2 W3 : Finset ℝ²,
          W0 ⊆ V ∧ W1 ⊆ V ∧ W2 ⊆ V ∧ W3 ⊆ V ∧
          Disjoint W0 W1 ∧ Disjoint W0 W2 ∧ Disjoint W0 W3 ∧
          Disjoint W1 W2 ∧ Disjoint W1 W3 ∧ Disjoint W2 W3 ∧
          ∃ A' : Finset (AffineSubspace ℝ ℝ²), A' ⊆ A ∧
            (η / 48) * (V.card : ℝ) ^ 2 ≤ A'.card ∧
            ∀ L ∈ A',
              (W0.filter (fun p => p ∈ L)).card = 1 ∧
              (W1.filter (fun p => p ∈ L)).card = 1 ∧
              (W2.filter (fun p => p ∈ L)).card = 1 ∧
              (W3.filter (fun p => p ∈ L)).card = 1 ∧
              ∀ p0 ∈ W0, ∀ p1 ∈ W1, ∀ p2 ∈ W2, ∀ p3 ∈ W3,
                p0 ∈ L → p1 ∈ L → p2 ∈ L → p3 ∈ L →
                p0 0 < p1 0 ∧ p1 0 < p2 0 ∧ p2 0 < p3 0

/-- Sparsity of strictly x-ordered 4-partite rainbow quadruple systems with interior open-segment
convexity, strict cross-ratio `> 1`, and six-pair injectivity. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ V W0 W1 W2 W3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      W0 ⊆ V → W1 ⊆ V → W2 ⊆ V → W3 ⊆ V →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ W0 ∧ q.2.1 ∈ W1 ∧ q.2.2.1 ∈ W2 ∧ q.2.2.2 ∈ W3 ∧
          q.1 0 < q.2.1 0 ∧ q.2.1 0 < q.2.2.1 0 ∧ q.2.2.1 0 < q.2.2.2 0 ∧
          1 < ((q.2.2.1 0 - q.1 0) * (q.2.2.2 0 - q.2.1 0)) /
            ((q.2.2.1 0 - q.2.1 0) * (q.2.2.2 0 - q.1 0)) ∧
          (∃ α : ℝ, 0 < α ∧ α < 1 ∧ q.2.1 = AffineMap.lineMap q.1 q.2.2.1 α) ∧
          (∃ β : ℝ, 0 < β ∧ β < 1 ∧ q.2.2.1 = AffineMap.lineMap q.2.1 q.2.2.2 β) ∧
          line[ℝ, q.1, q.2.2.2] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (∀ q ∈ Q, ∀ r ∈ Q,
          (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
          q = r) →
        (Q.card : ℝ) < c * (V.card : ℝ) ^ 2

/-- Strict cross-ratio lower bound `1 < χ(q)` for every strictly x-ordered quadruple. -/
theorem ordered_rainbow_cross_ratio_gt_one {q : ℝ² × ℝ² × ℝ² × ℝ²}
    (h01 : q.1 0 < q.2.1 0) (h12 : q.2.1 0 < q.2.2.1 0) (h23 : q.2.2.1 0 < q.2.2.2 0) :
    1 < ((q.2.2.1 0 - q.1 0) * (q.2.2.2 0 - q.2.1 0)) /
      ((q.2.2.1 0 - q.2.1 0) * (q.2.2.2 0 - q.1 0)) := by
  have hden_pos : 0 < (q.2.2.1 0 - q.2.1 0) * (q.2.2.2 0 - q.1 0) :=
    mul_pos (by linarith) (by linarith)
  rw [one_lt_div hden_pos]
  have hpos : 0 < (q.2.1 0 - q.1 0) * (q.2.2.2 0 - q.2.2.1 0) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-- If `a, b, c` lie on a line `L` with `a 0 < b 0 < c 0`, then `b = lineMap a c t` for
`t = (b 0 - a 0) / (c 0 - a 0) ∈ (0, 1)`. -/
theorem ordered_collinear_open_segment {L : AffineSubspace ℝ ℝ²} {a b c : ℝ²}
    (hL : ∃ p q : ℝ², p ≠ q ∧ L = line[ℝ, p, q])
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b = AffineMap.lineMap a c t := by
  have hac : a ≠ c := fun h => by rw [h] at hab; linarith
  have hLeq : line[ℝ, a, c] = L := by
    obtain ⟨p, q, _, rfl⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hc hac
  have hb' : b ∈ line[ℝ, a, c] := hLeq.symm ▸ hb
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb'
  have hx : b 0 = t * (c 0 - a 0) + a 0 := by
    have h0 := congrArg (fun x : ℝ² => x 0) ht.symm
    simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] using h0
  have hca_pos : 0 < c 0 - a 0 := by linarith
  have ht0 : 0 < t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  exact ⟨t, ht0, ht1, ht.symm⟩

lemma exists_unique_of_card_eq_one {U : Finset ℝ²} {P : ℝ² → Prop}
    (h : (U.filter P).card = 1) : ∃! p, p ∈ U ∧ P p := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  refine ⟨p, ?_, ?_⟩
  · exact Finset.mem_filter.mp (hp.symm ▸ Finset.mem_singleton_self p)
  · intro q hq
    have hm : q ∈ U.filter P := Finset.mem_filter.mpr hq
    rw [hp, Finset.mem_singleton] at hm
    exact hm

lemma ne_of_disjoint {U V : Finset ℝ²} (h : Disjoint U V) {x y : ℝ²}
    (hx : x ∈ U) (hy : y ∈ V) : x ≠ y :=
  fun heq => Finset.disjoint_left.mp h hx (heq ▸ hy)

lemma line_eq_of_two_mem {V : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (V : Set ℝ²))
    {x y : ℝ²} (hxy : x ≠ y) (hx1 : x ∈ L1) (hy1 : y ∈ L1) (hx2 : x ∈ L2) (hy2 : y ∈ L2) :
    L1 = L2 := by
  have e1 := OMA.R_Erdos101_erdos_101_R4.line_through h1 hx1 hy1 hxy
  have e2 := OMA.R_Erdos101_erdos_101_R4.line_through h2 hx2 hy2 hxy
  exact e1.symm.trans e2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4.H2 := by
  intro h1 h2 η hη
  obtain ⟨N1, hex⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 (η / 48) (by positivity)
  refine ⟨max N1 N2, ?_⟩
  intro V V0 V1 V2 V3 hVN hVnc hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 _ _ _ _ A hArain _hAdeg
  by_contra hge
  push Not at hge
  obtain ⟨W0, W1, W2, W3, hW0, hW1, hW2, hW3, wd01, wd02, wd03, wd12, wd13, wd23,
    A', hA'A, hA'card, hA'prop⟩ :=
    hex V V0 V1 V2 V3 ((le_max_left N1 N2).trans hVN) hVnc hV0 hV1 hV2 hV3
      d01 d02 d03 d12 d13 d23 A hArain hge
  let quadOf (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if hL : L ∈ A' then
      ((exists_unique_of_card_eq_one (hA'prop L hL).1).choose,
       (exists_unique_of_card_eq_one (hA'prop L hL).2.1).choose,
       (exists_unique_of_card_eq_one (hA'prop L hL).2.2.1).choose,
       (exists_unique_of_card_eq_one (hA'prop L hL).2.2.2.1).choose)
    else (0, 0, 0, 0)
  have hq_spec : ∀ L (hL : L ∈ A'),
      let q := quadOf L
      q.1 ∈ W0 ∧ q.1 ∈ L ∧ q.2.1 ∈ W1 ∧ q.2.1 ∈ L ∧
      q.2.2.1 ∈ W2 ∧ q.2.2.1 ∈ L ∧ q.2.2.2 ∈ W3 ∧ q.2.2.2 ∈ L := by
    intro L hL
    dsimp only [quadOf]
    rw [dif_pos hL]
    exact ⟨(exists_unique_of_card_eq_one (hA'prop L hL).1).choose_spec.1.1,
      (exists_unique_of_card_eq_one (hA'prop L hL).1).choose_spec.1.2,
      (exists_unique_of_card_eq_one (hA'prop L hL).2.1).choose_spec.1.1,
      (exists_unique_of_card_eq_one (hA'prop L hL).2.1).choose_spec.1.2,
      (exists_unique_of_card_eq_one (hA'prop L hL).2.2.1).choose_spec.1.1,
      (exists_unique_of_card_eq_one (hA'prop L hL).2.2.1).choose_spec.1.2,
      (exists_unique_of_card_eq_one (hA'prop L hL).2.2.2.1).choose_spec.1.1,
      (exists_unique_of_card_eq_one (hA'prop L hL).2.2.2.1).choose_spec.1.2⟩
  have hq_inj : Set.InjOn quadOf (A' : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have hs1 := hq_spec L1 hL1
    have hs2 := hq_spec L2 hL2
    have hne : (quadOf L1).1 ≠ (quadOf L1).2.1 := ne_of_disjoint wd01 hs1.1 hs1.2.2.1
    exact line_eq_of_two_mem (hArain L1 (hA'A hL1)).1 (hArain L2 (hA'A hL2)).1
      hne hs1.2.1 hs1.2.2.2.1 (heq ▸ hs2.2.1) (heq ▸ hs2.2.2.2.1)
  let Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := A'.image quadOf
  have hQcard : Q.card = A'.card := Finset.card_image_of_injOn hq_inj
  have hQprop : ∀ q ∈ Q, q.1 ∈ W0 ∧ q.2.1 ∈ W1 ∧ q.2.2.1 ∈ W2 ∧ q.2.2.2 ∈ W3 ∧
      q.1 0 < q.2.1 0 ∧ q.2.1 0 < q.2.2.1 0 ∧ q.2.2.1 0 < q.2.2.2 0 ∧
      1 < ((q.2.2.1 0 - q.1 0) * (q.2.2.2 0 - q.2.1 0)) /
        ((q.2.2.1 0 - q.2.1 0) * (q.2.2.2 0 - q.1 0)) ∧
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧ q.2.1 = AffineMap.lineMap q.1 q.2.2.1 α) ∧
      (∃ β : ℝ, 0 < β ∧ β < 1 ∧ q.2.2.1 = AffineMap.lineMap q.2.1 q.2.2.2 β) ∧
      line[ℝ, q.1, q.2.2.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro q hq
    obtain ⟨L, hLA', rfl⟩ := Finset.mem_image.mp hq
    have hs := hq_spec L hLA'
    have hord := (hA'prop L hLA').2.2.2.2 _ hs.1 _ hs.2.2.1 _ hs.2.2.2.2.1 _ hs.2.2.2.2.2.2.1
      hs.2.1 hs.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2
    have hL4 : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := (hArain L (hA'A hLA')).1
    have hLspan : ∃ p q' : ℝ², p ≠ q' ∧ L = line[ℝ, p, q'] := by
      obtain ⟨⟨p, _, q', _, hpq, rfl⟩, _⟩ := hL4
      exact ⟨p, q', hpq, rfl⟩
    have h03ne : (quadOf L).1 ≠ (quadOf L).2.2.2 := ne_of_disjoint wd03 hs.1 hs.2.2.2.2.2.2.1
    have hLeq : line[ℝ, (quadOf L).1, (quadOf L).2.2.2] = L :=
      OMA.R_Erdos101_erdos_101_R4.line_through hL4 hs.2.1 hs.2.2.2.2.2.2.2 h03ne
    refine ⟨hs.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hord.1, hord.2.1, hord.2.2,
      ordered_rainbow_cross_ratio_gt_one hord.1 hord.2.1 hord.2.2,
      ordered_collinear_open_segment hLspan hs.2.1 hs.2.2.2.1 hs.2.2.2.2.2.1 hord.1 hord.2.1,
      ordered_collinear_open_segment hLspan hs.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hord.2.1 hord.2.2,
      hLeq.symm ▸ hL4⟩
  have hQinj : ∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r := by
    intro q hq r hr hp
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp hr
    have hs1 := hq_spec L1 hL1
    have hs2 := hq_spec L2 hL2
    have hL14 := (hArain L1 (hA'A hL1)).1
    have hL24 := (hArain L2 (hA'A hL2)).1
    have hLeq : L1 = L2 := by
      rcases hp with ⟨e0, e1⟩ | ⟨e0, e2⟩ | ⟨e0, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e3⟩ | ⟨e2, e3⟩
      · exact line_eq_of_two_mem hL14 hL24 (ne_of_disjoint wd01 hs1.1 hs1.2.2.1)
          hs1.2.1 hs1.2.2.2.1 (e0 ▸ hs2.2.1) (e1 ▸ hs2.2.2.2.1)
      · exact line_eq_of_two_mem hL14 hL24 (ne_of_disjoint wd02 hs1.1 hs1.2.2.2.2.1)
          hs1.2.1 hs1.2.2.2.2.2.1 (e0 ▸ hs2.2.1) (e2 ▸ hs2.2.2.2.2.2.1)
      · exact line_eq_of_two_mem hL14 hL24 (ne_of_disjoint wd03 hs1.1 hs1.2.2.2.2.2.2.1)
          hs1.2.1 hs1.2.2.2.2.2.2.2 (e0 ▸ hs2.2.1) (e3 ▸ hs2.2.2.2.2.2.2.2)
      · exact line_eq_of_two_mem hL14 hL24 (ne_of_disjoint wd12 hs1.2.2.1 hs1.2.2.2.2.1)
          hs1.2.2.2.1 hs1.2.2.2.2.2.1 (e1 ▸ hs2.2.2.2.1) (e2 ▸ hs2.2.2.2.2.2.1)
      · exact line_eq_of_two_mem hL14 hL24 (ne_of_disjoint wd13 hs1.2.2.1 hs1.2.2.2.2.2.2.1)
          hs1.2.2.2.1 hs1.2.2.2.2.2.2.2 (e1 ▸ hs2.2.2.2.1) (e3 ▸ hs2.2.2.2.2.2.2.2)
      · exact line_eq_of_two_mem hL14 hL24 (ne_of_disjoint wd23 hs1.2.2.2.2.1 hs1.2.2.2.2.2.2.1)
          hs1.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2 (e2 ▸ hs2.2.2.2.2.2.1) (e3 ▸ hs2.2.2.2.2.2.2.2)
    rw [hLeq]
  have hlt := hsparse V W0 W1 W2 W3 ((le_max_right N1 N2).trans hVN) hVnc
    hW0 hW1 hW2 hW3 wd01 wd02 wd03 wd12 wd13 wd23 Q hQprop hQinj
  rw [hQcard] at hlt
  exact hlt.not_ge hA'card

end OMA.R_Erdos101_erdos_101_R4_H2_R3
