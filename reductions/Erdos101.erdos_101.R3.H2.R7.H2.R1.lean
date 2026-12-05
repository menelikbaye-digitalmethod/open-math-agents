import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7

/-!
# Saturated anchor-line lower bound and anchor-free minimum-degree core at budget C = 3

We exploit the exact fixed anchor budget `|B|^2 ≤ 3 * |T|` of
`OMA.R_Erdos101_erdos_101_R3_H2_R7.H2` to prove unconditionally that a linear
proportion of anchor lines are fully saturated (carrying 2 anchors in `B` and
2 non-anchor points in `U = T \ B`), and reduce four-point line sparsity to an
anchor-free minimum-degree core inside `U`.

Unconditionally, we prove:
1. `anchor_line_U_le_two`: every anchor line `line[ℝ, a, b]` (`a ≠ b ∈ B`)
   contains at most 2 points of `U = T \ B`, by five-point noncollinearity of `T`.
2. `anchor_lines_twice_card_le`: the set `E_B` of distinct anchor lines spanned by
   pairs of distinct points in `B` satisfies `2 * E_B.card ≤ B.card ^ 2`.
3. `saturated_anchor_lines_lower_bound`: whenever `432 ≤ T.card`, `B ⊆ T`,
   `B.card ^ 2 ≤ 3 * T.card`, `NonCollinearFor 5 T`, and every `p ∈ T \ B` lies on
   two distinct anchor lines of `B`, the set `E_sat` of anchor lines carrying
   exactly 2 points of `T \ B` satisfies `T.card ≤ 3 * E_sat.card`.

The reduction splits `OMA.R_Erdos101_erdos_101_R3_H2_R7.H2` into:
- `H1`: Removing anchor-meeting lines (`≤ |B| * |T| = O(|T|^{3/2})`) and pruning
  `T \ B` to an anchor-free minimum-degree core `(U', A')` with
  `|A'| ≥ (1 / (4 s)) * |T|^2` and every `p ∈ U'` on at least `(1 / (4 s)) * |T|`
  four-point lines of `A'`.
- `H2`: Uniform sparsity for anchor-free minimum-degree four-point line cores in
  a budget-3 saturated-anchor configuration (`T.card ≤ 3 * E_sat.card`).
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Anchor-free residual and minimum-degree core extraction at fixed budget `C = 3`:
given `T, B` with `B ⊆ T`, `|B|^2 ≤ 3 * |T|`, `NonCollinearFor 5 T`, and
`s * |linesWithPointsFor 4 T| ≥ |T|^2`, extract a subset `U' ⊆ T \ B` and a
four-point line family `A' ⊆ linesWithPointsFor 4 U'` of cardinality at least
`(1 / (4 * s)) * |T|^2` in which every point `p ∈ U'` lies on at least
`(1 / (4 * s)) * |T|` lines of `A'`. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    ∃ U' : Finset ℝ², U' ⊆ T \ B ∧
      ∃ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²)) ∧
        T.card ^ 2 ≤ (4 * s) * A'.card ∧
        ∀ p ∈ U', T.card ≤ (4 * s) * (A'.filter (fun L => p ∈ L)).card

/-- Uniform sparsity for anchor-free minimum-degree four-point line cores in
budget-3 configurations with at least `|T| / 3` saturated anchor lines. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (T.card ≤ 3 * ((((B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)).image
      (fun ab => line[ℝ, ab.1, ab.2])).filter
      (fun L => ((T \ B).filter (fun p => p ∈ L)).card = 2)).card) →
    ∀ U' : Finset ℝ², U' ⊆ T \ B →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²)) →
        (∀ p ∈ U', T.card ≤ (4 * s) * (A'.filter (fun L => p ∈ L)).card) →
        (4 * s) * A'.card < T.card ^ 2

/-- Every anchor line spanned by two distinct anchors `a, b ∈ B` carries at most
2 points of `T \ B`, by five-point noncollinearity of `T`. -/
theorem anchor_line_U_le_two {T B : Finset ℝ²}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ3⟩ := Finset.exists_subset_card_eq
    (by omega : 3 ≤ ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hZU : Z ⊆ T \ B := hZsub.trans (Finset.filter_subset _ _)
  have haZ : a ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 ha
  have hbZ : b ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 hb
  let Z5 : Finset ℝ² := insert a (insert b Z)
  have hZ5card : Z5.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haZ]),
      Finset.card_insert_of_notMem hbZ, hZ3]
  have hZ5sub : (Z5 : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
    rcases hx' with rfl | rfl | hxZ
    · exact Finset.mem_coe.mpr (hBT ha)
    · exact Finset.mem_coe.mpr (hBT hb)
    · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hZU hxZ)).1
  have hZ5col : Collinear ℝ (Z5 : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, ?_⟩
    intro x hx
    have hxL : x ∈ line[ℝ, a, b] := by
      have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
      rcases hx' with hxa | hxb | hxZ
      · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
      · exact (Finset.mem_filter.mp (hZsub hxZ)).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
  exact hnc (Z5 : Set ℝ²) hZ5sub Z5.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5card) hZ5col

/-- Every anchor line in `E_B` has at least two ordered spanning pairs `(a, b)`
and `(b, a)` in `B × B`, giving `2 * E_B.card ≤ B.card ^ 2`. -/
theorem anchor_lines_twice_card_le (B : Finset ℝ²) :
    2 * (((B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)).image
      (fun ab => line[ℝ, ab.1, ab.2])).card ≤ B.card ^ 2 := by
  let pairs : Finset (ℝ² × ℝ²) := (B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)
  let EB : Finset (AffineSubspace ℝ ℝ²) := pairs.image (fun ab => line[ℝ, ab.1, ab.2])
  have hfiber : ∀ L ∈ EB, 2 ≤ (pairs.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card := by
    intro L hL
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨habP, hne⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habP
    have h1 : (a, b) ∈ pairs.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) :=
      Finset.mem_filter.mpr ⟨hab, rfl⟩
    have h2 : (b, a) ∈ pairs.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hne.symm⟩, ?_⟩
      simp [Set.pair_comm]
    have hneq : (a, b) ≠ (b, a) := fun h => hne (congrArg Prod.fst h)
    have hsub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ⊆
        pairs.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1
      · rw [Finset.mem_singleton.mp hx']; exact h2
    calc
      2 = ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)).card := (Finset.card_pair hneq).symm
      _ ≤ (pairs.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b])).card :=
        Finset.card_le_card hsub
  have hsum_eq : ∑ L ∈ EB, (pairs.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card = pairs.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ab
      simp only [Finset.mem_biUnion, Finset.mem_filter, EB]
      constructor
      · rintro ⟨_, _, hab, _⟩; exact hab
      · intro hab; exact ⟨line[ℝ, ab.1, ab.2], Finset.mem_image_of_mem _ hab, hab, rfl⟩
    · intro L1 _ L2 _ hne
      apply Finset.disjoint_left.mpr
      intro ab h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have h2le : 2 * EB.card ≤ pairs.card := by
    calc
      2 * EB.card = ∑ _L ∈ EB, 2 := by simp [mul_comm]
      _ ≤ ∑ L ∈ EB, (pairs.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card :=
        Finset.sum_le_sum hfiber
      _ = pairs.card := hsum_eq
  calc
    2 * EB.card ≤ pairs.card := h2le
    _ ≤ (B ×ˢ B).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = B.card ^ 2 := by rw [Finset.card_product, sq]

/-- At fixed anchor budget `|B|^2 ≤ 3 * |T|` and `432 ≤ |T|`, double-counting
incidences between `T \ B` and the anchor lines `E_B` forces at least `|T| / 3`
anchor lines to be saturated (carrying 2 points of `T \ B`). -/
theorem saturated_anchor_lines_lower_bound {T B : Finset ℝ²}
    (hN : 432 ≤ T.card) (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) (hBsq : B.card ^ 2 ≤ 3 * T.card)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    T.card ≤ 3 * ((((B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)).image
      (fun ab => line[ℝ, ab.1, ab.2])).filter
      (fun L => ((T \ B).filter (fun p => p ∈ L)).card = 2)).card := by
  let U : Finset ℝ² := T \ B
  let pairs : Finset (ℝ² × ℝ²) := (B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)
  let EB : Finset (AffineSubspace ℝ ℝ²) := pairs.image (fun ab => line[ℝ, ab.1, ab.2])
  let Esat : Finset (AffineSubspace ℝ ℝ²) := EB.filter (fun L => (U.filter (fun p => p ∈ L)).card = 2)
  have h2EB : 2 * EB.card ≤ 3 * T.card := (anchor_lines_twice_card_le B).trans hBsq
  have hUdeg : ∀ p ∈ U, 2 ≤ (EB.filter (fun L => p ∈ L)).card := by
    intro p hpU
    obtain ⟨hpT, hpnotB⟩ := Finset.mem_sdiff.mp hpU
    rcases hgen p hpT with hpB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hLne, hp1, hp2⟩
    · exact absurd hpB hpnotB
    · have h1 : line[ℝ, a, b] ∈ EB.filter (fun L => p ∈ L) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩, hp1⟩
      have h2 : line[ℝ, c, d] ∈ EB.filter (fun L => p ∈ L) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨(c, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hd⟩, hcd⟩, rfl⟩, hp2⟩
      have hsub : ({line[ℝ, a, b], line[ℝ, c, d]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          EB.filter (fun L => p ∈ L) := by
        intro L hL
        rcases Finset.mem_insert.mp hL with rfl | hL'
        · exact h1
        · rw [Finset.mem_singleton.mp hL']; exact h2
      calc
        2 = ({line[ℝ, a, b], line[ℝ, c, d]} : Finset (AffineSubspace ℝ ℝ²)).card :=
          (Finset.card_pair hLne).symm
        _ ≤ (EB.filter (fun L => p ∈ L)).card := Finset.card_le_card hsub
  have hEBle2 : ∀ L ∈ EB, (U.filter (fun p => p ∈ L)).card ≤ 2 := by
    intro L hL
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨habP, hne⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habP
    exact anchor_line_U_le_two hnc hBT ha hb hne
  have hinc_swap : ∑ p ∈ U, (EB.filter (fun L => p ∈ L)).card =
      ∑ L ∈ EB, (U.filter (fun p => p ∈ L)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ub : ∑ L ∈ EB, (U.filter (fun p => p ∈ L)).card ≤ Esat.card + EB.card := by
    have hsplit : ∑ L ∈ EB, (U.filter (fun p => p ∈ L)).card =
        (∑ L ∈ Esat, (U.filter (fun p => p ∈ L)).card) +
        (∑ L ∈ EB \ Esat, (U.filter (fun p => p ∈ L)).card) := by
      have hunion : Esat ∪ (EB \ Esat) = EB := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      rw [← Finset.sum_union Finset.disjoint_sdiff, hunion]
    have hs1 : ∑ L ∈ Esat, (U.filter (fun p => p ∈ L)).card = 2 * Esat.card := by
      calc
        ∑ L ∈ Esat, (U.filter (fun p => p ∈ L)).card
            = ∑ _L ∈ Esat, 2 := Finset.sum_congr rfl fun L hL => (Finset.mem_filter.mp hL).2
        _ = 2 * Esat.card := by simp [mul_comm]
    have hs2 : ∑ L ∈ EB \ Esat, (U.filter (fun p => p ∈ L)).card ≤ (EB \ Esat).card := by
      calc
        ∑ L ∈ EB \ Esat, (U.filter (fun p => p ∈ L)).card
            ≤ ∑ _L ∈ EB \ Esat, 1 := Finset.sum_le_sum fun L hL => by
              obtain ⟨hLEB, hnot⟩ := Finset.mem_sdiff.mp hL
              have hle2 := hEBle2 L hLEB
              have hne2 : (U.filter (fun p => p ∈ L)).card ≠ 2 := fun h =>
                hnot (Finset.mem_filter.mpr ⟨hLEB, h⟩)
              omega
        _ = (EB \ Esat).card := by simp
    have hcard_sdiff : Esat.card + (EB \ Esat).card = EB.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    omega
  have h2U_le : 2 * U.card ≤ Esat.card + EB.card := by
    calc
      2 * U.card = ∑ _p ∈ U, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ U, (EB.filter (fun L => p ∈ L)).card := Finset.sum_le_sum hUdeg
      _ = ∑ L ∈ EB, (U.filter (fun p => p ∈ L)).card := hinc_swap
      _ ≤ Esat.card + EB.card := hsum_ub
  have hUcard : U.card + B.card = T.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hBT]
  have h12B : 12 * B.card ≤ T.card := by
    have hsq : (12 * B.card) ^ 2 ≤ T.card ^ 2 := by nlinarith
    nlinarith
  change T.card ≤ 3 * Esat.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7.H2 := by
  intro h1 h2 s hs
  obtain ⟨N1, hcore⟩ := h1 s hs
  obtain ⟨N2, hsparse⟩ := h2 s hs
  refine ⟨max (max N1 N2) 432, ?_⟩
  intro T B hN hnc hBT hBsq hgen
  by_contra hge
  push Not at hge
  have hN1 : N1 ≤ T.card := ((le_max_left N1 N2).trans (le_max_left _ 432)).trans hN
  have hN2 : N2 ≤ T.card := ((le_max_right N1 N2).trans (le_max_left _ 432)).trans hN
  have h432 : 432 ≤ T.card := (le_max_right (max N1 N2) 432).trans hN
  obtain ⟨U', hU'sub, A', hA'lines, hA'card, hA'deg⟩ := hcore T B hN1 hnc hBT hBsq hge
  have hsat := saturated_anchor_lines_lower_bound h432 hnc hBT hBsq hgen
  have hlt := hsparse T B hN2 hnc hBT hBsq hgen hsat U' hU'sub A' hA'lines hA'deg
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1
