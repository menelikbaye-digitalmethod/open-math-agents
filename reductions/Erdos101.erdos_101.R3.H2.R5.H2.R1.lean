import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5

/-!
# Disjoint four-partite point partitioning, minimum-degree core, and balanced anchor blocks

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R5.H2` (four-point line families generated
by four pairwise disjoint anchor blocks `P 0, P 1, P 2, P 3`) to a strictly
four-partite rainbow minimum-degree core `(W 0, W 1, W 2, W 3)` with uniformly
balanced anchor block sizes `Θ(√|U|)`.

Unconditionally, we prove:
1. `anchor_line_meets_U_le_two`: by five-point noncollinearity of `U ∪ ⋃ P` and
   disjointness of `U` from `P i`, every line spanned by two distinct anchors
   `a, b ∈ P i` contains at most 2 points of `U`.
2. `anchor_generated_card_le_two_sq`: any subset `W_i ⊆ U` whose elements each
   lie on at least one anchor line `line[ℝ, a, b]` (`a ≠ b ∈ P i`) satisfies
   `W_i.card ≤ 2 * (P i).card ^ 2`.
3. `balanced_anchor_blocks`: in any nonempty four-partite rainbow minimum-degree
   core `(W, A')` with minimum `A'`-degree at least `δ * |U|`, every part satisfies
   `δ * |U| ≤ |W i|` and hence `(δ / 2) * |U| ≤ |P i|^2` for all `i : Fin 4`.

The reduction splits `OMA.R_Erdos101_erdos_101_R3_H2_R5.H2` into:
- `H1`: Extracting pairwise disjoint point classes `W : Fin 4 → Finset ℝ²` (`W i ⊆ U`)
  and a dense minimum-degree rainbow subfamily `A' ⊆ A` (via `Fin 4` coloring
  averaging and minimum-cardinality feasible pruning).
- `H2`: Uniform sparsity for strictly four-partite rainbow minimum-degree four-point
  line families with balanced anchor blocks `(δ / 2) * |U| ≤ |P i|^2` and
  `(∑ i, |P i|)^2 ≤ K * |U|`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Disjoint four-partite point partitioning and minimum-degree core extraction:
given a dense family `A` of four-point lines of `U` whose four points come from
the four anchor blocks `P 0, P 1, P 2, P 3`, extract pairwise disjoint point
classes `W : Fin 4 → Finset ℝ²` (`W i ⊆ U`) of anchor-generated points and a
dense subfamily `A' ⊆ A` in which every line takes one point from each `W i`
and every point of every `W i` has linear `A'`-degree. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ U : Finset ℝ²,
    N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ²,
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, Disjoint U (P i)) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        η * (U.card : ℝ) ^ 2 ≤ (A.card : ℝ) →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
          ∃ p : Fin 4 → ℝ², Function.Injective p ∧
            ∀ i : Fin 4, p i ∈ U ∧ p i ∈ L ∧
              ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
                a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
                line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
                p i ∈ line[ℝ, a, b] ∧ p i ∈ line[ℝ, c, d]) →
        ∃ W : Fin 4 → Finset ℝ²,
          (∀ i, W i ⊆ U) ∧
          (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
          (∀ i, ∀ q ∈ W i,
            ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
              a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
              line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
              q ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, c, d]) ∧
          ∃ A' ⊆ A, δ * (U.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ∧
            (∀ L ∈ A', ∀ i : Fin 4, ∃ q ∈ W i, q ∈ L) ∧
            (∀ i : Fin 4, ∀ q ∈ W i, δ * (U.card : ℝ) ≤ ((A'.filter (fun L => q ∈ L)).card : ℝ))

/-- Uniform sparsity for strictly four-partite rainbow minimum-degree four-point
line families on balanced anchor blocks (`δ / 2 * |U| ≤ |P i|^2` and
`(∑ i, |P i|)^2 ≤ K * |U|`). -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ U : Finset ℝ²,
    N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ²,
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      (∀ i, Disjoint U (P i)) →
      NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
      (∑ i : Fin 4, (P i).card) ^ 2 ≤ K * U.card →
      (∀ i : Fin 4, (δ / 2) * (U.card : ℝ) ≤ ((P i).card : ℝ) ^ 2) →
      ∀ W : Fin 4 → Finset ℝ²,
        (∀ i, W i ⊆ U) →
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
        (∀ i, ∀ q ∈ W i,
          ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            q ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, c, d]) →
        ∀ A' : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ i : Fin 4, ∃ q ∈ W i, q ∈ L) →
          (∀ i : Fin 4, ∀ q ∈ W i, δ * (U.card : ℝ) ≤ ((A'.filter (fun L => q ∈ L)).card : ℝ)) →
          (A'.card : ℝ) < δ * (U.card : ℝ) ^ 2

/-- Every anchor line `line[ℝ, a, b]` spanned by two distinct anchors `a, b ∈ P i`
contains at most 2 points of `U`, by five-point noncollinearity of `U ∪ ⋃ P`. -/
theorem anchor_line_meets_U_le_two {U : Finset ℝ²} {P : Fin 4 → Finset ℝ²}
    (hdisjU : ∀ i, Disjoint U (P i))
    (hnc : NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²))
    (i : Fin 4) {a b : ℝ²} (ha : a ∈ P i) (hb : b ∈ P i) (hab : a ≠ b) :
    (U.filter (fun q => q ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ (U.filter (fun q => q ∈ line[ℝ, a, b])).card)
  have hZU : Z ⊆ U := hZsub.trans (Finset.filter_subset _ U)
  have haZ : a ∉ Z := fun h => Finset.disjoint_left.mp (hdisjU i) (hZU h) ha
  have hbZ : b ∉ Z := fun h => Finset.disjoint_left.mp (hdisjU i) (hZU h) hb
  let Z5 : Finset ℝ² := insert a (insert b Z)
  have hZ5card : Z5.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haZ]),
      Finset.card_insert_of_notMem hbZ, hZ3]
  have hZ5sub : (Z5 : Set ℝ²) ⊆ ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) := by
    intro x hx
    have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
    rcases hx' with rfl | rfl | hxZ
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb⟩))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hZU hxZ))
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

/-- Any subset `Wi ⊆ U` of points lying on anchor lines of `P i` has cardinality
at most `2 * (P i).card ^ 2`. -/
theorem anchor_generated_card_le_two_sq {U : Finset ℝ²} {P : Fin 4 → Finset ℝ²}
    (hdisjU : ∀ i, Disjoint U (P i))
    (hnc : NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²))
    (i : Fin 4) {Wi : Finset ℝ²} (hWiU : Wi ⊆ U)
    (hgen : ∀ q ∈ Wi, ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ q ∈ line[ℝ, a, b]) :
    Wi.card ≤ 2 * (P i).card ^ 2 := by
  let pairs : Finset (ℝ² × ℝ²) := (P i ×ˢ P i).filter (fun ab => ab.1 ≠ ab.2)
  have hsub : Wi ⊆ pairs.biUnion (fun ab => U.filter (fun q => q ∈ line[ℝ, ab.1, ab.2])) := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab, hqL⟩ := hgen q hq
    exact Finset.mem_biUnion.mpr ⟨(a, b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩,
      Finset.mem_filter.mpr ⟨hWiU hq, hqL⟩⟩
  calc
    Wi.card ≤ (pairs.biUnion (fun ab => U.filter (fun q => q ∈ line[ℝ, ab.1, ab.2]))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ ab ∈ pairs, (U.filter (fun q => q ∈ line[ℝ, ab.1, ab.2])).card := Finset.card_biUnion_le
    _ ≤ ∑ _ab ∈ pairs, 2 := Finset.sum_le_sum fun ab hab => by
      obtain ⟨habP, hne⟩ := Finset.mem_filter.mp hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp habP
      exact anchor_line_meets_U_le_two hdisjU hnc i ha hb hne
    _ = pairs.card * 2 := by simp
    _ ≤ (P i ×ˢ P i).card * 2 := Nat.mul_le_mul_right 2 (Finset.card_le_card (Finset.filter_subset _ _))
    _ = 2 * (P i).card ^ 2 := by rw [Finset.card_product, sq, mul_comm]

/-- In a nonempty four-partite rainbow minimum-degree core `(W, A')`, every part
`W i` has size at least `δ * |U|`, forcing `(δ / 2) * |U| ≤ |P i|^2` for all `i`. -/
theorem balanced_anchor_blocks {U : Finset ℝ²} {P W : Fin 4 → Finset ℝ²}
    {A' : Finset (AffineSubspace ℝ ℝ²)} {δ : ℝ}
    (hdisjU : ∀ i, Disjoint U (P i))
    (hnc : NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²))
    (hWU : ∀ i, W i ⊆ U)
    (hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hWgen : ∀ i, ∀ q ∈ W i, ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ q ∈ line[ℝ, a, b])
    (hA'ne : A'.Nonempty)
    (hA'prop : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ i : Fin 4, ∃ q ∈ W i, q ∈ L)
    (hdeg : ∀ i : Fin 4, ∀ q ∈ W i, δ * (U.card : ℝ) ≤ ((A'.filter (fun L => q ∈ L)).card : ℝ)) :
    ∀ i : Fin 4, (δ / 2) * (U.card : ℝ) ≤ ((P i).card : ℝ) ^ 2 := by
  intro i
  obtain ⟨L0, hL0⟩ := hA'ne
  let j : Fin 4 := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    fin_cases i <;> simp [j]
  obtain ⟨q0, hq0Wj, _⟩ := (hA'prop L0 hL0).2 j
  let star := A'.filter (fun L => q0 ∈ L)
  have hstar_card : δ * (U.card : ℝ) ≤ (star.card : ℝ) := hdeg j q0 hq0Wj
  have hpick : ∀ L ∈ star, ∃ r ∈ W i, r ∈ L := fun L hL =>
    (hA'prop L (Finset.mem_filter.mp hL).1).2 i
  let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if hL : L ∈ star then Classical.choose (hpick L hL) else 0
  have hf_sub : star.image f ⊆ W i := by
    intro r hr
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hr
    have hspec := Classical.choose_spec (hpick L hL)
    simpa [f, dif_pos hL] using hspec.1
  have hf_inj : Set.InjOn f (star : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1 := Classical.choose_spec (hpick L1 hL1)
    have h2 := Classical.choose_spec (hpick L2 hL2)
    have hf1 : f L1 = Classical.choose (hpick L1 hL1) := dif_pos hL1
    have hf2 : f L2 = Classical.choose (hpick L2 hL2) := dif_pos hL2
    let r := f L1
    have hrWi : r ∈ W i := by simpa [r, hf1] using h1.1
    have hrL1 : r ∈ L1 := by simpa [r, hf1] using h1.2
    have hrL2 : r ∈ L2 := by
      have : r = Classical.choose (hpick L2 hL2) := heq.trans hf2
      rw [this]; exact h2.2
    have hq0L1 : q0 ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hq0L2 : q0 ∈ L2 := (Finset.mem_filter.mp hL2).2
    have hq0r : q0 ≠ r := fun h => Finset.disjoint_left.mp (hWdisj i j hij) hrWi (h ▸ hq0Wj)
    have hL1eq : line[ℝ, q0, r] = L1 :=
      OMA.R_Erdos101_erdos_101_R3_H2_R5.line_through (hA'prop L1 (Finset.mem_filter.mp hL1).1).1
        hq0L1 hrL1 hq0r
    have hL2eq : line[ℝ, q0, r] = L2 :=
      OMA.R_Erdos101_erdos_101_R3_H2_R5.line_through (hA'prop L2 (Finset.mem_filter.mp hL2).1).1
        hq0L2 hrL2 hq0r
    exact hL1eq.symm.trans hL2eq
  have hstar_le_Wi : star.card ≤ (W i).card := by
    rw [← Finset.card_image_of_injOn hf_inj]
    exact Finset.card_le_card hf_sub
  have hWi_le : (W i).card ≤ 2 * (P i).card ^ 2 :=
    anchor_generated_card_le_two_sq hdisjU hnc i (hWU i) (hWgen i)
  have hbound : (star.card : ℝ) ≤ 2 * ((P i).card : ℝ) ^ 2 := by
    exact_mod_cast (hstar_le_Wi.trans hWi_le)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5.H2 := by
  intro h1 h2 K η hη
  obtain ⟨δ, hδ, N1, hpart⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 K δ hδ
  refine ⟨max (max N1 N2) 1, ?_⟩
  intro U hN P hPdisj hUdisj hnc hPsum A hA
  by_contra hge
  push Not at hge
  have hN1 : N1 ≤ U.card := ((le_max_left N1 N2).trans (le_max_left _ 1)).trans hN
  have hN2 : N2 ≤ U.card := ((le_max_right N1 N2).trans (le_max_left _ 1)).trans hN
  have hUpos : 1 ≤ U.card := (le_max_right (max N1 N2) 1).trans hN
  obtain ⟨W, hWU, hWdisj, hWgen, A', hA'sub, hA'card, hA'rain, hA'deg⟩ :=
    hpart U hN1 P hPdisj hUdisj A hge hA
  have hA'ne : A'.Nonempty := by
    apply Finset.card_pos.mp
    have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
    have hposR : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (by positivity) hA'card
    exact_mod_cast hposR
  have hA'prop : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ i : Fin 4, ∃ q ∈ W i, q ∈ L :=
    fun L hL => ⟨(hA L (hA'sub hL)).1, hA'rain L hL⟩
  have hWgen2 : ∀ i, ∀ q ∈ W i, ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ q ∈ line[ℝ, a, b] := by
    intro i q hq
    obtain ⟨a, ha, b, hb, _, _, _, _, hab, _, _, _, _, _, _, hqab, _⟩ := hWgen i q hq
    exact ⟨a, ha, b, hb, hab, hqab⟩
  have hbal := balanced_anchor_blocks hUdisj hnc hWU hWdisj hWgen2 hA'ne hA'prop hA'deg
  have hlt := hsparse U hN2 P hPdisj hUdisj hnc hPsum hbal W hWU hWdisj hWgen A' hA'prop hA'deg
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1
