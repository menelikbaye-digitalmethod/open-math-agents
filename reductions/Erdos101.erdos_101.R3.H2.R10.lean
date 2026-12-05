import OMAReductions.R_Erdos101_erdos_101_R3

/-!
# Tight Theta(sqrt |T|) anchor pinching and anchor-disjoint minimum-degree line core

Reduces `Erdos101.erdos_101.R3.H2` (one-round anchor-generated five-free configurations
`(T, B)` with `|B|^2 ≤ C |T|`) by unconditionally proving the exact lower bound
`2 * |T \ B| ≤ |B|^2` (pinching `|B|` tightly to `Θ(√|T|)`), establishing the exact
2-nonanchor capacity on every anchor secant, and excising all anchor-touching four-point
lines to pass to an anchor-disjoint minimum-degree core `(U, A)`.

Unconditionally proved below:
1. Exact two-nonanchor capacity per anchor secant (`secant_nonanchor_le_two`): for any two
   distinct anchors `a ≠ b ∈ B ⊆ T`, the line `line[ℝ, a, b]` contains at most 2 points of
   `T \ B` (since `a, b ∈ B` already occupy two of the at most four collinear slots in `T`).
2. Exact lower bound on distinct anchor secants (`nonanchors_le_secants`) and tight
   `Θ(√|T|)` anchor pinch (`anchor_sq_ge_two_nonanchors`): double-counting non-anchor
   incidences against the anchor-secant family `E(B)` proves `|T \ B| ≤ |E(B)|` and
   `2 * |T \ B| ≤ |B| * (|B| - 1) ≤ |B|^2 ≤ C * |T|`.

This splits `OMA.R_Erdos101_erdos_101_R3.H2` into:
- `H1`: anchor-touching line excision and minimum-degree non-anchor core extraction
  (`U ⊆ T \ B`, `A ⊆ linesWithPointsFor 4 T` all completely disjoint from `B`,
  `|A| ≥ |T|^2 / (4 s)`, every `p ∈ U` on `≥ |T| / (4 s)` lines of `A`);
- `H2`: sparsity of anchor-disjoint minimum-degree four-point-line cores embedded inside
  the 2-bounded secant-intersection set of a pinched `Θ(√|T|)` anchor set `B`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10

open EuclideanGeometry
open scoped Classical Finset

/-- Anchor-disjoint minimum-degree four-point-line core extraction: given a sufficiently
large one-round configuration `(T, B)` with `|B|^2 ≤ C |T|` and `|T|^2 ≤ s |L_4(T)|`,
excise all lines meeting `B` and peel `T \ B` to a non-anchor core `U ⊆ T \ B` and a
family `A` of anchor-disjoint four-point lines of `T` (each having all 4 points inside `U`)
with `4 * s * |A| ≥ |T|^2` and every `p ∈ U` lying on at least `|T| / (4 s)` lines of `A`. -/
def H1 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ,
    ∀ T B : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
      ∃ (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
        U ⊆ T \ B ∧ T.card ^ 2 ≤ 4 * s * A.card ∧
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          (U.filter (fun p => p ∈ L)).card = 4) ∧
        (∀ p ∈ U, T.card ≤ 4 * s * (A.filter (fun L => p ∈ L)).card)

/-- Sparsity of anchor-disjoint minimum-degree four-point-line cores inside pinched
`Θ(√|T|)` one-round anchor arrangements (`2 * |T \ B| ≤ |B|^2 ≤ C * |T|`, every anchor
secant carrying at most 2 points of `T \ B`). -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ,
    ∀ T B U : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → U ⊆ T \ B →
      2 * (T \ B).card ≤ B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
      (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
          (U.filter (fun p => p ∈ L)).card = 4) →
        (∀ p ∈ U, T.card ≤ 4 * s * (A.filter (fun L => p ∈ L)).card) →
        4 * s * A.card < T.card ^ 2

/-- Every anchor secant `line[ℝ, a, b]` (`a ≠ b ∈ B ⊆ T`) contains at most 2 points of `T \ B`. -/
theorem secant_nonanchor_le_two {T B : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
  let F : Finset ℝ² := (T \ B).filter (fun p => p ∈ line[ℝ, a, b])
  have ha_not : a ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ha
  have hb_not : b ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hb
  let G : Finset ℝ² := insert a (insert b F)
  have hGsub : G ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hBT ha
    · rcases Finset.mem_insert.mp hx1 with rfl | hxF
      · exact hBT hb
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxF).1).1
  have hGcol : Collinear ℝ (G : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, fun x hx => ?_⟩
    have hxL : x ∈ line[ℝ, a, b] := by
      rcases Finset.mem_insert.mp hx with hxa | hx1
      · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
      · rcases Finset.mem_insert.mp hx1 with hxb | hxF
        · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
        · exact (Finset.mem_filter.mp hxF).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, by simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] using ht.symm⟩
  have hGcard : G.card = F.card + 2 := by
    dsimp only [G]
    rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
      Finset.card_insert_of_notMem hb_not]
  have hGle4 : G.card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ G.card := by omega
    obtain ⟨Z, hZG, hZ5⟩ := Finset.exists_subset_card_eq h5
    exact hnc (Z : Set ℝ²) (Finset.coe_subset.mpr (hZG.trans hGsub)) Z.finite_toSet
      (by simpa [Set.ncard_coe_finset] using hZ5) (hGcol.subset (Finset.coe_subset.mpr hZG))
  dsimp only [F] at hGcard
  omega

/-- Tight lower bound `2 * |T \ B| ≤ |B|^2` for any one-round five-free anchor configuration. -/
theorem anchor_sq_ge_two_nonanchors {T B : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    2 * (T \ B).card ≤ B.card ^ 2 := by
  let P : Finset (ℝ² × ℝ²) := (B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)
  let E : Finset (AffineSubspace ℝ ℝ²) := P.image (fun ab => line[ℝ, ab.1, ab.2])
  have hE_ub : 2 * E.card ≤ P.card := by
    have hfib : ∀ L ∈ E, 2 ≤ (P.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card := by
      intro L hL
      obtain ⟨⟨a, b⟩, habP, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨habBB, hab_ne⟩ := Finset.mem_filter.mp habP
      obtain ⟨haB, hbB⟩ := Finset.mem_product.mp habBB
      have h1 : (a, b) ∈ P.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) :=
        Finset.mem_filter.mpr ⟨habP, rfl⟩
      have h2 : (b, a) ∈ P.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbB, haB⟩, hab_ne.symm⟩, ?_⟩
        rw [Set.pair_comm]
      have hne_pair : (a, b) ≠ (b, a) := fun h => hab_ne (congrArg Prod.fst h)
      have hsub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ⊆
          P.filter (fun ab => line[ℝ, ab.1, ab.2] = line[ℝ, a, b]) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · rw [Finset.mem_singleton.mp hx']; exact h2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne_pair] at hle
      exact hle
    have hpart : P.card = ∑ L ∈ E, (P.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card := by
      simpa [eq_comm] using Finset.card_eq_sum_card_fiberwise
        (f := fun ab : ℝ² × ℝ² => line[ℝ, ab.1, ab.2]) (s := P) (t := E)
        (fun ab hab => Finset.mem_image_of_mem _ hab)
    rw [hpart]
    calc
      2 * E.card = ∑ _L ∈ E, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ E, (P.filter (fun ab => line[ℝ, ab.1, ab.2] = L)).card := Finset.sum_le_sum hfib
  have hP_le : P.card ≤ B.card ^ 2 := by
    calc
      P.card ≤ (B ×ˢ B).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = B.card * B.card := Finset.card_product B B
      _ = B.card ^ 2 := (sq B.card).symm
  have hinc_lb : 2 * (T \ B).card ≤ ∑ p ∈ T \ B, (E.filter (fun L => p ∈ L)).card := by
    have hdeg2 : ∀ p ∈ T \ B, 2 ≤ (E.filter (fun L => p ∈ L)).card := by
      intro p hp
      obtain ⟨hpT, hpnotB⟩ := Finset.mem_sdiff.mp hp
      rcases hgen p hpT with hpB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hLne, hp1, hp2⟩
      · exact absurd hpB hpnotB
      · have h1E : line[ℝ, a, b] ∈ E.filter (fun L => p ∈ L) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩, hp1⟩
        have h2E : line[ℝ, c, d] ∈ E.filter (fun L => p ∈ L) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(c, d),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hd⟩, hcd⟩, rfl⟩, hp2⟩
        have hsub : ({line[ℝ, a, b], line[ℝ, c, d]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
            E.filter (fun L => p ∈ L) := by
          intro L hL
          rcases Finset.mem_insert.mp hL with rfl | hL'
          · exact h1E
          · rw [Finset.mem_singleton.mp hL']; exact h2E
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hLne] at hle
        exact hle
    calc
      2 * (T \ B).card = ∑ _p ∈ T \ B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ T \ B, (E.filter (fun L => p ∈ L)).card := Finset.sum_le_sum hdeg2
  have hswap : ∑ p ∈ T \ B, (E.filter (fun L => p ∈ L)).card =
      ∑ L ∈ E, ((T \ B).filter (fun p => p ∈ L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hinc_ub : ∑ L ∈ E, ((T \ B).filter (fun p => p ∈ L)).card ≤ 2 * E.card := by
    calc
      ∑ L ∈ E, ((T \ B).filter (fun p => p ∈ L)).card ≤ ∑ _L ∈ E, 2 := by
        refine Finset.sum_le_sum (fun L hL => ?_)
        obtain ⟨⟨a, b⟩, habP, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨habBB, hab_ne⟩ := Finset.mem_filter.mp habP
        obtain ⟨haB, hbB⟩ := Finset.mem_product.mp habBB
        exact secant_nonanchor_le_two hnc hBT haB hbB hab_ne
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N1, hex⟩ := h1 s C hs
  obtain ⟨N2, hsparse⟩ := h2 s C hs
  refine ⟨max N1 N2, ?_⟩
  intro T B hTN hTnc hBT hBsq hgen
  by_contra hge
  push Not at hge
  obtain ⟨U, A, hUTB, hAge, hA4, hUdeg⟩ := hex T B ((le_max_left N1 N2).trans hTN) hTnc hBT hBsq hge
  have hpinch : 2 * (T \ B).card ≤ B.card ^ 2 := anchor_sq_ge_two_nonanchors hTnc hBT hgen
  have hsec2 : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 :=
    fun a ha b hb hab => secant_nonanchor_le_two hTnc hBT ha hb hab
  have hUgen : ∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hp
    obtain ⟨hpT, hpnotB⟩ := Finset.mem_sdiff.mp (hUTB hp)
    exact (hgen p hpT).resolve_left hpnotB
  have hlt := hsparse T B U ((le_max_right N1 N2).trans hTN) hTnc hBT hUTB hpinch hBsq
    hsec2 hUgen A hA4 hUdeg
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R10
