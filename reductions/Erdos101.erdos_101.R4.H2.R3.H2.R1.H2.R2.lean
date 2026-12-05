import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1

-- Reduction Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R2 of step Erdos101.erdos_101.R4.H2.R3.H2.R1.H2
-- Credit: @zazesty

/-!
# Four-Partite Strip Line Bijection and Minimum-Degree Core Reduction

Unconditionally transforms the vertical-strip endpoint-pair incidence family of
`Erdos101.erdos_101.R4.H2.R3.H2.R1.H2` into an equicardinal family `A` of exact
four-point lines meeting the four pairwise disjoint vertical strips
`V0 = {p ∈ V | p 0 < s}`, `V1 = {p ∈ V | s < p 0 < t}`, `V2 = {p ∈ V | t < p 0 < u}`,
`V3 = {p ∈ V | u < p 0}` in exactly one point each (`NonCollinearFor 5` prevents
any fifth point on the line, forcing uniqueness in every strip and injectivity of
the endpoint-to-line map).

This splits the strip incidence bound into:
- `H1`: Iterative minimum-degree peeling for 4-partite four-point line families,
  extracting subparts `W0 ⊆ V0, ..., W3 ⊆ V3` and a quadratic subfamily `A' ⊆ A`
  preserving exact 4-partiteness where every point in `W0 ∪ W1 ∪ W2 ∪ W3` lies on
  linearly many lines of `A'`.
- `H2`: Sparsity of regularized, linear-minimum-degree 4-partite vertical-strip
  four-point line configurations.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Iterative minimum-degree peeling for 4-partite four-point line families:
from any 4-partite family `A` of at least `δ |V|²` four-point lines across four
pairwise disjoint subsets `V0, V1, V2, V3 ⊆ V`, extract subparts `W0 ⊆ V0`,
`W1 ⊆ V1`, `W2 ⊆ V2`, `W3 ⊆ V3` and `A' ⊆ A` with `|A'| ≥ η |V|²`, exact
4-partiteness on `W0..W3`, and minimum degree `≥ η |V|` on `W0 ∪ W1 ∪ W2 ∪ W3`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        ∃ W0 W1 W2 W3 : Finset ℝ², ∃ A' : Finset (AffineSubspace ℝ ℝ²),
          W0 ⊆ V0 ∧ W1 ⊆ V1 ∧ W2 ⊆ V2 ∧ W3 ⊆ V3 ∧ A' ⊆ A ∧
          η * (V.card : ℝ) ^ 2 ≤ A'.card ∧
          (∀ L ∈ A',
            (W0.filter (fun p => p ∈ L)).card = 1 ∧
            (W1.filter (fun p => p ∈ L)).card = 1 ∧
            (W2.filter (fun p => p ∈ L)).card = 1 ∧
            (W3.filter (fun p => p ∈ L)).card = 1) ∧
          (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3,
            η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card)

/-- Sparsity of regularized, linear-minimum-degree 4-partite vertical-strip
four-point line configurations separated by three cuts `s < t < u`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W0 W1 W2 W3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      W0 ⊆ V → W1 ⊆ V → W2 ⊆ V → W3 ⊆ V →
      ∀ s t u : ℝ, s < t → t < u →
        (∀ p ∈ W0, p 0 < s) →
        (∀ p ∈ W1, s < p 0 ∧ p 0 < t) →
        (∀ p ∈ W2, t < p 0 ∧ p 0 < u) →
        (∀ p ∈ W3, u < p 0) →
        ∀ A' : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            (W0.filter (fun p => p ∈ L)).card = 1 ∧
            (W1.filter (fun p => p ∈ L)).card = 1 ∧
            (W2.filter (fun p => p ∈ L)).card = 1 ∧
            (W3.filter (fun p => p ∈ L)).card = 1) →
          (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3,
            η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
          (A'.card : ℝ) < η * (V.card : ℝ) ^ 2

lemma line_card_le_four {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {a d : ℝ²} :
    (V.filter (fun p => p ∈ line[ℝ, a, d])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
  have hTcol : Collinear ℝ (T : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, d -ᵥ a, ?_⟩
    intro p hp
    have hpL : p ∈ line[ℝ, a, d] := (Finset.mem_filter.mp (hTsub hp)).2
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hpL
    obtain ⟨r, rfl⟩ := hpL
    exact ⟨r, by rw [AffineMap.lineMap_apply]⟩
  have hTV : (T : Set ℝ²) ⊆ (V : Set ℝ²) := fun p hp => (Finset.mem_filter.mp (hTsub hp)).1
  exact hnc (T : Set ℝ²) hTV T.finite_toSet (by rw [Set.ncard_coe_finset, hTcard]) hTcol

lemma filter_eq_four_set {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {a b c d : ℝ²} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hbL : b ∈ line[ℝ, a, d]) (hcL : c ∈ line[ℝ, a, d]) :
    V.filter (fun p => p ∈ line[ℝ, a, d]) = {a, b, c, d} := by
  have hsub : ({a, b, c, d} : Finset ℝ²) ⊆ V.filter (fun p => p ∈ line[ℝ, a, d]) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hb, hbL⟩
    · exact Finset.mem_filter.mpr ⟨hc, hcL⟩
    · exact Finset.mem_filter.mpr ⟨hd, right_mem_affineSpan_pair ℝ _ _⟩
  have hcard4 : ({a, b, c, d} : Finset ℝ²).card = 4 := by
    simp [hab, hac, had, hbc, hbd, hcd]
  have hle : (V.filter (fun p => p ∈ line[ℝ, a, d])).card ≤ ({a, b, c, d} : Finset ℝ²).card := by
    rw [hcard4]
    exact line_card_le_four hnc
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

lemma strip_filter_card_one {V Vi : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {a b c d x : ℝ²} (hflt : V.filter (fun p => p ∈ L) = {a, b, c, d})
    (hVi : Vi ⊆ V) (hx : x ∈ Vi) (hx_in : x ∈ ({a, b, c, d} : Finset ℝ²))
    (hother : ∀ y ∈ ({a, b, c, d} : Finset ℝ²), y ∈ Vi → y = x) :
    (Vi.filter (fun p => p ∈ L)).card = 1 := by
  have heq : Vi.filter (fun p => p ∈ L) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hyVi, hyL⟩
      have hy4 : y ∈ ({a, b, c, d} : Finset ℝ²) := hflt ▸ Finset.mem_filter.mpr ⟨hVi hyVi, hyL⟩
      exact hother y hy4 hyVi
    · rintro rfl
      have hxL : y ∈ L := (Finset.mem_filter.mp (hflt.symm ▸ hx_in)).2
      exact ⟨hx, hxL⟩
  rw [heq, Finset.card_singleton]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1.H2 := by
  intro hpeel hsparse δ hδ
  obtain ⟨η, hη, N1, hpeel_inst⟩ := hpeel δ hδ
  obtain ⟨N2, hsparse_inst⟩ := hsparse η hη
  refine ⟨max N1 N2, ?_⟩
  intro V hN hnc s t u hst htu
  by_contra hnotlt
  push Not at hnotlt
  let V0 : Finset ℝ² := V.filter (fun p => p 0 < s)
  let V1 : Finset ℝ² := V.filter (fun p => s < p 0 ∧ p 0 < t)
  let V2 : Finset ℝ² := V.filter (fun p => t < p 0 ∧ p 0 < u)
  let V3 : Finset ℝ² := V.filter (fun p => u < p 0)
  have h01 : Disjoint V0 V1 := Finset.disjoint_left.mpr fun p h0 h1 => by
    have a0 := (Finset.mem_filter.mp h0).2; have a1 := (Finset.mem_filter.mp h1).2; linarith
  have h02 : Disjoint V0 V2 := Finset.disjoint_left.mpr fun p h0 h2 => by
    have a0 := (Finset.mem_filter.mp h0).2; have a2 := (Finset.mem_filter.mp h2).2; linarith
  have h03 : Disjoint V0 V3 := Finset.disjoint_left.mpr fun p h0 h3 => by
    have a0 := (Finset.mem_filter.mp h0).2; have a3 := (Finset.mem_filter.mp h3).2; linarith
  have h12 : Disjoint V1 V2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; linarith
  have h13 : Disjoint V1 V3 := Finset.disjoint_left.mpr fun p h1 h3 => by
    have a1 := (Finset.mem_filter.mp h1).2; have a3 := (Finset.mem_filter.mp h3).2; linarith
  have h23 : Disjoint V2 V3 := Finset.disjoint_left.mpr fun p h2 h3 => by
    have a2 := (Finset.mem_filter.mp h2).2; have a3 := (Finset.mem_filter.mp h3).2; linarith
  let E : Finset (ℝ² × ℝ²) := (V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧
    (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ line[ℝ, e.1, e.2]) ∧
    (∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ line[ℝ, e.1, e.2]))
  have hE_char : ∀ e ∈ E,
      ∃ b c : ℝ², b ∈ V1 ∧ c ∈ V2 ∧ e.1 ∈ V0 ∧ e.2 ∈ V3 ∧
        V.filter (fun p => p ∈ line[ℝ, e.1, e.2]) = {e.1, b, c, e.2} := by
    intro e he
    obtain ⟨heVV, ha0, hd3, ⟨b, hbV, hb1, hb2, hbL⟩, ⟨c, hcV, hc1, hc2, hcL⟩⟩ :=
      Finset.mem_filter.mp he
    obtain ⟨haV, hdV⟩ := Finset.mem_product.mp heVV
    have hab : e.1 ≠ b := fun h => by rw [h] at ha0; linarith
    have hac : e.1 ≠ c := fun h => by rw [h] at ha0; linarith
    have had : e.1 ≠ e.2 := fun h => by rw [h] at ha0; linarith
    have hbc : b ≠ c := fun h => by rw [h] at hb2; linarith
    have hbd : b ≠ e.2 := fun h => by rw [h] at hb2; linarith
    have hcd : c ≠ e.2 := fun h => by rw [h] at hc2; linarith
    refine ⟨b, c, Finset.mem_filter.mpr ⟨hbV, hb1, hb2⟩, Finset.mem_filter.mpr ⟨hcV, hc1, hc2⟩,
      Finset.mem_filter.mpr ⟨haV, ha0⟩, Finset.mem_filter.mpr ⟨hdV, hd3⟩,
      filter_eq_four_set hnc haV hbV hcV hdV hab hac had hbc hbd hcd hbL hcL⟩
  have hE_inj : Set.InjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) (E : Set (ℝ² × ℝ²)) := by
    intro e1 he1 e2 he2 hline
    obtain ⟨b1, c1, hb1, hc1, ha1, hd1, hflt1⟩ := hE_char e1 he1
    obtain ⟨b2, c2, hb2, hc2, ha2, hd2, hflt2⟩ := hE_char e2 he2
    have hset : ({e1.1, b1, c1, e1.2} : Finset ℝ²) = {e2.1, b2, c2, e2.2} := by
      dsimp only at hline
      rw [← hflt1, ← hflt2, hline]
    have hmem1 : e1.1 ∈ ({e2.1, b2, c2, e2.2} : Finset ℝ²) := hset ▸ by simp
    have hmem2 : e1.2 ∈ ({e2.1, b2, c2, e2.2} : Finset ℝ²) := hset ▸ by simp
    have he1_eq : e1.1 = e2.1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h | h | h | h
      · exact h
      · exfalso; exact Finset.disjoint_left.mp h01 ha1 (h ▸ hb2)
      · exfalso; exact Finset.disjoint_left.mp h02 ha1 (h ▸ hc2)
      · exfalso; exact Finset.disjoint_left.mp h03 ha1 (h ▸ hd2)
    have he2_eq : e1.2 = e2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h | h | h | h
      · exfalso; exact Finset.disjoint_right.mp h03 hd1 (h ▸ ha2)
      · exfalso; exact Finset.disjoint_right.mp h13 hd1 (h ▸ hb2)
      · exfalso; exact Finset.disjoint_right.mp h23 hd1 (h ▸ hc2)
      · exact h
    exact Prod.ext he1_eq he2_eq
  let A : Finset (AffineSubspace ℝ ℝ²) := E.image (fun e => line[ℝ, e.1, e.2])
  have hA_card : A.card = E.card := Finset.card_image_of_injOn hE_inj
  have hA_dense : δ * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    rw [hA_card]; exact hnotlt
  have hA_prop : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨b, c, hb1, hc2, ha0, hd3, hflt⟩ := hE_char e heE
    have haV : e.1 ∈ V := (Finset.mem_filter.mp ha0).1
    have hdV : e.2 ∈ V := (Finset.mem_filter.mp hd3).1
    have had : e.1 ≠ e.2 := fun heq => Finset.disjoint_left.mp h03 ha0 (heq ▸ hd3)
    have h4 : line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
      refine ⟨⟨e.1, haV, e.2, hdV, had, rfl⟩, ?_⟩
      have heq : ((V.filter (fun p => p ∈ line[ℝ, e.1, e.2]) : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, e.1, e.2] : Set ℝ²) ∩ (V : Set ℝ²) := by
        ext p; simp [and_comm]
      rw [← heq, Set.ncard_coe_finset, hflt]
      have hab : e.1 ≠ b := fun h => Finset.disjoint_left.mp h01 ha0 (h ▸ hb1)
      have hac : e.1 ≠ c := fun h => Finset.disjoint_left.mp h02 ha0 (h ▸ hc2)
      have hbc : b ≠ c := fun h => Finset.disjoint_left.mp h12 hb1 (h ▸ hc2)
      have hbd : b ≠ e.2 := fun h => Finset.disjoint_left.mp h13 hb1 (h ▸ hd3)
      have hcd : c ≠ e.2 := fun h => Finset.disjoint_left.mp h23 hc2 (h ▸ hd3)
      simp [hab, hac, had, hbc, hbd, hcd]
    have hc0 : (V0.filter (fun p => p ∈ line[ℝ, e.1, e.2])).card = 1 :=
      strip_filter_card_one hflt (Finset.filter_subset _ _) ha0 (by simp) (fun y hy hy0 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · rfl
        · exact (Finset.disjoint_left.mp h01 hy0 hb1).elim
        · exact (Finset.disjoint_left.mp h02 hy0 hc2).elim
        · exact (Finset.disjoint_left.mp h03 hy0 hd3).elim)
    have hc1 : (V1.filter (fun p => p ∈ line[ℝ, e.1, e.2])).card = 1 :=
      strip_filter_card_one hflt (Finset.filter_subset _ _) hb1 (by simp) (fun y hy hy1 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact (Finset.disjoint_right.mp h01 hy1 ha0).elim
        · rfl
        · exact (Finset.disjoint_left.mp h12 hy1 hc2).elim
        · exact (Finset.disjoint_left.mp h13 hy1 hd3).elim)
    have hc2' : (V2.filter (fun p => p ∈ line[ℝ, e.1, e.2])).card = 1 :=
      strip_filter_card_one hflt (Finset.filter_subset _ _) hc2 (by simp) (fun y hy hy2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact (Finset.disjoint_right.mp h02 hy2 ha0).elim
        · exact (Finset.disjoint_right.mp h12 hy2 hb1).elim
        · rfl
        · exact (Finset.disjoint_left.mp h23 hy2 hd3).elim)
    have hc3 : (V3.filter (fun p => p ∈ line[ℝ, e.1, e.2])).card = 1 :=
      strip_filter_card_one hflt (Finset.filter_subset _ _) hd3 (by simp) (fun y hy hy3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact (Finset.disjoint_right.mp h03 hy3 ha0).elim
        · exact (Finset.disjoint_right.mp h13 hy3 hb1).elim
        · exact (Finset.disjoint_right.mp h23 hy3 hc2).elim
        · rfl)
    exact ⟨h4, hc0, hc1, hc2', hc3⟩
  obtain ⟨W0, W1, W2, W3, A', hW0, hW1, hW2, hW3, hA'A, hA'card, hA'part, hmindeg⟩ :=
    hpeel_inst V V0 V1 V2 V3 ((le_max_left N1 N2).trans hN)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      h01 h02 h03 h12 h13 h23 A hA_dense hA_prop
  have hlt := hsparse_inst V W0 W1 W2 W3 ((le_max_right N1 N2).trans hN) hnc
    (hW0.trans (Finset.filter_subset _ _)) (hW1.trans (Finset.filter_subset _ _))
    (hW2.trans (Finset.filter_subset _ _)) (hW3.trans (Finset.filter_subset _ _))
    s t u hst htu
    (fun p hp => (Finset.mem_filter.mp (hW0 hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hW1 hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hW2 hp)).2)
    (fun p hp => (Finset.mem_filter.mp (hW3 hp)).2)
    A'
    (fun L hL => ⟨(hA_prop L (hA'A hL)).1, hA'part L hL⟩)
    hmindeg
  linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R2
