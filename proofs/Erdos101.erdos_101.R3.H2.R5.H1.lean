import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Color the anchors independently with four colors. On each four-point line the four
disjoint witness sets prescribe colors on sixteen anchors. At least one in every
`4 ^ 16` colorings realizes a fixed ordering of the four points. Double-counting
line–coloring pairs gives one coloring that works for the required number of lines.
-/

open EuclideanGeometry Finset
open scoped Classical

namespace AnchorColoring

/-- Fixing colors on at most sixteen inputs loses at most a factor of `4 ^ 16`. -/
private theorem count_extensions {X : Type*} [DecidableEq X] [Fintype X] (D : Finset X)
    (hD : D.card ≤ 16) (u : X → Fin 4) (good : (X → Fin 4) → Prop) [DecidablePred good]
    (hgood : ∀ c, (∀ x ∈ D, c x = u x) → good c) :
    Fintype.card (X → Fin 4) ≤ 4 ^ 16 * (univ.filter good).card := by
  classical
  let free : Finset X := univ \ D
  let choices (x : X) : Finset (Fin 4) := if x ∈ D then {u x} else univ
  let extns := Fintype.piFinset choices
  have hsub : extns ⊆ univ.filter good := by
    intro c hc
    apply mem_filter.mpr ⟨mem_univ _, hgood c ?_⟩
    intro x hx
    have := Fintype.mem_piFinset.mp hc x
    simpa [choices, hx] using this
  have hcard : extns.card = 4 ^ free.card := by
    rw [show extns = Fintype.piFinset choices from rfl, Fintype.card_piFinset]
    have hsize (x : X) : (choices x).card = if x ∈ D then 1 else 4 := by
      by_cases hx : x ∈ D <;> simp [choices, hx]
    simp_rw [hsize]
    rw [Finset.prod_ite]
    simp [free, sdiff_eq_filter]
  have split : free.card + D.card = Fintype.card X := by
    simpa [free] using card_sdiff_add_card_eq_card (subset_univ D)
  calc
    Fintype.card (X → Fin 4) = 4 ^ (free.card + D.card) := by simp [split]
    _ = 4 ^ D.card * extns.card := by rw [pow_add, hcard, Nat.mul_comm]
    _ ≤ 4 ^ 16 * (univ.filter good).card :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hD) (card_le_card hsub)

/-- The average over all colorings is at least the reciprocal of the extension loss. -/
private theorem many_lines {X Y : Type*} [Fintype X] [Nonempty X] (A : Finset Y)
    (good : Y → X → Prop) {K : ℕ}
    (h : ∀ L ∈ A, Fintype.card X ≤ K * (univ.filter (good L)).card) :
    ∃ c : X, A.card ≤ K * (A.filter (fun L => good L c)).card := by
  classical
  let kept (c : X) := (A.filter (fun L => good L c)).card
  obtain ⟨c, _, hc⟩ := exists_max_image (univ : Finset X) kept univ_nonempty
  refine ⟨c, ?_⟩
  have swap : (∑ L ∈ A, (univ.filter (good L)).card) = ∑ b : X, kept b :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  have total : Fintype.card X * A.card ≤ Fintype.card X * (K * kept c) := calc
    _ = ∑ _L ∈ A, Fintype.card X := by simp [Nat.mul_comm]
    _ ≤ ∑ L ∈ A, K * (univ.filter (good L)).card := sum_le_sum h
    _ = K * ∑ b : X, kept b := by rw [← Finset.mul_sum, swap]
    _ ≤ K * ∑ _b : X, kept c :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun b hb => hc b hb))
    _ = _ := by simp [Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left total Fintype.card_pos

private noncomputable def block {B : Finset ℝ²} (c : B → Fin 4) (i : Fin 4) : Finset ℝ² :=
  B.filter (fun a => ∃ ha : a ∈ B, c ⟨a, ha⟩ = i)

private theorem mem_block {B : Finset ℝ²} {c : B → Fin 4} {a : ℝ²} (ha : a ∈ B)
    {i : Fin 4} : a ∈ block c i ↔ c ⟨a, ha⟩ = i := by
  simp [block, ha]

private def separates (U : Finset ℝ²) (W : ℝ² → Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    {B : Finset ℝ²} (c : B → Fin 4) : Prop :=
  ∀ i, (U.filter (fun p => p ∈ L ∧ W p ⊆ block c i)).card = 1

/-- Label the four points of one line and prescribe its label on all four witnesses.
Their disjointness makes the sixteen prescriptions compatible. -/
private theorem count_line (U B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hw : ∀ p ∈ U, W p ⊆ B ∧ (W p).card = 4) (L : AffineSubspace ℝ ℝ²)
    (hfour : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hdis : ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → Disjoint (W p) (W q)) :
    Fintype.card (B → Fin 4) ≤ 4 ^ 16 * (univ.filter (separates U W L (B := B))).card := by
  classical
  let X := U.filter (fun p => p ∈ L)
  have hx : X.card = 4 := OMA.R_Erdos101_erdos_101_R3_H2_R5.four_points hfour
  let label : X ≃ Fin 4 := Finset.equivFinOfCardEq hx
  have facts (p : X) : (p : ℝ²) ∈ U ∧ (p : ℝ²) ∈ L := mem_filter.mp p.property
  let D : Finset B := univ.filter (fun a : B => (a : ℝ²) ∈ X.biUnion W)
  have hsmall : D.card ≤ 16 := calc
    D.card = (D.image (fun a : B => (a : ℝ²))).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (X.biUnion W).card := card_le_card (by
      rintro _ h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2)
    _ ≤ X.card * 4 := card_biUnion_le_card_mul _ _ _ (fun p hp =>
      ((hw p (mem_filter.mp hp).1).2).le)
    _ = 16 := by rw [hx]
  let u (a : B) : Fin 4 := if h : ∃ p : X, (a : ℝ²) ∈ W p then label h.choose else 0
  have prescribed (p : X) (a : B) (ha : (a : ℝ²) ∈ W p) : u a = label p := by
    have h : ∃ q : X, (a : ℝ²) ∈ W q := ⟨p, ha⟩
    simp only [u, dif_pos h]
    congr 1
    by_contra ne
    have dis := hdis _ (facts h.choose).1 _ (facts p).1 (facts h.choose).2 (facts p).2
      (fun eq => ne (Subtype.ext eq))
    exact Finset.disjoint_left.mp dis h.choose_spec ha
  refine count_extensions D hsmall u (separates U W L) ?_
  intro c hc
  have monochrome (p : X) {a : ℝ²} (ha : a ∈ W p) :
      a ∈ block c (label p) := by
    have hb := (hw _ (facts p).1).1 ha
    apply (mem_block hb).2
    have hd : (⟨a, hb⟩ : B) ∈ D :=
      mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨p, p.property, ha⟩⟩
    exact (hc _ hd).trans (prescribed p _ ha)
  intro i
  let q : X := label.symm i
  apply card_eq_one.mpr
  refine ⟨(q : ℝ²), ?_⟩
  ext p
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hp, hpL, hsub⟩
    let p' : X := ⟨p, mem_filter.mpr ⟨hp, hpL⟩⟩
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (W p).card by rw [(hw p hp).2]; decide)
    have hb := (hw p hp).1 ha
    have he : label p' = i := ((mem_block hb).mp (monochrome p' ha)).symm.trans
      ((mem_block hb).mp (hsub ha))
    exact congrArg Subtype.val (label.injective (he.trans (label.apply_symm_apply i).symm))
  · rintro rfl
    refine ⟨(facts q).1, (facts q).2, ?_⟩
    intro a ha
    simpa [q] using monochrome q ha

end AnchorColoring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5.H1 := by
  classical
  intro δ hδ
  refine ⟨δ / 4 ^ 16, div_pos hδ (by positivity), 0, ?_⟩
  intro U B _ W hw A hdense hlines
  let good := AnchorColoring.separates U W (B := B)
  obtain ⟨c, hc⟩ := AnchorColoring.many_lines A good (K := 4 ^ 16) (fun L hL =>
    AnchorColoring.count_line U B W hw L (hlines L hL).1 (hlines L hL).2)
  refine ⟨AnchorColoring.block c, fun _ => filter_subset .., ?_,
    A.filter (fun L => good L c), filter_subset .., ?_, fun _ hL => (mem_filter.mp hL).2⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro a ha hb
    have hB : a ∈ B := (mem_filter.mp ha).1
    exact hij (((AnchorColoring.mem_block hB).mp ha).symm.trans
      ((AnchorColoring.mem_block hB).mp hb))
  · have hreal : (A.card : ℝ) ≤ 4 ^ 16 * ((A.filter (fun L => good L c)).card : ℝ) := by
      exact_mod_cast hc
    calc
      δ / 4 ^ 16 * (U.card : ℝ) ^ 2 = (δ * (U.card : ℝ) ^ 2) / 4 ^ 16 := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by linarith [hdense.trans hreal])

