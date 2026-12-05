import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R1

/-!
# Reduction of `Erdos101.erdos_101.R5.H2.R4.H2.R1.H2`: shear affine-graph normalization,
exact 4-strip transversality, 16-packing threshold, and minimum-degree 4-partite core

Target `OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1.H2` asks for subquadratic sparsity
`(A.card : ℝ) < ε * V.card ^ 2` of a family `A` of four-point lines in a five-free set
`V ⊆ ℝ²` where every line of `A` hits each of the four open parallel strips defined by
`p 0 + t * p 1 ∈ (-∞, a), (a, b), (b, d), (d, ∞)` (`a < b < d`).

We prove unconditionally:
1. Exact 4-strip transversality (`strip_exact_one`): the four open parallel strips
   `V0, V1, V2, V3 ⊆ V` are pairwise disjoint, and every `L ∈ A` meets each `Vi` in
   exact cardinality `1` (so no incident point lies on the cut lines `{a, b, d}`).
2. Invertible shear normalization to explicit affine graphs (`shear_line_iff_graph`,
   `shear_five_free`, `affine_graph_pair_packing`): the bijection `σ(p) = (p 0 + t * p 1, p 1)`
   maps `V0, V1, V2, V3` to four vertical open strips `S0, S1, S2, S3 ⊆ ℝ × ℝ`, preserves
   five-freeness for all affine graphs `q.2 = l.1 * q.1 + l.2`, and maps `A` injectively to
   slope-intercept pairs `G ⊆ ℝ × ℝ` with exact incidence equivalence.
3. Exact 4-partite pair-packing threshold (`sixteen_mul_G_le_sq`): for every `i ≠ j`,
   `G.card ≤ Si.card * Sj.card`; summing over all 6 pairs and applying the sum-of-squares
   identity yields `16 * G.card ≤ (S0.card + S1.card + S2.card + S3.card) ^ 2 ≤ V.card ^ 2`,
   discharging the regime `1 / 16 < ε` unconditionally.

This splits `R5.H2.R4.H2.R1.H2` into:
- `H1`: 4-partite minimum-degree core extraction on affine-graph strip systems (iterative
  peeling of vertices below degree `(ε / 2) * |S|` preserves `(ε / 2) * |S|^2` graphs);
- `H2`: subquadratic sparsity `(G.card : ℝ) < (ε / 2) * P.card ^ 2` for `0 < ε ≤ 1 / 16` on
  minimum-degree five-free 4-partite vertical-strip affine-graph configurations with linear
  strip sizes and uniform linear point degree.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R1

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R5
open scoped Classical Finset

/-- 4-partite minimum-degree core extraction on affine-graph strip systems: from four
pairwise-disjoint finite sets `S0, S1, S2, S3 ⊆ ℝ × ℝ` and a family `G` of at least
`ε * |S0 ∪ S1 ∪ S2 ∪ S3|^2` affine graphs `q.2 = l.1 * q.1 + l.2` each meeting every `Si`
in 1 point, extract subsets `Pi ⊆ Si` and `G' ⊆ G` of size `≥ (ε / 2) * |S|^2` retaining
1 point per strip and minimum point degree `≥ (ε / 2) * |S|` on `P0 ∪ P1 ∪ P2 ∪ P3`. -/
def H1 : Prop :=
  let inc := fun (l q : ℝ × ℝ) => q.2 = l.1 * q.1 + l.2
  ∀ ε : ℝ, 0 < ε →
    ∀ (S0 S1 S2 S3 G : Finset (ℝ × ℝ)),
      Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S0 S3 →
      Disjoint S1 S2 → Disjoint S1 S3 → Disjoint S2 S3 →
      (∀ l ∈ G,
        (S0.filter (inc l)).card = 1 ∧ (S1.filter (inc l)).card = 1 ∧
        (S2.filter (inc l)).card = 1 ∧ (S3.filter (inc l)).card = 1) →
      ε * ((S0 ∪ S1 ∪ S2 ∪ S3).card : ℝ) ^ 2 ≤ G.card →
      ∃ P0 P1 P2 P3 G' : Finset (ℝ × ℝ),
        P0 ⊆ S0 ∧ P1 ⊆ S1 ∧ P2 ⊆ S2 ∧ P3 ⊆ S3 ∧ G' ⊆ G ∧
        (ε / 2) * ((S0 ∪ S1 ∪ S2 ∪ S3).card : ℝ) ^ 2 ≤ G'.card ∧
        (∀ l ∈ G',
          (P0.filter (inc l)).card = 1 ∧ (P1.filter (inc l)).card = 1 ∧
          (P2.filter (inc l)).card = 1 ∧ (P3.filter (inc l)).card = 1) ∧
        ∀ q ∈ P0 ∪ P1 ∪ P2 ∪ P3,
          (ε / 2) * ((S0 ∪ S1 ∪ S2 ∪ S3).card : ℝ) ≤
            (G'.filter (fun l => inc l q)).card

/-- Core: subquadratic sparsity for `0 < ε ≤ 1 / 16` on minimum-degree five-free 4-partite
vertical-strip affine-graph configurations `(P0, P1, P2, P3, G)` separated by `a < b < d`,
with linear strip sizes `≥ (ε / 2) * |P|` and minimum point degree `≥ (ε / 2) * |P|`. -/
def H2 : Prop :=
  let inc := fun (l q : ℝ × ℝ) => q.2 = l.1 * q.1 + l.2
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ N : ℕ,
    ∀ (P0 P1 P2 P3 G : Finset (ℝ × ℝ)), ∀ a b d : ℝ,
      let P := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ P.card → a < b → b < d →
      (∀ q ∈ P0, q.1 < a) →
      (∀ q ∈ P1, a < q.1 ∧ q.1 < b) →
      (∀ q ∈ P2, b < q.1 ∧ q.1 < d) →
      (∀ q ∈ P3, d < q.1) →
      (∀ l : ℝ × ℝ, (P.filter (inc l)).card ≤ 4) →
      (ε / 2) * (P.card : ℝ) ≤ P0.card →
      (ε / 2) * (P.card : ℝ) ≤ P1.card →
      (ε / 2) * (P.card : ℝ) ≤ P2.card →
      (ε / 2) * (P.card : ℝ) ≤ P3.card →
      (∀ l ∈ G,
        (P0.filter (inc l)).card = 1 ∧ (P1.filter (inc l)).card = 1 ∧
        (P2.filter (inc l)).card = 1 ∧ (P3.filter (inc l)).card = 1) →
      (∀ q ∈ P, (ε / 2) * (P.card : ℝ) ≤ (G.filter (fun l => inc l q)).card) →
      (G.card : ℝ) < (ε / 2) * (P.card : ℝ) ^ 2

/-- Any four-point line meeting four pairwise-disjoint subsets of `V` meets each subset in
exact cardinality `1`. -/
lemma strip_exact_one {V V0 V1 V2 V3 : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h0 : V0 ⊆ V) (h1 : V1 ⊆ V) (h2 : V2 ⊆ V) (h3 : V3 ⊆ V)
    (d01 : Disjoint V0 V1) (d02 : Disjoint V0 V2) (d03 : Disjoint V0 V3)
    (d12 : Disjoint V1 V2) (d13 : Disjoint V1 V3) (d23 : Disjoint V2 V3)
    (hL4 : (V.filter (fun p => p ∈ L)).card = 4)
    (m0 : ∃ p ∈ V0, p ∈ L) (m1 : ∃ p ∈ V1, p ∈ L)
    (m2 : ∃ p ∈ V2, p ∈ L) (m3 : ∃ p ∈ V3, p ∈ L) :
    (V0.filter (fun p => p ∈ L)).card = 1 ∧
    (V1.filter (fun p => p ∈ L)).card = 1 ∧
    (V2.filter (fun p => p ∈ L)).card = 1 ∧
    (V3.filter (fun p => p ∈ L)).card = 1 := by
  have c0 : 1 ≤ (V0.filter (fun p => p ∈ L)).card :=
    Finset.card_pos.mpr (let ⟨p, hp0, hpL⟩ := m0; ⟨p, Finset.mem_filter.mpr ⟨hp0, hpL⟩⟩)
  have c1 : 1 ≤ (V1.filter (fun p => p ∈ L)).card :=
    Finset.card_pos.mpr (let ⟨p, hp1, hpL⟩ := m1; ⟨p, Finset.mem_filter.mpr ⟨hp1, hpL⟩⟩)
  have c2 : 1 ≤ (V2.filter (fun p => p ∈ L)).card :=
    Finset.card_pos.mpr (let ⟨p, hp2, hpL⟩ := m2; ⟨p, Finset.mem_filter.mpr ⟨hp2, hpL⟩⟩)
  have c3 : 1 ≤ (V3.filter (fun p => p ∈ L)).card :=
    Finset.card_pos.mpr (let ⟨p, hp3, hpL⟩ := m3; ⟨p, Finset.mem_filter.mpr ⟨hp3, hpL⟩⟩)
  have hfsub : (V0 ∪ V1 ∪ V2 ∪ V3).filter (fun p => p ∈ L) ⊆ V.filter (fun p => p ∈ L) :=
    Finset.filter_subset_filter _ (Finset.union_subset
      (Finset.union_subset (Finset.union_subset h0 h1) h2) h3)
  have hd01 : Disjoint (V0.filter (fun p => p ∈ L)) (V1.filter (fun p => p ∈ L)) :=
    d01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd01_2 : Disjoint ((V0 ∪ V1).filter (fun p => p ∈ L)) (V2.filter (fun p => p ∈ L)) :=
    (Finset.disjoint_union_left.mpr ⟨d02, d12⟩).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  have hd012_3 : Disjoint ((V0 ∪ V1 ∪ V2).filter (fun p => p ∈ L)) (V3.filter (fun p => p ∈ L)) :=
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum :
      (V0.filter (fun p => p ∈ L)).card + (V1.filter (fun p => p ∈ L)).card +
      (V2.filter (fun p => p ∈ L)).card + (V3.filter (fun p => p ∈ L)).card ≤ 4 := by
    calc _ = ((V0 ∪ V1 ∪ V2 ∪ V3).filter (fun p => p ∈ L)).card := by
          rw [Finset.filter_union, Finset.card_union_of_disjoint hd012_3,
            Finset.filter_union, Finset.card_union_of_disjoint hd01_2,
            Finset.filter_union, Finset.card_union_of_disjoint hd01]
      _ ≤ (V.filter (fun p => p ∈ L)).card := Finset.card_le_card hfsub
      _ = 4 := hL4
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The shear map `p ↦ (p 0 + t * p 1, p 1)` is injective on `ℝ²`. -/
lemma shear_injective (t : ℝ) :
    Function.Injective (fun p : ℝ² => (p 0 + t * p 1, p 1)) := by
  intro p q heq
  have h0 : p 0 + t * p 1 = q 0 + t * q 1 := congrArg Prod.fst heq
  have h1 : p 1 = q 1 := congrArg Prod.snd heq
  ext i
  fin_cases i
  · change p 0 = q 0; rw [h1] at h0; linarith
  · exact h1

/-- Any locus `{p : ℝ² | p 1 = m * (p 0 + t * p 1) + c}` is collinear in `ℝ²`. -/
lemma shear_graph_collinear (t m c : ℝ) :
    Collinear ℝ {p : ℝ² | p 1 = m * (p 0 + t * p 1) + c} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  let A : ℝ := -m
  let B : ℝ := 1 - m * t
  let D : ℝ := A ^ 2 + B ^ 2
  have hDpos : 0 < D := by
    by_cases hm : m = 0
    · dsimp only [D, A, B]; rw [hm]; norm_num
    · have hA : 0 < A ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hm)
      have hB : 0 ≤ B ^ 2 := sq_nonneg B
      dsimp only [D]; linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  let p0 : ℝ² :=
    (c * A / D) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    (c * B / D) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  let v : ℝ² :=
    (-B) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    A • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  refine ⟨p0, v, ?_⟩
  intro p hp
  have hlin : A * p 0 + B * p 1 = c := by
    change p 1 = m * (p 0 + t * p 1) + c at hp
    dsimp only [A, B]; linarith
  refine ⟨(A * p 1 - B * p 0) / D, ?_⟩
  ext i
  fin_cases i
  · simp only [p0, v, Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]
    field_simp [hDne]
    dsimp only [D]
    linear_combination A * hlin
  · simp only [p0, v, Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add]
    field_simp [hDne]
    dsimp only [D]
    linear_combination B * hlin

/-- Five-freeness of `V ⊆ ℝ²` implies no affine graph `q.2 = l.1 * q.1 + l.2` carries 5 points
of the sheared point set `V.image (fun p => (p 0 + t * p 1, p 1))`. -/
theorem shear_five_free {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²)) (t : ℝ)
    (l : ℝ × ℝ) :
    let σ : ℝ² → ℝ × ℝ := fun p => (p 0 + t * p 1, p 1)
    ((V.image σ).filter (fun q => q.2 = l.1 * q.1 + l.2)).card ≤ 4 := by
  intro σ
  let F : Finset ℝ² := V.filter (fun p => p 1 = l.1 * (p 0 + t * p 1) + l.2)
  have heq : (V.image σ).filter (fun q => q.2 = l.1 * q.1 + l.2) = F.image σ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, F, σ]
    constructor
    · rintro ⟨⟨p, hpV, rfl⟩, hq⟩; exact ⟨p, ⟨hpV, hq⟩, rfl⟩
    · rintro ⟨p, ⟨hpV, hp⟩, rfl⟩; exact ⟨⟨p, hpV, rfl⟩, hp⟩
  rw [heq, Finset.card_image_of_injective F (shear_injective t)]
  by_contra hgt
  have h5 : 5 ≤ F.card := by omega
  obtain ⟨B, hBF, hBcard⟩ := Finset.exists_subset_card_eq h5
  have hBcol : Collinear ℝ (B : Set ℝ²) :=
    (shear_graph_collinear t l.1 l.2).subset (fun p hp => (Finset.mem_filter.mp (hBF hp)).2)
  exact hnc (B : Set ℝ²) (Finset.coe_subset.mpr (hBF.trans (Finset.filter_subset _ V)))
    B.finite_toSet (by simpa [Set.ncard_coe_finset] using hBcard) hBcol

/-- Any affine line `line[ℝ, p0, p3]` whose sheared endpoints have distinct first coordinates
is characterized identically by the affine graph `q.2 = m * q.1 + c`. -/
theorem shear_line_iff_graph (t : ℝ) {p0 p3 : ℝ²}
    (hne : p0 0 + t * p0 1 ≠ p3 0 + t * p3 1) :
    let x0 : ℝ := p0 0 + t * p0 1
    let x3 : ℝ := p3 0 + t * p3 1
    let m : ℝ := (p3 1 - p0 1) / (x3 - x0)
    let c : ℝ := p0 1 - m * x0
    ∀ p : ℝ², p ∈ line[ℝ, p0, p3] ↔ p 1 = m * (p 0 + t * p 1) + c := by
  intro x0 x3 m c p
  have hdx : x3 - x0 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hlin : (s * (p3 0 - p0 0) + p0 0) + t * (s * (p3 1 - p0 1) + p0 1) =
        x0 + s * (x3 - x0) := by
      dsimp only [x0, x3]; ring
    rw [hlin]
    dsimp only [m, c]
    field_simp [hdx]
    ring
  · intro hp
    refine ⟨(p 0 + t * p 1 - x0) / (x3 - x0), ?_⟩
    apply shear_injective t
    have hfst :
        (AffineMap.lineMap p0 p3 ((p 0 + t * p 1 - x0) / (x3 - x0))) 0 +
          t * (AffineMap.lineMap p0 p3 ((p 0 + t * p 1 - x0) / (x3 - x0))) 1 =
        p 0 + t * p 1 := by
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      dsimp only [x0, x3]
      field_simp [hdx]
      ring
    have hsnd :
        (AffineMap.lineMap p0 p3 ((p 0 + t * p 1 - x0) / (x3 - x0))) 1 = p 1 := by
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have heq : ((p 0 + t * p 1 - x0) / (x3 - x0)) * (p3 1 - p0 1) + p0 1 =
          m * (p 0 + t * p 1) + c := by
        dsimp only [m, c]
        field_simp [hdx]
        ring
      linarith
    exact Prod.ext hfst hsnd

/-- Pair-packing bound for affine graphs between two `x`-separated finite sets `X, Y ⊆ ℝ × ℝ`:
if every `l ∈ G` hits `X` and `Y` in at least 1 point, then `G.card ≤ X.card * Y.card`. -/
theorem affine_graph_pair_packing {X Y G : Finset (ℝ × ℝ)}
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, x.1 ≠ y.1)
    (hXY : ∀ l ∈ G,
      (X.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 1 ∧
      (Y.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 1) :
    G.card ≤ X.card * Y.card := by
  have hex : ∀ l ∈ G, ∃ xy : (ℝ × ℝ) × (ℝ × ℝ), xy.1 ∈ X ∧ xy.2 ∈ Y ∧
      xy.1.2 = l.1 * xy.1.1 + l.2 ∧ xy.2.2 = l.1 * xy.2.1 + l.2 := by
    intro l hl
    obtain ⟨hcX, hcY⟩ := hXY l hl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (X.filter (fun q => q.2 = l.1 * q.1 + l.2)).card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (Y.filter (fun q => q.2 = l.1 * q.1 + l.2)).card)
    obtain ⟨hxX, hxl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyY, hyl⟩ := Finset.mem_filter.mp hy
    exact ⟨(x, y), hxX, hyY, hxl, hyl⟩
  choose f hfX hfY hfx hfy using hex
  let g : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun l => if h : l ∈ G then f l h else ((0, 0), (0, 0))
  have hle : G.card ≤ (X ×ˢ Y).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro l hl
      have hlm : l ∈ G := hl
      change g l ∈ X ×ˢ Y
      dsimp only [g]
      rw [dif_pos hlm]
      exact Finset.mem_product.mpr ⟨hfX l hlm, hfY l hlm⟩
    · intro l1 hl1 l2 hl2 heq
      have h1 : l1 ∈ G := hl1
      have h2 : l2 ∈ G := hl2
      have hfeq : f l1 h1 = f l2 h2 := by
        change g l1 = g l2 at heq
        dsimp only [g] at heq
        rwa [dif_pos h1, dif_pos h2] at heq
      have hx1 : (f l1 h1).1.2 = l1.1 * (f l1 h1).1.1 + l1.2 := hfx l1 h1
      have hy1 : (f l1 h1).2.2 = l1.1 * (f l1 h1).2.1 + l1.2 := hfy l1 h1
      have hx2 : (f l1 h1).1.2 = l2.1 * (f l1 h1).1.1 + l2.2 := by rw [hfeq]; exact hfx l2 h2
      have hy2 : (f l1 h1).2.2 = l2.1 * (f l1 h1).2.1 + l2.2 := by rw [hfeq]; exact hfy l2 h2
      have hdx : (f l1 h1).1.1 - (f l1 h1).2.1 ≠ 0 :=
        sub_ne_zero.mpr (hsep _ (hfX l1 h1) _ (hfY l1 h1))
      have hm : l1.1 = l2.1 := by
        have hmul : (l1.1 - l2.1) * ((f l1 h1).1.1 - (f l1 h1).2.1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdx)
      have hc : l1.2 = l2.2 := by rw [hm] at hx1; linarith
      exact Prod.ext hm hc
  rwa [Finset.card_product] at hle

/-- Exact 4-partite pair-packing threshold: if `G.card ≤ Si.card * Sj.card` for all 6 pairs
among four strips, then `16 * G.card ≤ (S0.card + S1.card + S2.card + S3.card) ^ 2`. -/
theorem sixteen_mul_G_le_sq {n0 n1 n2 n3 g : ℕ}
    (h01 : g ≤ n0 * n1) (h02 : g ≤ n0 * n2) (h03 : g ≤ n0 * n3)
    (h12 : g ≤ n1 * n2) (h13 : g ≤ n1 * n3) (h23 : g ≤ n2 * n3) :
    16 * g ≤ (n0 + n1 + n2 + n3) ^ 2 := by
  have hreal : (16 : ℝ) * (g : ℝ) ≤ ((n0 : ℝ) + n1 + n2 + n3) ^ 2 := by
    have r01 : (g : ℝ) ≤ (n0 : ℝ) * n1 := by exact_mod_cast h01
    have r02 : (g : ℝ) ≤ (n0 : ℝ) * n2 := by exact_mod_cast h02
    have r03 : (g : ℝ) ≤ (n0 : ℝ) * n3 := by exact_mod_cast h03
    have r12 : (g : ℝ) ≤ (n1 : ℝ) * n2 := by exact_mod_cast h12
    have r13 : (g : ℝ) ≤ (n1 : ℝ) * n3 := by exact_mod_cast h13
    have r23 : (g : ℝ) ≤ (n2 : ℝ) * n3 := by exact_mod_cast h23
    have hsq :
        3 * ((n0 : ℝ) + n1 + n2 + n3) ^ 2 -
        8 * ((n0 : ℝ) * n1 + n0 * n2 + n0 * n3 + n1 * n2 + n1 * n3 + n2 * n3) =
        ((n0 : ℝ) - n1) ^ 2 + ((n0 : ℝ) - n2) ^ 2 + ((n0 : ℝ) - n3) ^ 2 +
        ((n1 : ℝ) - n2) ^ 2 + ((n1 : ℝ) - n3) ^ 2 + ((n2 : ℝ) - n3) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤
        ((n0 : ℝ) - n1) ^ 2 + ((n0 : ℝ) - n2) ^ 2 + ((n0 : ℝ) - n3) ^ 2 +
        ((n1 : ℝ) - n2) ^ 2 + ((n1 : ℝ) - n3) ^ 2 + ((n2 : ℝ) - n3) ^ 2 := by positivity
    linarith
  exact_mod_cast hreal

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1.H2 := by
  intro h1 h2 ε hε
  let inc := fun (l q : ℝ × ℝ) => q.2 = l.1 * q.1 + l.2
  have build_shear :
      ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
        NonCollinearFor 5 (V : Set ℝ²) →
        ∀ t a b d : ℝ, a < b → b < d →
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            ∀ J ∈ [Set.Iio a, Set.Ioo a b, Set.Ioo b d, Set.Ioi d],
              ∃ p ∈ V, p ∈ L ∧ p 0 + t * p 1 ∈ J) →
          ∃ S0 S1 S2 S3 G : Finset (ℝ × ℝ),
            (S0 ∪ S1 ∪ S2 ∪ S3).card ≤ V.card ∧
            G.card = A.card ∧
            (∀ q ∈ S0, q.1 < a) ∧
            (∀ q ∈ S1, a < q.1 ∧ q.1 < b) ∧
            (∀ q ∈ S2, b < q.1 ∧ q.1 < d) ∧
            (∀ q ∈ S3, d < q.1) ∧
            (∀ l : ℝ × ℝ, ((S0 ∪ S1 ∪ S2 ∪ S3).filter (inc l)).card ≤ 4) ∧
            (∀ l ∈ G,
              (S0.filter (inc l)).card = 1 ∧ (S1.filter (inc l)).card = 1 ∧
              (S2.filter (inc l)).card = 1 ∧ (S3.filter (inc l)).card = 1) := by
    intro V A hnc t a b d hab hbd hA
    let V0 := V.filter (fun p => p 0 + t * p 1 < a)
    let V1 := V.filter (fun p => a < p 0 + t * p 1 ∧ p 0 + t * p 1 < b)
    let V2 := V.filter (fun p => b < p 0 + t * p 1 ∧ p 0 + t * p 1 < d)
    let V3 := V.filter (fun p => d < p 0 + t * p 1)
    have hV0 : V0 ⊆ V := Finset.filter_subset _ V
    have hV1 : V1 ⊆ V := Finset.filter_subset _ V
    have hV2 : V2 ⊆ V := Finset.filter_subset _ V
    have hV3 : V3 ⊆ V := Finset.filter_subset _ V
    have d01 : Disjoint V0 V1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have d02 : Disjoint V0 V2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have d03 : Disjoint V0 V3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have d12 : Disjoint V1 V2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have d13 : Disjoint V1 V3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have d23 : Disjoint V2 V3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hA_one : ∀ L ∈ A,
        (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1 := by
      intro L hLA
      obtain ⟨hL4, hJ⟩ := hA L hLA
      have m0 : ∃ p ∈ V0, p ∈ L := by
        obtain ⟨p, hpV, hpL, hpJ⟩ := hJ (Set.Iio a) (by simp)
        exact ⟨p, Finset.mem_filter.mpr ⟨hpV, hpJ⟩, hpL⟩
      have m1 : ∃ p ∈ V1, p ∈ L := by
        obtain ⟨p, hpV, hpL, hpJ⟩ := hJ (Set.Ioo a b) (by simp)
        exact ⟨p, Finset.mem_filter.mpr ⟨hpV, hpJ⟩, hpL⟩
      have m2 : ∃ p ∈ V2, p ∈ L := by
        obtain ⟨p, hpV, hpL, hpJ⟩ := hJ (Set.Ioo b d) (by simp)
        exact ⟨p, Finset.mem_filter.mpr ⟨hpV, hpJ⟩, hpL⟩
      have m3 : ∃ p ∈ V3, p ∈ L := by
        obtain ⟨p, hpV, hpL, hpJ⟩ := hJ (Set.Ioi d) (by simp)
        exact ⟨p, Finset.mem_filter.mpr ⟨hpV, hpJ⟩, hpL⟩
      exact strip_exact_one hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 (four_points hL4) m0 m1 m2 m3
    let σ : ℝ² → ℝ × ℝ := fun p => (p 0 + t * p 1, p 1)
    let S0 := V0.image σ
    let S1 := V1.image σ
    let S2 := V2.image σ
    let S3 := V3.image σ
    have hSsub : S0 ∪ S1 ∪ S2 ∪ S3 ⊆ V.image σ := by
      refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
      · exact Finset.image_subset_image hV0
      · exact Finset.image_subset_image hV1
      · exact Finset.image_subset_image hV2
      · exact Finset.image_subset_image hV3
    have hScard : (S0 ∪ S1 ∪ S2 ∪ S3).card ≤ V.card := by
      calc (S0 ∪ S1 ∪ S2 ∪ S3).card ≤ (V.image σ).card := Finset.card_le_card hSsub
        _ = V.card := Finset.card_image_of_injective V (shear_injective t)
    have hS0 : ∀ q ∈ S0, q.1 < a := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    have hS1 : ∀ q ∈ S1, a < q.1 ∧ q.1 < b := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    have hS2 : ∀ q ∈ S2, b < q.1 ∧ q.1 < d := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    have hS3 : ∀ q ∈ S3, d < q.1 := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    have hS5 : ∀ l : ℝ × ℝ, ((S0 ∪ S1 ∪ S2 ∪ S3).filter (inc l)).card ≤ 4 := fun l =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hSsub)).trans (shear_five_free hnc t l)
    have hline_graph : ∀ L ∈ A, ∃ l : ℝ × ℝ, ∀ p : ℝ², p ∈ L ↔ inc l (σ p) := by
      intro L hLA
      obtain ⟨c0, _, _, c3⟩ := hA_one L hLA
      obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < (V0.filter (fun p => p ∈ L)).card)
      obtain ⟨p3, hp3⟩ := Finset.card_pos.mp (by omega : 0 < (V3.filter (fun p => p ∈ L)).card)
      obtain ⟨hp0V0, hp0L⟩ := Finset.mem_filter.mp hp0
      obtain ⟨hp3V3, hp3L⟩ := Finset.mem_filter.mp hp3
      have hx0 : p0 0 + t * p0 1 < a := (Finset.mem_filter.mp hp0V0).2
      have hx3 : d < p3 0 + t * p3 1 := (Finset.mem_filter.mp hp3V3).2
      have hxne : p0 0 + t * p0 1 ≠ p3 0 + t * p3 1 := ne_of_lt (by linarith)
      have hpne : p0 ≠ p3 := fun heq => hxne (by rw [heq])
      have hLeq : line[ℝ, p0, p3] = L := line_through (hA L hLA).1 hp0L hp3L hpne
      let x0 := p0 0 + t * p0 1
      let x3 := p3 0 + t * p3 1
      let m := (p3 1 - p0 1) / (x3 - x0)
      let c := p0 1 - m * x0
      refine ⟨(m, c), fun p => ?_⟩
      rw [← hLeq]
      exact shear_line_iff_graph t hxne p
    choose fL hfL using hline_graph
    let toG : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L => if h : L ∈ A then fL L h else (0, 0)
    have htoG_inj : Set.InjOn toG (A : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have h1 : L1 ∈ A := hL1
      have h2 : L2 ∈ A := hL2
      have hfeq : fL L1 h1 = fL L2 h2 := by
        change toG L1 = toG L2 at heq
        dsimp only [toG] at heq
        rwa [dif_pos h1, dif_pos h2] at heq
      ext p
      rw [hfL L1 h1 p, hfL L2 h2 p, hfeq]
    let G := A.image toG
    have hGcard : G.card = A.card := Finset.card_image_of_injOn htoG_inj
    have hG_one : ∀ l ∈ G,
        (S0.filter (inc l)).card = 1 ∧ (S1.filter (inc l)).card = 1 ∧
        (S2.filter (inc l)).card = 1 ∧ (S3.filter (inc l)).card = 1 := by
      intro l hl
      obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hl
      have hiff : ∀ p : ℝ², p ∈ L ↔ inc (toG L) (σ p) := by
        dsimp only [toG]; rw [dif_pos hLA]; exact hfL L hLA
      have hfilt : ∀ W : Finset ℝ²,
          ((W.image σ).filter (inc (toG L))).card = (W.filter (fun p => p ∈ L)).card := by
        intro W
        have heq : (W.image σ).filter (inc (toG L)) = (W.filter (fun p => p ∈ L)).image σ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨p, hpW, rfl⟩, hinc⟩; exact ⟨p, ⟨hpW, (hiff p).mpr hinc⟩, rfl⟩
          · rintro ⟨p, ⟨hpW, hpL⟩, rfl⟩; exact ⟨⟨p, hpW, rfl⟩, (hiff p).mp hpL⟩
        rw [heq, Finset.card_image_of_injective _ (shear_injective t)]
      obtain ⟨e0, e1, e2, e3⟩ := hA_one L hLA
      exact ⟨by rw [hfilt V0]; exact e0, by rw [hfilt V1]; exact e1,
        by rw [hfilt V2]; exact e2, by rw [hfilt V3]; exact e3⟩
    exact ⟨S0, S1, S2, S3, G, hScard, hGcard, hS0, hS1, hS2, hS3, hS5, hG_one⟩
  by_cases hbig : 1 / 16 < ε
  · refine ⟨1, fun V A hV1 hnc t a b d hab hbd hA => ?_⟩
    obtain ⟨S0, S1, S2, S3, G, hScard, hGcard, hS0, hS1, hS2, hS3, _, hG_one⟩ :=
      build_shear V A hnc t a b d hab hbd hA
    have d01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun q h0 h1 => by
      have := hS0 q h0; have := hS1 q h1; linarith
    have d02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun q h0 h2 => by
      have := hS0 q h0; have := hS2 q h2; linarith
    have d03 : Disjoint S0 S3 := Finset.disjoint_left.mpr fun q h0 h3 => by
      have := hS0 q h0; have := hS3 q h3; linarith
    have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun q h1 h2 => by
      have := hS1 q h1; have := hS2 q h2; linarith
    have d13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun q h1 h3 => by
      have := hS1 q h1; have := hS3 q h3; linarith
    have d23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun q h2 h3 => by
      have := hS2 q h2; have := hS3 q h3; linarith
    have h01 := affine_graph_pair_packing (fun x hx y hy => ne_of_lt (by have := hS0 x hx; have := hS1 y hy; linarith))
      (fun l hl => ⟨(hG_one l hl).1, (hG_one l hl).2.1⟩)
    have h02 := affine_graph_pair_packing (fun x hx y hy => ne_of_lt (by have := hS0 x hx; have := hS2 y hy; linarith))
      (fun l hl => ⟨(hG_one l hl).1, (hG_one l hl).2.2.1⟩)
    have h03 := affine_graph_pair_packing (fun x hx y hy => ne_of_lt (by have := hS0 x hx; have := hS3 y hy; linarith))
      (fun l hl => ⟨(hG_one l hl).1, (hG_one l hl).2.2.2⟩)
    have h12 := affine_graph_pair_packing (fun x hx y hy => ne_of_lt (by have := hS1 x hx; have := hS2 y hy; linarith))
      (fun l hl => ⟨(hG_one l hl).2.1, (hG_one l hl).2.2.1⟩)
    have h13 := affine_graph_pair_packing (fun x hx y hy => ne_of_lt (by have := hS1 x hx; have := hS3 y hy; linarith))
      (fun l hl => ⟨(hG_one l hl).2.1, (hG_one l hl).2.2.2⟩)
    have h23 := affine_graph_pair_packing (fun x hx y hy => ne_of_lt (by have := hS2 x hx; have := hS3 y hy; linarith))
      (fun l hl => ⟨(hG_one l hl).2.2.1, (hG_one l hl).2.2.2⟩)
    have h16 := sixteen_mul_G_le_sq h01 h02 h03 h12 h13 h23
    have hsum_eq : S0.card + S1.card + S2.card + S3.card = (S0 ∪ S1 ∪ S2 ∪ S3).card := by
      have d01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
      have d012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
      rw [Finset.card_union_of_disjoint d012_3, Finset.card_union_of_disjoint d01_2,
        Finset.card_union_of_disjoint d01]
    have h16V : 16 * A.card ≤ V.card ^ 2 := by
      rw [← hGcard]
      calc 16 * G.card ≤ (S0.card + S1.card + S2.card + S3.card) ^ 2 := h16
        _ = (S0 ∪ S1 ∪ S2 ∪ S3).card ^ 2 := by rw [hsum_eq]
        _ ≤ V.card ^ 2 := Nat.pow_le_pow_left hScard 2
    have h16R : (16 : ℝ) * (A.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h16V
    have hVsq : (0 : ℝ) < (V.card : ℝ) ^ 2 := by
      have hVp : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 0 < V.card)
      positivity
    have hlt : (1 / 16 : ℝ) * (V.card : ℝ) ^ 2 < ε * (V.card : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hbig hVsq
    linarith
  · have hε16 : ε ≤ 1 / 16 := not_lt.mp hbig
    obtain ⟨N, hcore⟩ := h2 ε hε hε16
    obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / (2 * ε ^ 2))
    refine ⟨max M 1, fun V A hVcard hnc t a b d hab hbd hA => ?_⟩
    by_contra hnotlt
    have hAge : ε * (V.card : ℝ) ^ 2 ≤ (A.card : ℝ) := not_lt.mp hnotlt
    have hMle : M ≤ V.card := (le_max_left M 1).trans hVcard
    have hV1 : 1 ≤ V.card := (le_max_right M 1).trans hVcard
    obtain ⟨S0, S1, S2, S3, G, hScard, hGcard, hS0, hS1, hS2, hS3, hS5, hG_one⟩ :=
      build_shear V A hnc t a b d hab hbd hA
    let S := S0 ∪ S1 ∪ S2 ∪ S3
    have d01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun q h0 h1 => by
      have := hS0 q h0; have := hS1 q h1; linarith
    have d02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun q h0 h2 => by
      have := hS0 q h0; have := hS2 q h2; linarith
    have d03 : Disjoint S0 S3 := Finset.disjoint_left.mpr fun q h0 h3 => by
      have := hS0 q h0; have := hS3 q h3; linarith
    have d12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun q h1 h2 => by
      have := hS1 q h1; have := hS2 q h2; linarith
    have d13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun q h1 h3 => by
      have := hS1 q h1; have := hS3 q h3; linarith
    have d23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun q h2 h3 => by
      have := hS2 q h2; have := hS3 q h3; linarith
    have hG_ge_V : ε * (V.card : ℝ) ^ 2 ≤ (G.card : ℝ) := by rw [hGcard]; exact hAge
    have hS_le_V : (S.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hScard
    have hG_ge_S : ε * (S.card : ℝ) ^ 2 ≤ (G.card : ℝ) := by
      have hsq : (S.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by
        have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact (mul_le_mul_of_nonneg_left hsq (le_of_lt hε)).trans hG_ge_V
    have hS_ge_V : ε * (V.card : ℝ) ≤ (S.card : ℝ) := by
      have h01 := affine_graph_pair_packing
        (fun x hx y hy => ne_of_lt (by have := hS0 x hx; have := hS1 y hy; linarith))
        (fun l hl => ⟨(hG_one l hl).1, (hG_one l hl).2.1⟩)
      have hS0le : S0.card ≤ S.card :=
        Finset.card_le_card (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
      have hS1le : S1.card ≤ V.card :=
        (Finset.card_le_card (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))).trans hScard
      have hG_le : G.card ≤ S.card * V.card := h01.trans (Nat.mul_le_mul hS0le hS1le)
      have hG_leR : (G.card : ℝ) ≤ (S.card : ℝ) * (V.card : ℝ) := by exact_mod_cast hG_le
      have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 0 < V.card)
      have hmul : (ε * (V.card : ℝ)) * (V.card : ℝ) ≤ (S.card : ℝ) * (V.card : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul hVpos
    obtain ⟨P0, P1, P2, P3, G', hP0S, hP1S, hP2S, hP3S, _, hG'card, hG'_one, hPdeg⟩ :=
      h1 ε hε S0 S1 S2 S3 G d01 d02 d03 d12 d13 d23 hG_one hG_ge_S
    let P := P0 ∪ P1 ∪ P2 ∪ P3
    have hP0 : ∀ q ∈ P0, q.1 < a := fun q hq => hS0 q (hP0S hq)
    have hP1 : ∀ q ∈ P1, a < q.1 ∧ q.1 < b := fun q hq => hS1 q (hP1S hq)
    have hP2 : ∀ q ∈ P2, b < q.1 ∧ q.1 < d := fun q hq => hS2 q (hP2S hq)
    have hP3 : ∀ q ∈ P3, d < q.1 := fun q hq => hS3 q (hP3S hq)
    have hPS : P ⊆ S :=
      Finset.union_subset
        (Finset.union_subset
          (Finset.union_subset
            (hP0S.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
            (hP1S.trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))))
          (hP2S.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
        (hP3S.trans Finset.subset_union_right)
    have hP_le_S : P.card ≤ S.card := Finset.card_le_card hPS
    have hP_le_SR : (P.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hP_le_S
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by
      have hVp : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 0 < V.card)
      have : 0 < ε * (V.card : ℝ) := mul_pos hε hVp
      linarith
    have hP0_ge_S : (ε / 2) * (S.card : ℝ) ≤ (P0.card : ℝ) := by
      have hp := affine_graph_pair_packing
        (fun x hx y hy => ne_of_lt (by have := hP0 x hx; have := hP1 y hy; linarith))
        (fun l hl => ⟨(hG'_one l hl).1, (hG'_one l hl).2.1⟩)
      have h1le : P1.card ≤ S.card :=
        (Finset.card_le_card (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))).trans hP_le_S
      have hleR : (G'.card : ℝ) ≤ (P0.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast (hp.trans (Nat.mul_le_mul_left P0.card h1le))
      have hmul : ((ε / 2) * (S.card : ℝ)) * (S.card : ℝ) ≤ (P0.card : ℝ) * (S.card : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hP1_ge_S : (ε / 2) * (S.card : ℝ) ≤ (P1.card : ℝ) := by
      have hp := affine_graph_pair_packing
        (fun x hx y hy => ne_of_lt (by have := hP1 x hx; have := hP2 y hy; linarith))
        (fun l hl => ⟨(hG'_one l hl).2.1, (hG'_one l hl).2.2.1⟩)
      have h2le : P2.card ≤ S.card :=
        (Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)).trans hP_le_S
      have hleR : (G'.card : ℝ) ≤ (P1.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast (hp.trans (Nat.mul_le_mul_left P1.card h2le))
      have hmul : ((ε / 2) * (S.card : ℝ)) * (S.card : ℝ) ≤ (P1.card : ℝ) * (S.card : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hP2_ge_S : (ε / 2) * (S.card : ℝ) ≤ (P2.card : ℝ) := by
      have hp := affine_graph_pair_packing
        (fun x hx y hy => ne_of_lt (by have := hP2 x hx; have := hP3 y hy; linarith))
        (fun l hl => ⟨(hG'_one l hl).2.2.1, (hG'_one l hl).2.2.2⟩)
      have h3le : P3.card ≤ S.card :=
        (Finset.card_le_card Finset.subset_union_right).trans hP_le_S
      have hleR : (G'.card : ℝ) ≤ (P2.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast (hp.trans (Nat.mul_le_mul_left P2.card h3le))
      have hmul : ((ε / 2) * (S.card : ℝ)) * (S.card : ℝ) ≤ (P2.card : ℝ) * (S.card : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hP3_ge_S : (ε / 2) * (S.card : ℝ) ≤ (P3.card : ℝ) := by
      have hp := affine_graph_pair_packing
        (fun x hx y hy => ne_of_gt (by have := hP0 y hy; have := hP3 x hx; linarith))
        (fun l hl => ⟨(hG'_one l hl).2.2.2, (hG'_one l hl).1⟩)
      have h0le : P0.card ≤ S.card :=
        (Finset.card_le_card (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))).trans hP_le_S
      have hleR : (G'.card : ℝ) ≤ (P3.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast (hp.trans (Nat.mul_le_mul_left P3.card h0le))
      have hmul : ((ε / 2) * (S.card : ℝ)) * (S.card : ℝ) ≤ (P3.card : ℝ) * (S.card : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hPcard_eq : P.card = P0.card + P1.card + P2.card + P3.card := by
      have dp01 : Disjoint P0 P1 := d01.mono hP0S hP1S
      have dp02 : Disjoint P0 P2 := d02.mono hP0S hP2S
      have dp03 : Disjoint P0 P3 := d03.mono hP0S hP3S
      have dp12 : Disjoint P1 P2 := d12.mono hP1S hP2S
      have dp13 : Disjoint P1 P3 := d13.mono hP1S hP3S
      have dp23 : Disjoint P2 P3 := d23.mono hP2S hP3S
      have dp01_2 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_union_left.mpr ⟨dp02, dp12⟩
      have dp012_3 : Disjoint (P0 ∪ P1 ∪ P2) P3 :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dp03, dp13⟩, dp23⟩
      dsimp only [P]
      rw [Finset.card_union_of_disjoint dp012_3, Finset.card_union_of_disjoint dp01_2,
        Finset.card_union_of_disjoint dp01]
    have hP_ge_N : N ≤ P.card := by
      have hP_ge_S : 2 * ε * (S.card : ℝ) ≤ (P.card : ℝ) := by
        have hcast : (P.card : ℝ) = (P0.card : ℝ) + P1.card + P2.card + P3.card := by
          exact_mod_cast hPcard_eq
        linarith
      have hP_ge_V : 2 * ε ^ 2 * (V.card : ℝ) ≤ (P.card : ℝ) := by
        have hmul : 2 * ε * (ε * (V.card : ℝ)) ≤ 2 * ε * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS_ge_V (by positivity)
        have hrew : 2 * ε * (ε * (V.card : ℝ)) = 2 * ε ^ 2 * (V.card : ℝ) := by ring
        linarith
      have hden : (0 : ℝ) < 2 * ε ^ 2 := by positivity
      have hVgt : (N : ℝ) / (2 * ε ^ 2) < (V.card : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hMle)
      have hNlt : (N : ℝ) < (V.card : ℝ) * (2 * ε ^ 2) := (div_lt_iff₀ hden).mp hVgt
      have hNltP : (N : ℝ) < (P.card : ℝ) := by linarith
      exact_mod_cast le_of_lt hNltP
    have hP5 : ∀ l : ℝ × ℝ, (P.filter (inc l)).card ≤ 4 := fun l =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hPS)).trans (hS5 l)
    have hε2 : 0 ≤ ε / 2 := by linarith
    have hscale : (ε / 2) * (P.card : ℝ) ≤ (ε / 2) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hP_le_SR hε2
    have hG'_lt := hcore P0 P1 P2 P3 G' a b d hP_ge_N hab hbd hP0 hP1 hP2 hP3 hP5
      (hscale.trans hP0_ge_S) (hscale.trans hP1_ge_S) (hscale.trans hP2_ge_S) (hscale.trans hP3_ge_S)
      hG'_one (fun q hq => hscale.trans (hPdeg q hq))
    have hsq_le : (P.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul_le : (ε / 2) * (P.card : ℝ) ^ 2 ≤ (ε / 2) * (S.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le hε2
    linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R1
