import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1
import Mathlib

/-!
# Sharp Four-Part Density Cap and Unimodular Generic Position (`Erdos101.R1.H1.R2.H2.R3.H4.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1.H2` into three unconditional geometric and
algebraic lemmas (`H1`, `H2`, `H3`) and a normalized algebraic-curve capture core (`H4`):

1. `H1` (sharp four-part Turán cap): any four-partite rainbow family `B` of four-point lines across
   pairwise disjoint subsets `W0, W1, W2, W3 ⊆ S` satisfies `16 * |B| ≤ |S|^2`, discharging all
   densities `η > 1 / 16`.
2. `H2` (unimodular generic-position shear): for any finite planar set `S`, there exist `t, s ∈ ℝ`
   whose unimodular double shear `(x, y) ↦ (x + t*y, s*(x + t*y) + y)` makes all points of `S`
   have pairwise distinct first coordinates and pairwise distinct second coordinates.
3. `H3` (unimodular polynomial pullback): pulling back a nonzero bivariate polynomial `F` of total
   degree at most `d` along the unimodular double shear preserves nonzeroness and total degree.
4. `H4` (sharp-density, axis-generic curve capture): the target statement restricted to `η ≤ 1 / 16`
   and finite planar sets `S` in strictly axis-generic position (`p 0 ≠ q 0 ∧ p 1 ≠ q 1`).

Because the double shear is an affine equivalence of `ℝ²`, `main` transports all incidence,
collinearity, Melchior, apex-bijection, and cherry-energy hypotheses with zero loss of density.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Sharp four-part Turán cap: a rainbow four-point line family on four disjoint parts of `S` has
size at most `|S|^2 / 16`. -/
def H1 : Prop :=
  ∀ (S W0 W1 W2 W3 : Finset ℝ²),
    W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
    Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (W0.filter (fun p => p ∈ L)).card = 1 ∧
        (W1.filter (fun p => p ∈ L)).card = 1 ∧
        (W2.filter (fun p => p ∈ L)).card = 1 ∧
        (W3.filter (fun p => p ∈ L)).card = 1) →
      16 * B.card ≤ S.card ^ 2

/-- Unimodular generic position: any finite subset of `ℝ²` can be sent by a double shear to a set
with pairwise distinct first coordinates and pairwise distinct second coordinates. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², ∃ t s : ℝ,
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p 0 + t * p 1 ≠ q 0 + t * q 1 ∧
      s * (p 0 + t * p 1) + p 1 ≠ s * (q 0 + t * q 1) + q 1

/-- Unimodular polynomial pullback: precomposition of a bivariate polynomial with a unimodular double
shear preserves nonzeroness and total degree. -/
def H3 : Prop :=
  ∀ (t s : ℝ) (d : ℕ) (F : MvPolynomial (Fin 2) ℝ),
    F ≠ 0 → F.totalDegree ≤ d →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
      ∀ p : ℝ², eval (fun i => p i) G =
        eval (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else s * (p 0 + t * p 1) + p 1) F

/-- Curve capture under the sharp density bound `η ≤ 1 / 16` and strict axis-generic position. -/
def H4 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3) →
        (∃ r₀ ∈ W3,
          η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card ∧
          (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card ∧
          (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card) →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

lemma mem_map_line_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) (L : AffineSubspace ℝ ℝ²) (p : ℝ²) :
    e p ∈ L.map e.toAffineMap ↔ p ∈ L := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    exact e.injective hqp ▸ hq
  · intro hp
    exact ⟨p, hp, rfl⟩

lemma map_line_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (AffineSubspace.map e.toAffineMap) := by
  intro L1 L2 h
  ext p
  rw [← mem_map_line_iff e L1 p, ← mem_map_line_iff e L2 p, h]

lemma collinear_image_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) (A : Set ℝ²) :
    Collinear ℝ (e '' A) ↔ Collinear ℝ A := by
  rw [collinear_iff_finrank_le_one, collinear_iff_finrank_le_one]
  have hv : vectorSpan ℝ (e '' A) = (vectorSpan ℝ A).map e.linear.toLinearMap := by
    change vectorSpan ℝ (e.toAffineMap '' A) = (vectorSpan ℝ A).map e.toAffineMap.linear
    exact (AffineMap.map_vectorSpan (f := e.toAffineMap) (s := A)).symm
  rw [hv, LinearEquiv.finrank_map_eq]

lemma nonCollinearFor_image (e : ℝ² ≃ᵃ[ℝ] ℝ²) {n : ℕ} {S : Set ℝ²}
    (hS : NonCollinearFor n S) : NonCollinearFor n (e '' S) := by
  intro A hA hFin hCard hCol
  let B : Set ℝ² := e.symm '' A
  have hBS : B ⊆ S := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hA hy
    rwa [← hzy, e.symm_apply_apply]
  have hBFin : B.Finite := hFin.image _
  have hBCard : B.ncard = n := by
    rw [Set.ncard_image_of_injective _ e.symm.injective, hCard]
  have hImageB : e '' B = A := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  exact hS B hBS hBFin hBCard ((collinear_image_iff e B).mp (hImageB.symm ▸ hCol))

lemma linesWithPointsFor_image (e : ℝ² ≃ᵃ[ℝ] ℝ²) (k : ℕ) (S : Set ℝ²) :
    linesWithPointsFor k (e '' S) = (AffineSubspace.map e.toAffineMap) '' linesWithPointsFor k S := by
  ext L'
  constructor
  · rintro ⟨⟨p', hp', q', hq', hpq', rfl⟩, hcard⟩
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨q, hq, rfl⟩ := hq'
    have hpq : p ≠ q := fun h => hpq' (congrArg e h)
    refine ⟨affineSpan ℝ ({p, q} : Set ℝ²), ⟨⟨p, hp, q, hq, hpq, rfl⟩, ?_⟩, ?_⟩
    · have hmap : (affineSpan ℝ ({p, q} : Set ℝ²)).map e.toAffineMap =
          affineSpan ℝ ({e p, e q} : Set ℝ²) := by
        rw [AffineSubspace.map_span]
        simp [Set.image_pair]
      have hinter : ((affineSpan ℝ ({e p, e q} : Set ℝ²) : Set ℝ²) ∩ (e '' S)) =
          e '' ((affineSpan ℝ ({p, q} : Set ℝ²) : Set ℝ²) ∩ S) := by
        rw [← hmap, AffineSubspace.coe_map]
        change (e '' (affineSpan ℝ ({p, q} : Set ℝ²) : Set ℝ²)) ∩ (e '' S) = _
        rw [← Set.image_inter e.injective]
      rw [hinter, Set.ncard_image_of_injective _ e.injective] at hcard
      exact hcard
    · rw [AffineSubspace.map_span]
      simp [Set.image_pair]
  · rintro ⟨L, ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩, rfl⟩
    have hmap : (affineSpan ℝ ({p, q} : Set ℝ²)).map e.toAffineMap =
        affineSpan ℝ ({e p, e q} : Set ℝ²) := by
      rw [AffineSubspace.map_span]
      simp [Set.image_pair]
    refine ⟨⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩, fun h => hpq (e.injective h), hmap.symm⟩, ?_⟩
    have hinter : (((affineSpan ℝ ({p, q} : Set ℝ²)).map e.toAffineMap : Set ℝ²) ∩ (e '' S)) =
        e '' ((affineSpan ℝ ({p, q} : Set ℝ²) : Set ℝ²) ∩ S) := by
      rw [AffineSubspace.coe_map]
      change (e '' (affineSpan ℝ ({p, q} : Set ℝ²) : Set ℝ²)) ∩ (e '' S) = _
      rw [← Set.image_inter e.injective]
    rw [hinter, Set.ncard_image_of_injective _ e.injective]
    exact hcard

lemma filter_image_mem_map_card (e : ℝ² ≃ᵃ[ℝ] ℝ²) (W : Finset ℝ²)
    (L : AffineSubspace ℝ ℝ²) :
    ((W.image e).filter (fun p => p ∈ L.map e.toAffineMap)).card =
      (W.filter (fun p => p ∈ L)).card := by
  have h : (W.image e).filter (fun p => p ∈ L.map e.toAffineMap) =
      (W.filter (fun p => p ∈ L)).image e := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hqL⟩
      exact ⟨p, ⟨hp, (mem_map_line_iff e L p).mp hqL⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpL⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (mem_map_line_iff e L p).mpr hpL⟩
  rw [h, Finset.card_image_of_injective _ e.injective]

lemma filter_B_image_card (e : ℝ² ≃ᵃ[ℝ] ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (p : ℝ²) :
    ((B.image (AffineSubspace.map e.toAffineMap)).filter (fun L => e p ∈ L)).card =
      (B.filter (fun L => p ∈ L)).card := by
  have h : (B.image (AffineSubspace.map e.toAffineMap)).filter (fun L => e p ∈ L) =
      (B.filter (fun L => p ∈ L)).image (AffineSubspace.map e.toAffineMap) := by
    ext L'
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨L, hL, rfl⟩, hpL⟩
      exact ⟨L, ⟨hL, (mem_map_line_iff e L p).mp hpL⟩, rfl⟩
    · rintro ⟨L, ⟨hL, hpL⟩, rfl⟩
      exact ⟨⟨L, hL, rfl⟩, (mem_map_line_iff e L p).mpr hpL⟩
  rw [h, Finset.card_image_of_injective _ (map_line_injective e)]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1.H2 := by
  intro h1 h2 h3 h4 η hη
  by_cases hηle : η ≤ 1 / 16
  · obtain ⟨d, c, hc, N, hN⟩ := h4 η hη hηle
    refine ⟨d, c, hc, N, ?_⟩
    intro S W0 W1 W2 W3 hScard hW0 hW1 hW2 hW3 d01 d02 d03 d12 d13 d23 hNC hMelch
      c0 c1 c2 c3 B hBcard hBr hdeg hsat hapex hch1 hch2
    obtain ⟨t, s, hts⟩ := h2 S
    let f : ℝ² →ₗ[ℝ] ℝ² :=
      { toFun := fun p => WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then p 0 + t * p 1 else s * (p 0 + t * p 1) + p 1)
        map_add' := fun p q => by
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun r p => by
          ext i
          fin_cases i <;> simp <;> ring }
    let g : ℝ² →ₗ[ℝ] ℝ² :=
      { toFun := fun q => WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then q 0 - t * (q 1 - s * q 0) else q 1 - s * q 0)
        map_add' := fun p q => by
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := fun r p => by
          ext i
          fin_cases i <;> simp <;> ring }
    let e : ℝ² ≃ᵃ[ℝ] ℝ² :=
      (LinearEquiv.ofLinearMap f g
        (by ext p i; fin_cases i <;> simp [f, g])
        (by ext p i; fin_cases i <;> simp [f, g])).toAffineEquiv
    have he0 : ∀ p : ℝ², (e p) 0 = p 0 + t * p 1 := fun p => by simp [e, f]
    have he1 : ∀ p : ℝ², (e p) 1 = s * (p 0 + t * p 1) + p 1 := fun p => by simp [e, f]
    have he_fun : ∀ p : ℝ², (fun i : Fin 2 => (e p) i) =
        (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else s * (p 0 + t * p 1) + p 1) := by
      intro p; ext i; simp [e, f]
    let S' := S.image e
    let W0' := W0.image e
    let W1' := W1.image e
    let W2' := W2.image e
    let W3' := W3.image e
    let B' := B.image (AffineSubspace.map e.toAffineMap)
    have hS'card : S'.card = S.card := Finset.card_image_of_injective S e.injective
    have hW0'card : W0'.card = W0.card := Finset.card_image_of_injective W0 e.injective
    have hW1'card : W1'.card = W1.card := Finset.card_image_of_injective W1 e.injective
    have hW2'card : W2'.card = W2.card := Finset.card_image_of_injective W2 e.injective
    have hW3'card : W3'.card = W3.card := Finset.card_image_of_injective W3 e.injective
    have hB'card : B'.card = B.card := Finset.card_image_of_injective B (map_line_injective e)
    have hS'coe : (S' : Set ℝ²) = e '' (S : Set ℝ²) := by simp [S']
    have hdisj : ∀ {A C : Finset ℝ²}, Disjoint A C → Disjoint (A.image e) (C.image e) := by
      intro A C hAC
      refine Finset.disjoint_left.mpr fun x hxA hxC => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hxC
      exact Finset.disjoint_left.mp hAC ha (e.injective hba ▸ hb)
    have hNC' : NonCollinearFor 5 (S' : Set ℝ²) := by
      rw [hS'coe]
      exact nonCollinearFor_image e hNC
    have hgen' : ∀ p' ∈ S', ∀ q' ∈ S', p' ≠ q' → p' 0 ≠ q' 0 ∧ p' 1 ≠ q' 1 := by
      intro p' hp' q' hq' hpq'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
      have hpq : p ≠ q := fun h => hpq' (congrArg e h)
      rw [he0, he0, he1, he1]
      exact hts p hp q hq hpq
    have hMelch' : 5 ≤ S'.card →
        (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (S' : Set ℝ²)).ncard := by
      intro h5
      rw [hS'coe, linesWithPointsFor_image e 4, linesWithPointsFor_image e 2,
        Set.ncard_image_of_injective _ (map_line_injective e),
        Set.ncard_image_of_injective _ (map_line_injective e)]
      exact hMelch (hS'card ▸ h5)
    have hBr' : ∀ L' ∈ B', L' ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
        (W0'.filter (fun p => p ∈ L')).card = 1 ∧
        (W1'.filter (fun p => p ∈ L')).card = 1 ∧
        (W2'.filter (fun p => p ∈ L')).card = 1 ∧
        (W3'.filter (fun p => p ∈ L')).card = 1 := by
      intro L' hL'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
      obtain ⟨hL4, hw0, hw1, hw2, hw3⟩ := hBr L hL
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hS'coe, linesWithPointsFor_image e 4]
        exact ⟨L, hL4, rfl⟩
      · rw [filter_image_mem_map_card]; exact hw0
      · rw [filter_image_mem_map_card]; exact hw1
      · rw [filter_image_mem_map_card]; exact hw2
      · rw [filter_image_mem_map_card]; exact hw3
    have hU : W0' ∪ W1' ∪ W2' ∪ W3' = (W0 ∪ W1 ∪ W2 ∪ W3).image e := by
      simp [W0', W1', W2', W3', Finset.image_union]
    have hdeg' : ∀ p' ∈ W0' ∪ W1' ∪ W2' ∪ W3',
        η * S'.card ≤ (B'.filter (fun L => p' ∈ L)).card := by
      intro p' hp'
      rw [hU] at hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
      rw [hS'card, filter_B_image_card]
      exact hdeg p hp
    have hsat' : ∀ L' ∈ B', ∀ x' ∈ S', x' ∈ L' → x' ∈ W0' ∪ W1' ∪ W2' ∪ W3' := by
      intro L' hL' x' hx' hxL'
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      rw [hU]
      exact Finset.mem_image_of_mem e (hsat L hL x hx ((mem_map_line_iff e L x).mp hxL'))
    have hapex' : ∃ r₀' ∈ W3',
        η * S'.card ≤ (B'.filter (fun L => r₀' ∈ L)).card ∧
        (W0'.filter (fun p => ∃ L ∈ B', r₀' ∈ L ∧ p ∈ L)).card =
          (B'.filter (fun L => r₀' ∈ L)).card ∧
        (W1'.filter (fun q => ∃ L ∈ B', r₀' ∈ L ∧ q ∈ L)).card =
          (B'.filter (fun L => r₀' ∈ L)).card := by
      obtain ⟨r₀, hr₀, hrdeg, hr0, hr1⟩ := hapex
      refine ⟨e r₀, Finset.mem_image_of_mem e hr₀, ?_, ?_, ?_⟩
      · rw [hS'card, filter_B_image_card]; exact hrdeg
      · rw [filter_B_image_card]
        have hshadow : W0'.filter (fun p' => ∃ L' ∈ B', e r₀ ∈ L' ∧ p' ∈ L') =
            (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).image e := by
          ext p'
          simp only [W0', B', Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨p, hp, rfl⟩, ⟨L', ⟨L, hL, rfl⟩, hrL, hpL⟩⟩
            exact ⟨p, ⟨hp, L, hL, (mem_map_line_iff e L r₀).mp hrL, (mem_map_line_iff e L p).mp hpL⟩, rfl⟩
          · rintro ⟨p, ⟨hp, L, hL, hrL, hpL⟩, rfl⟩
            exact ⟨⟨p, hp, rfl⟩, L.map e.toAffineMap, ⟨L, hL, rfl⟩,
              (mem_map_line_iff e L r₀).mpr hrL, (mem_map_line_iff e L p).mpr hpL⟩
        rw [hshadow, Finset.card_image_of_injective _ e.injective]
        exact hr0
      · rw [filter_B_image_card]
        have hshadow : W1'.filter (fun q' => ∃ L' ∈ B', e r₀ ∈ L' ∧ q' ∈ L') =
            (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).image e := by
          ext q'
          simp only [W1', B', Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨q, hq, rfl⟩, ⟨L', ⟨L, hL, rfl⟩, hrL, hqL⟩⟩
            exact ⟨q, ⟨hq, L, hL, (mem_map_line_iff e L r₀).mp hrL, (mem_map_line_iff e L q).mp hqL⟩, rfl⟩
          · rintro ⟨q, ⟨hq, L, hL, hrL, hqL⟩, rfl⟩
            exact ⟨⟨q, hq, rfl⟩, L.map e.toAffineMap, ⟨L, hL, rfl⟩,
              (mem_map_line_iff e L r₀).mpr hrL, (mem_map_line_iff e L q).mpr hqL⟩
        rw [hshadow, Finset.card_image_of_injective _ e.injective]
        exact hr1
    have hch1' : η ^ 2 * (S'.card : ℝ) ^ 3 ≤
        ∑ p' ∈ W1', ((B'.filter (fun L => p' ∈ L)).card : ℝ) ^ 2 := by
      rw [hS'card, Finset.sum_image (fun a _ b _ h => e.injective h)]
      simpa only [B', filter_B_image_card] using hch1
    have hch2' : η ^ 2 * (S'.card : ℝ) ^ 3 ≤
        ∑ q' ∈ W2', ((B'.filter (fun L => q' ∈ L)).card : ℝ) ^ 2 := by
      rw [hS'card, Finset.sum_image (fun a _ b _ h => e.injective h)]
      simpa only [B', filter_B_image_card] using hch2
    obtain ⟨F, hFne, hFdeg, hFcard⟩ := hN S' W0' W1' W2' W3'
      (hS'card.symm ▸ hScard)
      (Finset.image_subset_image hW0) (Finset.image_subset_image hW1)
      (Finset.image_subset_image hW2) (Finset.image_subset_image hW3)
      (hdisj d01) (hdisj d02) (hdisj d03) (hdisj d12) (hdisj d13) (hdisj d23)
      hNC' hgen' hMelch'
      (by rw [hS'card, hW0'card]; exact c0)
      (by rw [hS'card, hW1'card]; exact c1)
      (by rw [hS'card, hW2'card]; exact c2)
      (by rw [hS'card, hW3'card]; exact c3)
      B' (by rw [hS'card, hB'card]; exact hBcard)
      hBr' hdeg' hsat' hapex' hch1' hch2'
    obtain ⟨G, hGne, hGdeg, hGeval⟩ := h3 t s d F hFne hFdeg
    refine ⟨G, hGne, hGdeg, ?_⟩
    have hzero : W0'.filter (fun q => eval (fun i => q i) F = 0) =
        (W0.filter (fun p => eval (fun i => p i) G = 0)).image e := by
      ext q
      simp only [W0', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hFp⟩
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        rw [hGeval p, ← he_fun p]
        exact hFp
      · rintro ⟨p, ⟨hp, hGp⟩, rfl⟩
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        rw [hGeval p, ← he_fun p] at hGp
        exact hGp
    rw [hS'card, hzero, Finset.card_image_of_injective _ e.injective] at hFcard
    exact hFcard
  · have hηgt : 1 / 16 < η := lt_of_not_ge hηle
    refine ⟨0, 1, by positivity, 1, ?_⟩
    intro S W0 W1 W2 W3 hScard hW0 hW1 hW2 hW3 d01 d02 d03 d12 d13 d23 _ _ _ _ _ _ B hBcard hBr
      _ _ _ _ _
    have hcap : (16 : ℝ) * (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      exact_mod_cast h1 S W0 W1 W2 W3 hW0 hW1 hW2 hW3 d01 d02 d03 d12 d13 d23 B hBr
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    nlinarith [sq_pos_of_pos hSpos]

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1
