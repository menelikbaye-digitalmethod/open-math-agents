import FormalConjectures.ErdosProblems.«101»

/-!
# Projective line-at-infinity and four-direction parallel pencils reduction for four-point lines

This reduction of Erdős Problem 101 applies the planar projective involution
`π(x, y) = (1 / x, y / x)` sending the vertical line `{x = 0}` to the line at infinity `L_∞`.
It is independent of algebraic curves, tripartite Ruzsa-Szemerédi graphs, anchor-generated
configurations, 4-partite rainbow partitions, focal-triangle three-webs, and point-line duality.

Unconditionally, on the complement `{p : ℝ² | p 0 ≠ 0}` of the line `{x = 0}`:
1. `π` is an involution (`π (π p) = p`), hence injective on `{p | p 0 ≠ 0}`.
2. For any three points `p, q, r` with nonzero first coordinate, the oriented area determinant
   scales by `-1 / (p 0 * q 0 * r 0)`, so `π` preserves and reflects collinearity of triples
   and arbitrary subsets.
3. Consequently, `π` preserves `NonCollinearFor 5` and maps four-point lines disjoint from
   `{x = 0}` injectively into four-point lines of the image.
4. Any four-point line `L ≠ {x = 0}` passing through a boundary point `a = (0, m)` on `{x = 0}`
   has a unique slope `c : ℝ` such that its other three points map under `π` into the parallel
   line `{q : ℝ² | q 1 = m * q 0 + c}` of exact slope `m`, with distinct lines through `(0, m)`
   mapping to distinct intercepts `c`.
5. At most `4 * |S|` four-point lines of `S` meet four fixed points on `{x = 0}`.

The first hypothesis `H1` normalizes any dense four-point-line configuration by an invertible
affine equivalence so that one rich four-point line lies on `{x = 0}` with linear pencil
degree at all four of its points. Sending `{x = 0}` to infinity via `π` unconditionally reduces
Erdős Problem 101 to `H2`: no sufficiently large `NonCollinearFor 5` point set `U` supporting
four distinct slopes `m k` each having `η |U|` parallel 3-point lines can still have `η |U|²`
four-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R7

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Rich four-point line normalization onto `{x = 0}`: from any sufficiently large
`NonCollinearFor 5` point set `S` with at least `δ |S|²` four-point lines, there exist an
invertible affine equivalence `e` and four distinct `y`-coordinates `m : Fin 4 → ℝ` such that
`S' = S.image e` satisfies `NonCollinearFor 5`, meets `{x = 0}` in the exact four points
`(0, m k)`, has at least `η |S'|` other four-point lines through each `(0, m k)`, and retains
at least `η |S'|²` four-point lines in total. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (m : Fin 4 → ℝ), Function.Injective m ∧
        NonCollinearFor 5 ((S.image e : Finset ℝ²) : Set ℝ²) ∧
        (∀ k : Fin 4, EuclideanSpace.single 1 (m k) ∈ S.image e) ∧
        (∀ p ∈ S.image e, p 0 = 0 → ∃ k : Fin 4, p = EuclideanSpace.single 1 (m k)) ∧
        (∀ k : Fin 4, ∃ A : Finset (AffineSubspace ℝ ℝ²),
          η * ((S.image e).card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, EuclideanSpace.single 1 (m k) ∈ L ∧
            L ∈ linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²) ∧
            L ≠ line[ℝ, EuclideanSpace.single 1 (m 0), EuclideanSpace.single 1 (m 1)]) ∧
        η * ((S.image e).card : ℝ) ^ 2 ≤
          (linesWithPointsFor 4 ((S.image e : Finset ℝ²) : Set ℝ²)).ncard

/-- Four-direction parallel three-point-line sparsity: no sufficiently large `NonCollinearFor 5`
point set `U ⊆ ℝ²` equipped with four distinct slopes `m : Fin 4 → ℝ`, each having at least
`η |U|` distinct parallel lines of slope `m k` containing at least 3 points of `U`, can have
`η |U|²` four-point lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ m : Fin 4 → ℝ, Function.Injective m →
        (∀ k : Fin 4, ∃ C : Finset ℝ, η * (U.card : ℝ) ≤ C.card ∧
          ∀ c ∈ C, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card) →
        ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) < η * (U.card : ℝ) ^ 2

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma single_one_apply_zero (y : ℝ) : (EuclideanSpace.single (1 : Fin 2) y : ℝ²) 0 = 0 := by
  simp

lemma single_one_apply_one (y : ℝ) : (EuclideanSpace.single (1 : Fin 2) y : ℝ²) 1 = y := by
  simp

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma collinear_triple_iff_det_zero (p q r : ℝ²) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rq, hrq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q _))
    obtain ⟨rr, hrr⟩ := hv r
      (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q (Set.mem_singleton r)))
    have hq0 : q 0 - p 0 = rq * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hq1 : q 1 - p 1 = rq * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr0 : r 0 - p 0 = rr * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr1 : r 1 - p 1 = rr * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    rw [hq0, hq1, hr0, hr1]
    ring
  · intro hdet
    by_cases hpq : p = q
    · subst hpq
      rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨r -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨q -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · by_cases hdx : q 0 - p 0 ≠ 0
        · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            ring
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            linarith
        · push Not at hdx
          have hdy : q 1 - p 1 ≠ 0 := by
            intro hdy0
            apply hpq
            apply r2_ext <;> linarith
          refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            rw [hdx]
            have hx0 : x 0 - p 0 = 0 := by
              have hmul : (q 1 - p 1) * (x 0 - p 0) = 0 := by
                rw [hdx] at hdet
                linarith
              exact (mul_eq_zero.mp hmul).resolve_left hdy
            linarith
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdy]
            ring

lemma mem_line_iff_collinear_triple {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ Collinear ℝ ({a, b, p} : Set ℝ²) := by
  constructor
  · intro hp
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
    obtain ⟨r, rfl⟩ := hp
    rw [collinear_triple_iff_det_zero, lineMap_coord, lineMap_coord]
    ring
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rb, hrb⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b _))
    obtain ⟨rp, hrp⟩ := hv p
      (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton p)))
    have hrb0 : rb ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_vadd] at hrb
      exact hab hrb.symm
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨rp / rb, ?_⟩
    rw [AffineMap.lineMap_apply, hrb, hrp, vadd_vsub, smul_smul, div_mul_cancel₀ _ hrb0]

/-- The projective involution `π(x, y) = (1 / x, y / x)` maps `{p | p 0 ≠ 0}` into itself
and satisfies `π (π p) = p`. -/
lemma projInv_involutive (p : ℝ²) (hp : p 0 ≠ 0) :
    (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²) 0 ≠ 0 ∧
      (WithLp.toLp 2 ![((WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²) 0)⁻¹,
        (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²) 1 /
        (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²) 0] : ℝ²) = p := by
  refine ⟨inv_ne_zero hp, ?_⟩
  apply r2_ext
  · change ((p 0)⁻¹)⁻¹ = p 0
    exact inv_inv (p 0)
  · change (p 1 / p 0) / (p 0)⁻¹ = p 1
    field_simp [hp]

lemma projInv_injOn :
    Set.InjOn (fun p : ℝ² => (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²))
      {p : ℝ² | p 0 ≠ 0} := by
  intro p hp q hq heq
  dsimp only at heq
  have hp2 := (projInv_involutive p hp).2
  have hq2 := (projInv_involutive q hq).2
  rw [← hp2, ← hq2, heq]

/-- Under `π(x, y) = (1 / x, y / x)`, the planar 3-point cross-determinant scales by
`-1 / (p 0 * q 0 * r 0)`, so collinearity of triples is preserved and reflected. -/
lemma projInv_collinear_iff {p q r : ℝ²} (hp : p 0 ≠ 0) (hq : q 0 ≠ 0) (hr : r 0 ≠ 0) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      Collinear ℝ ({(WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²),
        (WithLp.toLp 2 ![(q 0)⁻¹, q 1 / q 0] : ℝ²),
        (WithLp.toLp 2 ![(r 0)⁻¹, r 1 / r 0] : ℝ²)} : Set ℝ²) := by
  let π : ℝ² → ℝ² := fun x => (WithLp.toLp 2 ![(x 0)⁻¹, x 1 / x 0] : ℝ²)
  have hdet :
      ((π q) 0 - (π p) 0) * ((π r) 1 - (π p) 1) -
        ((π q) 1 - (π p) 1) * ((π r) 0 - (π p) 0) =
      -(((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) / (p 0 * q 0 * r 0)) := by
    change ((q 0)⁻¹ - (p 0)⁻¹) * (r 1 / r 0 - p 1 / p 0) -
      (q 1 / q 0 - p 1 / p 0) * ((r 0)⁻¹ - (p 0)⁻¹) = _
    field_simp [hp, hq, hr]
    ring
  rw [collinear_triple_iff_det_zero, collinear_triple_iff_det_zero]
  change _ ↔ ((π q) 0 - (π p) 0) * ((π r) 1 - (π p) 1) -
    ((π q) 1 - (π p) 1) * ((π r) 0 - (π p) 0) = 0
  rw [hdet, neg_eq_zero, div_eq_zero_iff]
  have hprod : p 0 * q 0 * r 0 ≠ 0 := mul_ne_zero (mul_ne_zero hp hq) hr
  simp [hprod]

lemma projInv_collinear_set {T : Set ℝ²} (hT : ∀ p ∈ T, p 0 ≠ 0) (hcol : Collinear ℝ T) :
    Collinear ℝ ((fun p : ℝ² => (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²)) '' T) := by
  let π : ℝ² → ℝ² := fun x => (WithLp.toLp 2 ![(x 0)⁻¹, x 1 / x 0] : ℝ²)
  by_cases hsub : T.Subsingleton
  · rcases (hsub.image π).eq_empty_or_singleton with h0 | ⟨x, hx⟩
    · rw [h0]; exact collinear_empty ℝ ℝ²
    · rw [hx]; exact collinear_singleton ℝ x
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    have hπab : π a ≠ π b := fun h => hab (projInv_injOn (hT a ha) (hT b hb) h)
    have hLcol : Collinear ℝ (line[ℝ, π a, π b] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ (π a) (π b))]
      refine ⟨π b -ᵥ π a, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    apply hLcol.subset
    rintro _ ⟨p, hp, rfl⟩
    have htrip : Collinear ℝ ({a, b, p} : Set ℝ²) := by
      apply hcol.subset
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hp
    have hπtrip : Collinear ℝ ({π a, π b, π p} : Set ℝ²) :=
      (projInv_collinear_iff (hT a ha) (hT b hb) (hT p hp)).mp htrip
    exact (mem_line_iff_collinear_triple hπab).mpr hπtrip

/-- The projective involution `π` preserves `NonCollinearFor 5` on finite sets disjoint from
`{x = 0}`. -/
lemma projInv_preserves_nonCollinearFor {S' : Finset ℝ²} (hS' : ∀ p ∈ S', p 0 ≠ 0)
    (hnc : NonCollinearFor 5 (S' : Set ℝ²)) :
    NonCollinearFor 5
      (((S'.image (fun p : ℝ² => (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²)) : Finset ℝ²)) :
        Set ℝ²) := by
  let π : ℝ² → ℝ² := fun x => (WithLp.toLp 2 ![(x 0)⁻¹, x 1 / x 0] : ℝ²)
  intro T hTsub hTfin hTcard hTcol
  have hTnz : ∀ q ∈ T, q 0 ≠ 0 := by
    intro q hq
    have hmem : q ∈ S'.image π := hTsub hq
    obtain ⟨p, hpS', rfl⟩ := Finset.mem_image.mp hmem
    exact (projInv_involutive p (hS' p hpS')).1
  have himg_sub : π '' T ⊆ (S' : Set ℝ²) := by
    rintro _ ⟨q, hq, rfl⟩
    have hmem : q ∈ S'.image π := hTsub hq
    obtain ⟨p, hpS', rfl⟩ := Finset.mem_image.mp hmem
    dsimp only [π]
    rw [(projInv_involutive p (hS' p hpS')).2]
    exact hpS'
  have hinjT : Set.InjOn π T := projInv_injOn.mono hTnz
  have hcard' : (π '' T).ncard = 5 := by
    rw [hinjT.ncard_image, hTcard]
  exact hnc (π '' T) himg_sub (hTfin.image π) hcard' (projInv_collinear_set hTnz hTcol)

/-- Every four-point line of `S'` (disjoint from `{x = 0}`) maps injectively to a four-point
line of `S'.image π`, preserving the exact four-point incidence subset. -/
lemma projInv_preserves_four_lines {S' : Finset ℝ²} (hS' : ∀ p ∈ S', p 0 ≠ 0) :
    (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4
        (((S'.image (fun p : ℝ² => (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²)) : Finset ℝ²)) :
          Set ℝ²)).ncard := by
  let π : ℝ² → ℝ² := fun x => (WithLp.toLp 2 ![(x 0)⁻¹, x 1 / x 0] : ℝ²)
  let U : Finset ℝ² := S'.image π
  let LS := (four_lines_finite S').toFinset
  let LU := (four_lines_finite U).toFinset
  have hmap : ∀ L ∈ LS, ∃ L' ∈ LU,
      U.filter (fun q => q ∈ L') = (S'.filter (fun p => p ∈ L)).image π := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (S' : Set ℝ²) :=
      (four_lines_finite S').mem_toFinset.mp hL
    have ⟨⟨a, haS', b, hbS', hab, hLab⟩, _⟩ := hL4
    have haL : a ∈ L := hLab ▸ left_mem_affineSpan_pair ℝ a b
    have hbL : b ∈ L := hLab ▸ right_mem_affineSpan_pair ℝ a b
    have hπab : π a ≠ π b := fun h => hab (projInv_injOn (hS' a haS') (hS' b hbS') h)
    let L' : AffineSubspace ℝ ℝ² := line[ℝ, π a, π b]
    have hflt : U.filter (fun q => q ∈ L') = (S'.filter (fun p => p ∈ L)).image π := by
      ext q
      simp only [U, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hpS', rfl⟩, hqL'⟩
        refine ⟨p, ⟨hpS', ?_⟩, rfl⟩
        have hcolπ : Collinear ℝ ({π a, π b, π p} : Set ℝ²) :=
          (mem_line_iff_collinear_triple hπab).mp hqL'
        have hcol : Collinear ℝ ({a, b, p} : Set ℝ²) :=
          (projInv_collinear_iff (hS' a haS') (hS' b hbS') (hS' p hpS')).mpr hcolπ
        rw [← hLab]
        exact (mem_line_iff_collinear_triple hab).mpr hcol
      · rintro ⟨p, ⟨hpS', hpL⟩, rfl⟩
        refine ⟨⟨p, hpS', rfl⟩, ?_⟩
        rw [← hLab] at hpL
        have hcol : Collinear ℝ ({a, b, p} : Set ℝ²) :=
          (mem_line_iff_collinear_triple hab).mp hpL
        have hcolπ : Collinear ℝ ({π a, π b, π p} : Set ℝ²) :=
          (projInv_collinear_iff (hS' a haS') (hS' b hbS') (hS' p hpS')).mp hcol
        exact (mem_line_iff_collinear_triple hπab).mpr hcolπ
    have hL'4 : L' ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
      refine ⟨⟨π a, Finset.mem_image_of_mem π haS', π b, Finset.mem_image_of_mem π hbS',
        hπab, rfl⟩, ?_⟩
      have he : ((U.filter (fun q => q ∈ L') : Finset ℝ²) : Set ℝ²) = (L' : Set ℝ²) ∩ U := by
        ext q
        simp [and_comm]
      rw [← he, Set.ncard_coe_finset, hflt]
      have hinjP : Set.InjOn π ((S'.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) :=
        projInv_injOn.mono (fun p hp => hS' p (Finset.mem_filter.mp hp).1)
      rw [Finset.card_image_of_injOn hinjP]
      exact four_points hL4
    exact ⟨L', (four_lines_finite U).mem_toFinset.mpr hL'4, hflt⟩
  let φ : AffineSubspace ℝ ℝ² → AffineSubspace ℝ ℝ² := fun L =>
    if h : L ∈ LS then Classical.choose (hmap L h) else ⊥
  have hφ_mem : ∀ L ∈ LS, φ L ∈ LU := by
    intro L hL
    simp only [φ, dif_pos hL]
    exact (Classical.choose_spec (hmap L hL)).1
  have hφ_flt : ∀ L ∈ LS,
      U.filter (fun q => q ∈ φ L) = (S'.filter (fun p => p ∈ L)).image π := by
    intro L hL
    simp only [φ, dif_pos hL]
    exact (Classical.choose_spec (hmap L hL)).2
  have hinjφ : Set.InjOn φ (LS : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1 : (S'.filter (fun p => p ∈ L1)).image π = (S'.filter (fun p => p ∈ L2)).image π := by
      rw [← hφ_flt L1 hL1, ← hφ_flt L2 hL2, heq]
    have hPeq : S'.filter (fun p => p ∈ L1) = S'.filter (fun p => p ∈ L2) := by
      ext p
      constructor
      · intro hp1
        have hmem : π p ∈ (S'.filter (fun p => p ∈ L2)).image π := by
          rw [← h1]
          exact Finset.mem_image_of_mem π hp1
        obtain ⟨p2, hp2, hp2eq⟩ := Finset.mem_image.mp hmem
        have hpp : p2 = p := projInv_injOn
          (hS' p2 (Finset.mem_filter.mp hp2).1) (hS' p (Finset.mem_filter.mp hp1).1) hp2eq
        rwa [← hpp]
      · intro hp2
        have hmem : π p ∈ (S'.filter (fun p => p ∈ L1)).image π := by
          rw [h1]
          exact Finset.mem_image_of_mem π hp2
        obtain ⟨p1, hp1, hp1eq⟩ := Finset.mem_image.mp hmem
        have hpp : p1 = p := projInv_injOn
          (hS' p1 (Finset.mem_filter.mp hp1).1) (hS' p (Finset.mem_filter.mp hp2).1) hp1eq
        rwa [← hpp]
    have hL1_4 : L1 ∈ linesWithPointsFor 4 (S' : Set ℝ²) :=
      (four_lines_finite S').mem_toFinset.mp hL1
    have hL2_4 : L2 ∈ linesWithPointsFor 4 (S' : Set ℝ²) :=
      (four_lines_finite S').mem_toFinset.mp hL2
    have hcard1 : 1 < (S'.filter (fun p => p ∈ L1)).card := by
      rw [four_points hL1_4]
      omega
    obtain ⟨u, hu1, v, hv1, huv⟩ := Finset.one_lt_card.mp hcard1
    have hu2 : u ∈ S'.filter (fun p => p ∈ L2) := hPeq ▸ hu1
    have hv2 : v ∈ S'.filter (fun p => p ∈ L2) := hPeq ▸ hv1
    have hlu1 : line[ℝ, u, v] = L1 :=
      line_through hL1_4 (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hv1).2 huv
    have hlu2 : line[ℝ, u, v] = L2 :=
      line_through hL2_4 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv
    exact hlu1.symm.trans hlu2
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S'),
    Set.ncard_eq_toFinset_card _ (four_lines_finite U)]
  calc
    LS.card = (LS.image φ).card := (Finset.card_image_of_injOn hinjφ).symm
    _ ≤ LU.card := Finset.card_le_card (fun L' hL' => by
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
      exact hφ_mem L hL)

lemma x_zero_line_eq {y0 y1 : ℝ} (hne : y0 ≠ y1) :
    ∀ p : ℝ², p ∈ line[ℝ, (EuclideanSpace.single (1 : Fin 2) y0 : ℝ²),
      (EuclideanSpace.single (1 : Fin 2) y1 : ℝ²)] ↔ p 0 = 0 := by
  let a : ℝ² := EuclideanSpace.single (1 : Fin 2) y0
  let b : ℝ² := EuclideanSpace.single (1 : Fin 2) y1
  have hdy : y1 - y0 ≠ 0 := sub_ne_zero.mpr hne.symm
  intro p
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, single_one_apply_zero, single_one_apply_zero]
    ring
  · intro hp0
    refine ⟨(p 1 - y0) / (y1 - y0), ?_⟩
    apply r2_ext
    · rw [lineMap_coord, single_one_apply_zero, single_one_apply_zero, hp0]
      ring
    · rw [lineMap_coord, single_one_apply_one, single_one_apply_one]
      field_simp [hdy]
      ring

/-- A pencil of four-point lines through a point `a = (0, m)` on `{x = 0}` (excluding `{x = 0}`
itself) maps under `π(x, y) = (1 / x, y / x)` to distinct parallel lines of exact slope `m`,
each containing at least 3 points of `U = (S.filter (· 0 ≠ 0)).image π`. -/
lemma projInv_pencil_to_parallel {S : Finset ℝ²} {y0 y1 m : ℝ} (hy : y0 ≠ y1)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, (EuclideanSpace.single (1 : Fin 2) m : ℝ²) ∈ L ∧
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      L ≠ line[ℝ, (EuclideanSpace.single (1 : Fin 2) y0 : ℝ²),
        (EuclideanSpace.single (1 : Fin 2) y1 : ℝ²)]) :
    ∃ C : Finset ℝ, A.card ≤ C.card ∧
      ∀ c ∈ C, 3 ≤ (((S.filter (fun p => p 0 ≠ 0)).image
        (fun p : ℝ² => (WithLp.toLp 2 ![(p 0)⁻¹, p 1 / p 0] : ℝ²))).filter
          (fun q => q 1 = m * q 0 + c)).card := by
  let π : ℝ² → ℝ² := fun x => (WithLp.toLp 2 ![(x 0)⁻¹, x 1 / x 0] : ℝ²)
  let a : ℝ² := EuclideanSpace.single (1 : Fin 2) m
  let L0 : AffineSubspace ℝ ℝ² :=
    line[ℝ, (EuclideanSpace.single (1 : Fin 2) y0 : ℝ²),
      (EuclideanSpace.single (1 : Fin 2) y1 : ℝ²)]
  let S0 : Finset ℝ² := S.filter (fun p => p 0 ≠ 0)
  let U : Finset ℝ² := S0.image π
  have hslope : ∀ L ∈ A, ∃ c : ℝ, ∀ p : ℝ², p ∈ L ↔ p 1 = c * p 0 + m := by
    intro L hLA
    obtain ⟨haL, hL4, hneL0⟩ := hA L hLA
    have hcard : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL4
    have hex : ∃ b ∈ S.filter (fun p => p ∈ L), b ≠ a := by
      have hcard_erase : 0 < ((S.filter (fun p => p ∈ L)).erase a).card := by
        have h1 : (S.filter (fun p => p ∈ L)).card - 1 ≤
            ((S.filter (fun p => p ∈ L)).erase a).card := Finset.pred_card_le_card_erase
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard_erase
      exact ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩
    obtain ⟨b, hbflt, hba⟩ := hex
    have hbL : b ∈ L := (Finset.mem_filter.mp hbflt).2
    have hb0 : b 0 ≠ 0 := by
      intro hb0z
      have haL0 : a ∈ L0 := (x_zero_line_eq hy a).mpr (single_one_apply_zero m)
      have hbL0 : b ∈ L0 := (x_zero_line_eq hy b).mpr hb0z
      have h1 : line[ℝ, a, b] = L := line_through hL4 haL hbL hba.symm
      have h2 : line[ℝ, a, b] = L0 :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne haL0 hbL0 hba.symm
      exact hneL0 (h1.symm.trans h2)
    have hLab : line[ℝ, a, b] = L := line_through hL4 haL hbL hba.symm
    refine ⟨(b 1 - m) / b 0, fun p => ?_⟩
    rw [← hLab, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨r, rfl⟩
      rw [lineMap_coord, lineMap_coord, single_one_apply_zero, single_one_apply_one]
      field_simp [hb0]
      ring
    · intro hp1
      refine ⟨p 0 / b 0, ?_⟩
      apply r2_ext
      · rw [lineMap_coord, single_one_apply_zero]
        field_simp [hb0]
        ring
      · rw [lineMap_coord, single_one_apply_one, hp1]
        field_simp [hb0]
  let slopeOf : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then Classical.choose (hslope L h) else 0
  have hslope_spec : ∀ L ∈ A, ∀ p : ℝ², p ∈ L ↔ p 1 = slopeOf L * p 0 + m := by
    intro L hLA
    simp only [slopeOf, dif_pos hLA]
    exact Classical.choose_spec (hslope L hLA)
  have hinj : Set.InjOn slopeOf (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    ext p
    rw [hslope_spec L1 hL1 p, hslope_spec L2 hL2 p, heq]
  refine ⟨A.image slopeOf, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
  · intro c hc
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨haL, hL4, hneL0⟩ := hA L hLA
    let P := (S.filter (fun p => p ∈ L)).erase a
    have hPcard : 3 ≤ P.card := by
      have h1 : (S.filter (fun p => p ∈ L)).card - 1 ≤ P.card := Finset.pred_card_le_card_erase
      have h4 : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL4
      omega
    have hPnz : ∀ p ∈ P, p 0 ≠ 0 := by
      intro p hp hp0
      obtain ⟨hpa, hpflt⟩ := Finset.mem_erase.mp hp
      have hpL : p ∈ L := (Finset.mem_filter.mp hpflt).2
      have haL0 : a ∈ L0 := (x_zero_line_eq hy a).mpr (single_one_apply_zero m)
      have hpL0 : p ∈ L0 := (x_zero_line_eq hy p).mpr hp0
      have h1 : line[ℝ, a, p] = L := line_through hL4 haL hpL hpa.symm
      have h2 : line[ℝ, a, p] = L0 :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne haL0 hpL0 hpa.symm
      exact hneL0 (h1.symm.trans h2)
    have hsub : P.image π ⊆ U.filter (fun q => q 1 = m * q 0 + slopeOf L) := by
      intro q hq
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hq
      have hp0 : p 0 ≠ 0 := hPnz p hpP
      have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hpP).2).1
      have hpL : p ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hpP).2).2
      have hp1 : p 1 = slopeOf L * p 0 + m := (hslope_spec L hLA p).mp hpL
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨hpS, hp0⟩), ?_⟩
      change p 1 / p 0 = m * (p 0)⁻¹ + slopeOf L
      rw [hp1]
      field_simp [hp0]
      ring
    have hinjP : Set.InjOn π (P : Set ℝ²) := projInv_injOn.mono hPnz
    calc
      3 ≤ P.card := hPcard
      _ = (P.image π).card := (Finset.card_image_of_injOn hinjP).symm
      _ ≤ (U.filter (fun q => q 1 = m * q 0 + slopeOf L)).card := Finset.card_le_card hsub

/-- At most `S.card` four-point lines of `S` pass through any given point `a ∈ S`. -/
lemma lines_through_point_card_le (S : Finset ℝ²) (a : ℝ²) :
    (((four_lines_finite S).toFinset).filter (fun L => a ∈ L)).card ≤ S.card := by
  let LV := (four_lines_finite S).toFinset
  let A := LV.filter (fun L => a ∈ L)
  have hex : ∀ L ∈ A, ∃ b ∈ S, b ∈ L ∧ b ≠ a := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hcard : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL4
    have hpos : 0 < ((S.filter (fun p => p ∈ L)).erase a).card := by
      have h1 : (S.filter (fun p => p ∈ L)).card - 1 ≤
          ((S.filter (fun p => p ∈ L)).erase a).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    obtain ⟨hba, hbflt⟩ := Finset.mem_erase.mp hb
    exact ⟨b, (Finset.mem_filter.mp hbflt).1, (Finset.mem_filter.mp hbflt).2, hba⟩
  let pick : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ A then Classical.choose (hex L h) else 0
  have hpick_mem : ∀ L ∈ A, pick L ∈ S := by
    intro L hL
    simp only [pick, dif_pos hL]
    exact (Classical.choose_spec (hex L hL)).1
  have hpick_line : ∀ L ∈ A, pick L ∈ L := by
    intro L hL
    simp only [pick, dif_pos hL]
    exact (Classical.choose_spec (hex L hL)).2.1
  have hpick_ne : ∀ L ∈ A, pick L ≠ a := by
    intro L hL
    simp only [pick, dif_pos hL]
    exact (Classical.choose_spec (hex L hL)).2.2
  have hinj : Set.InjOn pick (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have hL1_4 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL1).1
    have hL2_4 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hL2).1
    have ha1 : a ∈ L1 := (Finset.mem_filter.mp hL1).2
    have ha2 : a ∈ L2 := (Finset.mem_filter.mp hL2).2
    have h1 : line[ℝ, pick L1, a] = L1 :=
      line_through hL1_4 (hpick_line L1 hL1) ha1 (hpick_ne L1 hL1)
    have h2 : line[ℝ, pick L1, a] = L2 :=
      line_through hL2_4 (heq ▸ hpick_line L2 hL2) ha2 (hpick_ne L1 hL1)
    exact h1.symm.trans h2
  calc
    A.card = (A.image pick).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card (fun b hb => by
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hb
      exact hpick_mem L hL)

/-- At most `4 * S.card` four-point lines of `S` meet four given points `a : Fin 4 → ℝ²`,
so removing all points on `{x = 0}` loses at most `4 * S.card` four-point lines. -/
lemma lines_meeting_four_points_card_le (S : Finset ℝ²) (a : Fin 4 → ℝ²) :
    (((four_lines_finite S).toFinset).filter (fun L => ∃ k : Fin 4, a k ∈ L)).card ≤
      4 * S.card := by
  let LV := (four_lines_finite S).toFinset
  have hsub : LV.filter (fun L => ∃ k : Fin 4, a k ∈ L) ⊆
      Finset.univ.biUnion (fun k : Fin 4 => LV.filter (fun L => a k ∈ L)) := by
    intro L hL
    obtain ⟨hLV, k, hkL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hLV, hkL⟩⟩
  calc
    (LV.filter (fun L => ∃ k : Fin 4, a k ∈ L)).card
        ≤ (Finset.univ.biUnion (fun k : Fin 4 => LV.filter (fun L => a k ∈ L))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ k : Fin 4, (LV.filter (fun L => a k ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin 4, S.card := Finset.sum_le_sum (fun k _ => lines_through_point_card_le S (a k))
    _ = 4 * S.card := by simp

lemma four_lines_remove_x_zero_le {S' : Finset ℝ²} {m : Fin 4 → ℝ}
    (honly : ∀ p ∈ S', p 0 = 0 → ∃ k : Fin 4, p = EuclideanSpace.single (1 : Fin 2) (m k)) :
    (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((S'.filter (fun p => p 0 ≠ 0) : Finset ℝ²) : Set ℝ²)).ncard +
        4 * S'.card := by
  let a : Fin 4 → ℝ² := fun k => EuclideanSpace.single (1 : Fin 2) (m k)
  let S0 : Finset ℝ² := S'.filter (fun p => p 0 ≠ 0)
  let LV := (four_lines_finite S').toFinset
  let L0 := (four_lines_finite S0).toFinset
  let Hit := LV.filter (fun L => ∃ k : Fin 4, a k ∈ L)
  let Miss := LV.filter (fun L => ¬ ∃ k : Fin 4, a k ∈ L)
  have hsplit : LV.card = Hit.card + Miss.card := by
    have hdisj : Disjoint Hit Miss := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Hit ∪ Miss = LV := by
      ext L
      simp only [Hit, Miss, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hMiss_sub : Miss ⊆ L0 := by
    intro L hL
    obtain ⟨hLV, hno⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (S' : Set ℝ²) :=
      (four_lines_finite S').mem_toFinset.mp hLV
    have hflt_eq : S0.filter (fun p => p ∈ L) = S'.filter (fun p => p ∈ L) := by
      ext p
      simp only [S0, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpS', _⟩, hpL⟩
        exact ⟨hpS', hpL⟩
      · rintro ⟨hpS', hpL⟩
        refine ⟨⟨hpS', ?_⟩, hpL⟩
        intro hp0
        obtain ⟨k, rfl⟩ := honly p hpS' hp0
        exact hno ⟨k, hpL⟩
    have hcard0 : (S0.filter (fun p => p ∈ L)).card = 4 := by
      rw [hflt_eq]
      exact four_points hL4
    have h1lt : 1 < (S0.filter (fun p => p ∈ L)).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    have hLuv : line[ℝ, u, v] = L :=
      line_through hL4 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    have hL_in : L ∈ linesWithPointsFor 4 (S0 : Set ℝ²) := by
      refine ⟨⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, huv, hLuv⟩, ?_⟩
      have he : ((S0.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S0 := by
        ext p
        simp [and_comm]
      rw [← he, Set.ncard_coe_finset]
      exact hcard0
    exact (four_lines_finite S0).mem_toFinset.mpr hL_in
  have hHit_le : Hit.card ≤ 4 * S'.card := lines_meeting_four_points_card_le S' a
  have hMiss_le : Miss.card ≤ L0.card := Finset.card_le_card hMiss_sub
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S'),
    Set.ncard_eq_toFinset_card _ (four_lines_finite S0)]
  change LV.card ≤ L0.card + 4 * S'.card
  omega

lemma configuration_bound (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ) ^ 2 := by
  obtain ⟨η, hη, N1, hnorm⟩ := h1 ε hε
  obtain ⟨N2, hsparse⟩ := h2 (η / 2) (half_pos hη)
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / η)
  refine ⟨max N1 (max (N2 + 4) K), ?_⟩
  intro S hS_card hS_nc
  by_contra! hlarge
  have hN1_le : N1 ≤ S.card := (le_max_left _ _).trans hS_card
  have hN2_le : N2 + 4 ≤ S.card :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hS_card
  have hK_le : K ≤ S.card :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hS_card
  obtain ⟨e, m, hm_inj, hS'_nc, hS'_four, hS'_only, hS'_pencils, hS'_dense⟩ :=
    hnorm S hN1_le hS_nc hlarge.le
  let S' : Finset ℝ² := S.image e
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S e.injective
  let S0 : Finset ℝ² := S'.filter (fun p => p 0 ≠ 0)
  let SZ : Finset ℝ² := S'.filter (fun p => p 0 = 0)
  let π : ℝ² → ℝ² := fun x => (WithLp.toLp 2 ![(x 0)⁻¹, x 1 / x 0] : ℝ²)
  let U : Finset ℝ² := S0.image π
  have hS0_nz : ∀ p ∈ S0, p 0 ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2
  have hU_card : U.card = S0.card :=
    Finset.card_image_of_injOn (projInv_injOn.mono hS0_nz)
  have hSZ_eq : SZ = Finset.univ.image (fun k : Fin 4 =>
      (EuclideanSpace.single (1 : Fin 2) (m k) : ℝ²)) := by
    ext p
    simp only [SZ, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpS', hp0⟩
      obtain ⟨k, rfl⟩ := hS'_only p hpS' hp0
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨hS'_four k, single_one_apply_zero (m k)⟩
  have ha_inj : Function.Injective (fun k : Fin 4 =>
      (EuclideanSpace.single (1 : Fin 2) (m k) : ℝ²)) := by
    intro k1 k2 heq
    apply hm_inj
    have h1 := congrArg (fun x : ℝ² => x 1) heq
    simpa only [single_one_apply_one] using h1
  have hSZ_card : SZ.card = 4 := by
    rw [hSZ_eq, Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
  have hS'_split : S0.card + SZ.card = S'.card := by
    have hdisj : Disjoint S0 SZ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S0 ∪ SZ = S' := by
      ext p
      simp only [S0, SZ, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hU_ge_N2 : N2 ≤ U.card := by omega
  have hU_le_S' : U.card ≤ S'.card := by omega
  have hS0_nc : NonCollinearFor 5 (S0 : Set ℝ²) := by
    intro T hTsub hTfin hTcard hTcol
    exact hS'_nc T (hTsub.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S')))
      hTfin hTcard hTcol
  have hU_nc : NonCollinearFor 5 (U : Set ℝ²) :=
    projInv_preserves_nonCollinearFor hS0_nz hS0_nc
  have hm01 : m 0 ≠ m 1 := fun h => by
    have := hm_inj h
    exact absurd this (by decide)
  have hU_pencils : ∀ k : Fin 4, ∃ C : Finset ℝ, (η / 2) * (U.card : ℝ) ≤ C.card ∧
      ∀ c ∈ C, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card := by
    intro k
    obtain ⟨A, hAcard, hAspec⟩ := hS'_pencils k
    obtain ⟨C, hAC, hCspec⟩ := projInv_pencil_to_parallel hm01 hAspec
    refine ⟨C, ?_, hCspec⟩
    have hUS' : (U.card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hU_le_S'
    have hAC_real : (A.card : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hAC
    have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlines_step1 : (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 (S0 : Set ℝ²)).ncard + 4 * S'.card :=
    four_lines_remove_x_zero_le hS'_only
  have hlines_step2 : (linesWithPointsFor 4 (S0 : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
    projInv_preserves_four_lines hS0_nz
  have hlines_real : ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) ≤
      ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) + 4 * (S'.card : ℝ) := by
    have htot : (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤
        (linesWithPointsFor 4 (U : Set ℝ²)).ncard + 4 * S'.card := by omega
    exact_mod_cast htot
  have h4_le : 4 * (S'.card : ℝ) ≤ (η / 2) * (S'.card : ℝ) ^ 2 := by
    have hKS' : (K : ℝ) ≤ (S'.card : ℝ) := by
      rw [hS'_card]
      exact_mod_cast hK_le
    have hdiv : 8 / η < (S'.card : ℝ) := hK.trans_le hKS'
    have h8 : 8 < (S'.card : ℝ) * η := (div_lt_iff₀ hη).mp hdiv
    have hS0r : (0 : ℝ) ≤ (S'.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hU_sq_le : (U.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 := by
    have hUS' : (U.card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hU_le_S'
    have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hU_dense : (η / 2) * (U.card : ℝ) ^ 2 ≤
      ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) := by
    nlinarith
  have hlt := hsparse U hU_ge_N2 hU_nc m hm_inj hU_pencils
  linarith

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hbound⟩ := configuration_bound h1 h2 ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    have h := hbound T (hTcard ▸ hn) (he ▸ hS)
    simpa only [he, hTcard] using h
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R7
