import OMAReductions.R_Erdos101_erdos_101_R5

/-!
# Multiplicative three-web coordinates and projective grid transfer for focal triangles

Reduces `Erdos101.erdos_101.R5.H2` by normalizing the focal triangle `(q1, q2, q3)` to the
canonical frame `((0, 0), (1, 0), (0, 1))` and applying the explicit projective three-web map
`web(x, y) = (y / x, (x + y - 1) / x)` on `{p : p 0 ≠ 0}`.

Unconditionally proved below:
1. Exact multiplicative three-web identity (`web_mul_identity`): for every `p` off the three
   standard triangle sides (`p 0 ≠ 0`, `p 1 ≠ 0`, `p 0 + p 1 ≠ 1`), the three ray invariants
   `a = p 1 / p 0`, `b = (p 0 + p 1 - 1) / p 1`, `c = (p 0 + p 1 - 1) / p 0` are nonzero and
   satisfy `a * b = c` with `1 + a - c = 1 / p 0 ≠ 0`.
2. Projective injectivity and collinearity equivalence (`web_injOn`, `web_collinear_iff`):
   `web` is injective on `{p : p 0 ≠ 0}` with explicit inverse
   `(a, c) ↦ (1 / (1 + a - c), a / (1 + a - c))`, and preserves collinearity via an exact
   cross-determinant scaling factor `1 / (p 0 * q 0 * r 0)`.
3. Preservation of `NonCollinearFor 5` and four-point lines (`web_preserves_nonCollinearFor`,
   `web_preserves_four_lines`), together with the pencil-avoidance bound (`avoid_x_zero_lines`):
   at most 4 four-point lines through any `p` with `p 0 ≠ 0` can meet `V' ∩ {x = 0}`.

This splits `OMA.R_Erdos101_erdos_101_R5.H2` into:
- `H1`: standard-frame affine normalization mapping `(q1, q2, q3)` to `((0, 0), (1, 0), (0, 1))`;
- `H2`: multiplicative-ratio three-web sparsity in `(a, c)`-coordinates (`a ∈ A, c ∈ C, c/a ∈ B`).
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Standard-frame affine normalization of a regularized focal-triangle three-web:
map the non-collinear focal triangle `(q1, q2, q3)` onto `((0, 0), (1, 0), (0, 1))`
while preserving `NonCollinearFor 5`, the side-line exclusion (`p 0 ≠ 0`, `p 1 ≠ 0`,
`p 0 + p 1 ≠ 1`), linear web size, and linear four-point-line degree on the web. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        η * (V.card : ℝ) ≤ W.card →
        ∃ V' W' : Finset ℝ², V'.card = V.card ∧ W' ⊆ V' ∧ NonCollinearFor 5 (V' : Set ℝ²) ∧
          η * (V'.card : ℝ) ≤ W'.card ∧
          (∀ p ∈ W', p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1) ∧
          (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V'.card : ℝ) ≤ A.card ∧
            ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V' : Set ℝ²))

/-- Multiplicative-ratio three-web sparsity: no sufficiently large five-free planar set
`U` contains a linear-sized subset `W` lying inside a multiplicative ratio grid
`u 0 ∈ A, u 1 ∈ C, u 1 / u 0 ∈ B` (`|A|, |B|, |C| ≤ |U| + 4`) in which every point of
`W` lies on linearly many four-point lines of `U`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ U W : Finset ℝ², N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ A B C : Finset ℝ, A.card ≤ U.card + 4 → B.card ≤ U.card + 4 → C.card ≤ U.card + 4 →
        (∀ u ∈ W, u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 0 ∈ A ∧ u 1 ∈ C ∧ (u 1 / u 0) ∈ B) →
        (∀ u ∈ W, ∃ Lset : Finset (AffineSubspace ℝ ℝ²), c * (U.card : ℝ) ≤ Lset.card ∧
          ∀ L ∈ Lset, u ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
        (W.card : ℝ) < c * (U.card : ℝ)

/-- Exact multiplicative identity for the three standard-frame focal ray invariants. -/
theorem web_mul_identity {p : ℝ²} (h0 : p 0 ≠ 0) (h1 : p 1 ≠ 0) (h01 : p 0 + p 1 ≠ 1) :
    (p 1 / p 0) ≠ 0 ∧
    ((p 0 + p 1 - 1) / p 1) ≠ 0 ∧
    ((p 0 + p 1 - 1) / p 0) ≠ 0 ∧
    (p 1 / p 0) * ((p 0 + p 1 - 1) / p 1) = (p 0 + p 1 - 1) / p 0 ∧
    1 + (p 1 / p 0) - ((p 0 + p 1 - 1) / p 0) = (p 0)⁻¹ := by
  have hsub : p 0 + p 1 - 1 ≠ 0 := sub_ne_zero.mpr h01
  refine ⟨div_ne_zero h1 h0, div_ne_zero hsub h1, div_ne_zero hsub h0, ?_, ?_⟩
  · field_simp [h0, h1]
  · field_simp [h0]
    ring

/-- The projective three-web map `p ↦ (p 1 / p 0, (p 0 + p 1 - 1) / p 0)` is injective
on `{p : ℝ² | p 0 ≠ 0}`. -/
theorem web_injOn :
    Set.InjOn
      (fun p : ℝ² =>
        (p 1 / p 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
        ((p 0 + p 1 - 1) / p 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²))
      {p : ℝ² | p 0 ≠ 0} := by
  intro p hp q hq heq
  have hp0 : p 0 ≠ 0 := hp
  have hq0 : q 0 ≠ 0 := hq
  have hc0 : p 1 / p 0 = q 1 / q 0 := by
    have h := congrArg (fun x : ℝ² => x 0) heq
    simpa using h
  have hc1 : (p 0 + p 1 - 1) / p 0 = (q 0 + q 1 - 1) / q 0 := by
    have h := congrArg (fun x : ℝ² => x 1) heq
    simpa using h
  have hinv : (p 0)⁻¹ = (q 0)⁻¹ := by
    have h1 : 1 + p 1 / p 0 - (p 0 + p 1 - 1) / p 0 = (p 0)⁻¹ := by field_simp [hp0]; ring
    have h2 : 1 + q 1 / q 0 - (q 0 + q 1 - 1) / q 0 = (q 0)⁻¹ := by field_simp [hq0]; ring
    rw [← h1, ← h2, hc0, hc1]
  have hx : p 0 = q 0 := inv_injective hinv
  have hy : p 1 = q 1 := by
    rw [hx] at hc0
    exact (div_left_inj' hq0).mp hc0
  ext i
  fin_cases i
  · exact hx
  · exact hy

lemma collinear_triple_iff_det_zero (p q r : ℝ²) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨tq, htq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q _))
    obtain ⟨tr, htr⟩ := hv r (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q (Set.mem_singleton r)))
    have hq0 : q 0 = tq * v 0 + p 0 := by
      have h := congrArg (fun x : ℝ² => x 0) htq; simpa using h
    have hq1 : q 1 = tq * v 1 + p 1 := by
      have h := congrArg (fun x : ℝ² => x 1) htq; simpa using h
    have hr0 : r 0 = tr * v 0 + p 0 := by
      have h := congrArg (fun x : ℝ² => x 0) htr; simpa using h
    have hr1 : r 1 = tr * v 1 + p 1 := by
      have h := congrArg (fun x : ℝ² => x 1) htr; simpa using h
    rw [hq0, hq1, hr0, hr1]
    ring
  · intro hdet
    by_cases h0 : q 0 - p 0 = 0
    · by_cases h1 : q 1 - p 1 = 0
      · have hpq : q = p := by
          ext i
          fin_cases i
          · exact sub_eq_zero.mp h0
          · exact sub_eq_zero.mp h1
        rw [collinear_iff_of_mem (Set.mem_insert p _)]
        refine ⟨r - p, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp [hpq]⟩
        · exact ⟨1, by simp⟩
      · have hr0 : r 0 - p 0 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_left h1
        rw [collinear_iff_of_mem (Set.mem_insert p _)]
        refine ⟨q - p, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx
        · exact ⟨0, by simp [hx]⟩
        · exact ⟨1, by simp [hx]⟩
        · rw [hx]
          refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
          ext i
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, PiLp.sub_apply]
            rw [h0, mul_zero, zero_add]
            exact sub_eq_zero.mp hr0
          · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, PiLp.sub_apply]
            have hm : (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) = r 1 - p 1 := div_mul_cancel₀ _ h1
            linarith
    · rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨q - p, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨1, by simp [hx]⟩
      · rw [hx]
        refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply]
          have hm : (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) = r 0 - p 0 := div_mul_cancel₀ _ h0
          linarith
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply]
          have hm : (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) = r 1 - p 1 := by
            field_simp [h0]
            linarith
          linarith

/-- Exact oriented cross-determinant scaling and collinearity equivalence under the
projective three-web map on `{p : ℝ² | p 0 ≠ 0}`. -/
theorem web_collinear_iff {p q r : ℝ²} (hp : p 0 ≠ 0) (hq : q 0 ≠ 0) (hr : r 0 ≠ 0) :
    let web : ℝ² → ℝ² := fun x =>
      (x 1 / x 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      ((x 0 + x 1 - 1) / x 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔ Collinear ℝ ({web p, web q, web r} : Set ℝ²) := by
  intro web
  rw [collinear_triple_iff_det_zero, collinear_triple_iff_det_zero]
  have hdet :
      ((web q) 0 - (web p) 0) * ((web r) 1 - (web p) 1) -
      ((web q) 1 - (web p) 1) * ((web r) 0 - (web p) 0) =
      -((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) / (p 0 * q 0 * r 0) := by
    simp only [web, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
    field_simp [hp, hq, hr]
    ring
  rw [hdet, div_eq_zero_iff, neg_eq_zero]
  have hden : p 0 * q 0 * r 0 ≠ 0 := mul_ne_zero (mul_ne_zero hp hq) hr
  tauto

lemma web_collinear_set {A : Set ℝ²} (hA : ∀ p ∈ A, p 0 ≠ 0) :
    let web : ℝ² → ℝ² := fun x =>
      (x 1 / x 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      ((x 0 + x 1 - 1) / x 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    Collinear ℝ A ↔ Collinear ℝ (web '' A) := by
  intro web
  constructor
  · intro hcol
    by_cases hempty : A = ∅
    · subst hempty
      simpa using collinear_empty ℝ ℝ²
    · obtain ⟨p, hpA⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      by_cases hsub : ∀ q ∈ A, q = p
      · have h1 : web '' A = {web p} := by
          ext y
          constructor
          · rintro ⟨x, hxA, rfl⟩; simp [hsub x hxA]
          · rintro rfl; exact ⟨p, hpA, rfl⟩
        rw [h1]
        exact collinear_singleton ℝ (web p)
      · push Not at hsub
        obtain ⟨q, hqA, hqp⟩ := hsub
        have hwne : web p ≠ web q := fun h => hqp (web_injOn (hA p hpA) (hA q hqA) h).symm
        rw [collinear_iff_of_mem (Set.mem_image_of_mem web hpA)]
        refine ⟨web q -ᵥ web p, ?_⟩
        rintro _ ⟨r, hrA, rfl⟩
        have htri : Collinear ℝ ({p, q, r} : Set ℝ²) := by
          refine hcol.subset ?_
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hwtri : Collinear ℝ ({web p, web q, web r} : Set ℝ²) :=
          (web_collinear_iff (hA p hpA) (hA q hqA) (hA r hrA)).mp htri
        have hmem : web r ∈ line[ℝ, web p, web q] := by
          rw [collinear_iff_of_mem (Set.mem_insert (web p) _)] at hwtri
          obtain ⟨v, hv⟩ := hwtri
          obtain ⟨tq, htq⟩ := hv (web q) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          obtain ⟨tr, htr⟩ := hv (web r) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          have htq0 : tq ≠ 0 := by
            intro h0; rw [h0, zero_smul, zero_vadd] at htq; exact hwne htq.symm
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨tr / tq, ?_⟩
          rw [AffineMap.lineMap_apply, htq, htr, vadd_vsub, smul_smul, div_mul_cancel₀ _ htq0]
        obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
        exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
  · intro hcol
    by_cases hempty : A = ∅
    · subst hempty
      exact collinear_empty ℝ ℝ²
    · obtain ⟨p, hpA⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      by_cases hsub : ∀ q ∈ A, q = p
      · have h1 : A = {p} := by
          ext x
          exact ⟨fun hx => Set.mem_singleton_iff.mpr (hsub x hx), fun hx => hx ▸ hpA⟩
        rw [h1]
        exact collinear_singleton ℝ p
      · push Not at hsub
        obtain ⟨q, hqA, hqp⟩ := hsub
        rw [collinear_iff_of_mem hpA]
        refine ⟨q -ᵥ p, ?_⟩
        intro r hrA
        have hwtri : Collinear ℝ ({web p, web q, web r} : Set ℝ²) := by
          refine hcol.subset ?_
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨p, hpA, rfl⟩
          · exact ⟨q, hqA, rfl⟩
          · exact ⟨r, hrA, rfl⟩
        have htri : Collinear ℝ ({p, q, r} : Set ℝ²) :=
          (web_collinear_iff (hA p hpA) (hA q hqA) (hA r hrA)).mpr hwtri
        have hmem : r ∈ line[ℝ, p, q] := by
          rw [collinear_iff_of_mem (Set.mem_insert p _)] at htri
          obtain ⟨v, hv⟩ := htri
          obtain ⟨tq, htq⟩ := hv q (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          obtain ⟨tr, htr⟩ := hv r (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          have htq0 : tq ≠ 0 := by
            intro h0; rw [h0, zero_smul, zero_vadd] at htq; exact hqp htq
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨tr / tq, ?_⟩
          rw [AffineMap.lineMap_apply, htq, htr, vadd_vsub, smul_smul, div_mul_cancel₀ _ htq0]
        obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
        exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩

/-- The projective three-web map preserves `NonCollinearFor 5` on `{p : p 0 ≠ 0}`. -/
theorem web_preserves_nonCollinearFor {S : Finset ℝ²} (hS0 : ∀ p ∈ S, p 0 ≠ 0)
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) :
    let web : ℝ² → ℝ² := fun x =>
      (x 1 / x 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      ((x 0 + x 1 - 1) / x 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    NonCollinearFor 5 ((S.image web : Finset ℝ²) : Set ℝ²) := by
  intro web B hBsub hBfin hBcard hBcol
  let A : Finset ℝ² := S.filter (fun p => web p ∈ B)
  have hB_eq : B = web '' (A : Set ℝ²) := by
    ext y
    constructor
    · intro hyB
      have hyIm : y ∈ S.image web := Finset.mem_coe.mp (hBsub hyB)
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hyIm
      exact ⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hpS, hyB⟩), rfl⟩
    · rintro ⟨p, hpA, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hpA)).2
  have hA0 : ∀ p ∈ (A : Set ℝ²), p 0 ≠ 0 := fun p hp =>
    hS0 p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
  have hAinj : Set.InjOn web (A : Set ℝ²) := web_injOn.mono hA0
  have hAcard : (A : Set ℝ²).ncard = 5 := by
    rw [← Set.InjOn.ncard_image hAinj, ← hB_eq, hBcard]
  have hAcol : Collinear ℝ (A : Set ℝ²) :=
    (web_collinear_set hA0).mpr (hB_eq ▸ hBcol)
  exact hnc (A : Set ℝ²) (Finset.coe_subset.mpr (Finset.filter_subset _ S))
    A.finite_toSet hAcard hAcol

/-- Any four-point line contained in `{p ∈ S | p 0 ≠ 0}` maps to a four-point line of
`S.image web` containing the exact image of its four points. -/
theorem web_preserves_four_lines {S : Finset ℝ²} (hS0 : ∀ p ∈ S, p 0 ≠ 0)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    let web : ℝ² → ℝ² := fun x =>
      (x 1 / x 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      ((x 0 + x 1 - 1) / x 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
    ∃ L' : AffineSubspace ℝ ℝ², L' ∈ linesWithPointsFor 4 ((S.image web : Finset ℝ²) : Set ℝ²) ∧
      ∀ p ∈ S, p ∈ L ↔ web p ∈ L' := by
  intro web
  obtain ⟨⟨a, haS, b, hbS, hab, rfl⟩, hcard⟩ := hL
  have hwa_ne_wb : web a ≠ web b := fun h => hab (web_injOn (hS0 a haS) (hS0 b hbS) h)
  refine ⟨line[ℝ, web a, web b], ?_, ?_⟩
  · have hiff : ∀ p ∈ S, p ∈ line[ℝ, a, b] ↔ web p ∈ line[ℝ, web a, web b] := by
      intro p hpS
      have h1 : p ∈ line[ℝ, a, b] ↔ Collinear ℝ ({a, b, p} : Set ℝ²) := by
        constructor
        · intro hpL
          rw [collinear_iff_of_mem (Set.mem_insert a _)]
          refine ⟨b -ᵥ a, fun x hx => ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
            exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
        · intro hcol
          rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
          obtain ⟨v, hv⟩ := hcol
          obtain ⟨tb, htb⟩ := hv b (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          obtain ⟨tp, htp⟩ := hv p (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          have htb0 : tb ≠ 0 := by
            intro h0; rw [h0, zero_smul, zero_vadd] at htb; exact hab htb.symm
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨tp / tb, ?_⟩
          rw [AffineMap.lineMap_apply, htb, htp, vadd_vsub, smul_smul, div_mul_cancel₀ _ htb0]
      have h2 : web p ∈ line[ℝ, web a, web b] ↔ Collinear ℝ ({web a, web b, web p} : Set ℝ²) := by
        constructor
        · intro hpL
          rw [collinear_iff_of_mem (Set.mem_insert (web a) _)]
          refine ⟨web b -ᵥ web a, fun x hx => ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
            exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
        · intro hcol
          rw [collinear_iff_of_mem (Set.mem_insert (web a) _)] at hcol
          obtain ⟨v, hv⟩ := hcol
          obtain ⟨tb, htb⟩ := hv (web b) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          obtain ⟨tp, htp⟩ := hv (web p) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          have htb0 : tb ≠ 0 := by
            intro h0; rw [h0, zero_smul, zero_vadd] at htb; exact hwa_ne_wb htb.symm
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨tp / tb, ?_⟩
          rw [AffineMap.lineMap_apply, htb, htp, vadd_vsub, smul_smul, div_mul_cancel₀ _ htb0]
      rw [h1, h2]
      exact web_collinear_iff (hS0 a haS) (hS0 b hbS) (hS0 p hpS)
    refine ⟨⟨web a, Finset.mem_image_of_mem web haS, web b, Finset.mem_image_of_mem web hbS,
      hwa_ne_wb, rfl⟩, ?_⟩
    have hinter : ((line[ℝ, web a, web b] : Set ℝ²) ∩ ((S.image web : Finset ℝ²) : Set ℝ²)) =
        web '' ((line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²)) := by
      ext y
      constructor
      · rintro ⟨hyL, hyIm⟩
        obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyIm)
        exact ⟨p, ⟨(hiff p hpS).mpr hyL, hpS⟩, rfl⟩
      · rintro ⟨p, ⟨hpL, hpS⟩, rfl⟩
        exact ⟨(hiff p hpS).mp hpL, Finset.mem_coe.mpr (Finset.mem_image_of_mem web hpS)⟩
    have hinj_sub : Set.InjOn web ((line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²)) :=
      web_injOn.mono (fun p hp => hS0 p hp.2)
    rw [hinter, Set.InjOn.ncard_image hinj_sub, hcard]
  · intro p hpS
    have h1 : p ∈ line[ℝ, a, b] ↔ Collinear ℝ ({a, b, p} : Set ℝ²) := by
      constructor
      · intro hpL
        rw [collinear_iff_of_mem (Set.mem_insert a _)]
        refine ⟨b -ᵥ a, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
          exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
      · intro hcol
        rw [collinear_iff_of_mem (Set.mem_insert a _)] at hcol
        obtain ⟨v, hv⟩ := hcol
        obtain ⟨tb, htb⟩ := hv b (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        obtain ⟨tp, htp⟩ := hv p (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have htb0 : tb ≠ 0 := by
          intro h0; rw [h0, zero_smul, zero_vadd] at htb; exact hab htb.symm
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨tp / tb, ?_⟩
        rw [AffineMap.lineMap_apply, htb, htp, vadd_vsub, smul_smul, div_mul_cancel₀ _ htb0]
    have h2 : web p ∈ line[ℝ, web a, web b] ↔ Collinear ℝ ({web a, web b, web p} : Set ℝ²) := by
      constructor
      · intro hpL
        rw [collinear_iff_of_mem (Set.mem_insert (web a) _)]
        refine ⟨web b -ᵥ web a, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
          exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
      · intro hcol
        rw [collinear_iff_of_mem (Set.mem_insert (web a) _)] at hcol
        obtain ⟨v, hv⟩ := hcol
        obtain ⟨tb, htb⟩ := hv (web b) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        obtain ⟨tp, htp⟩ := hv (web p) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        have htb0 : tb ≠ 0 := by
          intro h0; rw [h0, zero_smul, zero_vadd] at htb; exact hwa_ne_wb htb.symm
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨tp / tb, ?_⟩
        rw [AffineMap.lineMap_apply, htb, htp, vadd_vsub, smul_smul, div_mul_cancel₀ _ htb0]
    rw [h1, h2]
    exact web_collinear_iff (hS0 a haS) (hS0 b hbS) (hS0 p hpS)

/-- Under `NonCollinearFor 5 V'`, at most 4 points of `V'` lie on `{x = 0}`. -/
lemma x_zero_card_le_four {V' : Finset ℝ²} (hnc : NonCollinearFor 5 (V' : Set ℝ²)) :
    (V'.filter (fun q => q 0 = 0)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (V'.filter (fun q => q 0 = 0)).card)
  have hZcol : Collinear ℝ (Z : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro q hq
    have hq0 : q 0 = 0 := (Finset.mem_filter.mp (hZsub hq)).2
    refine ⟨q 1, ?_⟩
    ext i
    fin_cases i <;> simp [hq0]
  exact hnc (Z : Set ℝ²) (Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ V')))
    Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol

/-- Through any point `p` with `p 0 ≠ 0`, at most 4 four-point lines of `V'` can meet
`V' ∩ {x = 0}`. -/
lemma avoid_x_zero_lines {V' : Finset ℝ²} (hnc : NonCollinearFor 5 (V' : Set ℝ²))
    {p : ℝ²} (hp0 : p 0 ≠ 0) {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) :
    (A.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L)).card ≤ 4 := by
  let Z := V'.filter (fun z => z 0 = 0)
  have hsub : A.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L) ⊆ Z.image (fun z => line[ℝ, p, z]) := by
    intro L hL
    obtain ⟨hLA, z, hzV', hz0, hzL⟩ := Finset.mem_filter.mp hL
    have hpz : p ≠ z := fun h => hp0 (h ▸ hz0)
    have hline : line[ℝ, p, z] = L :=
      OMA.R_Erdos101_erdos_101_R5.line_through (hA L hLA).2 (hA L hLA).1 hzL hpz
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzV', hz0⟩, hline⟩
  calc (A.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L)).card
      ≤ (Z.image (fun z => line[ℝ, p, z])).card := Finset.card_le_card hsub
    _ ≤ Z.card := Finset.card_image_le
    _ ≤ 4 := x_zero_card_le_four hnc

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5.H2 := by
  intro h1 h2 η hη
  obtain ⟨N1, hnorm⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 (η / 2) (by positivity)
  let N0 : ℕ := max (max N1 (N2 + 4)) (Nat.ceil (8 / η))
  refine ⟨N0, ?_⟩
  intro V W hVN hWV hnc q1 q2 q3 hq1 hq2 hq3 hqnc hWprop _ _ _ _ _ _ hWstars
  by_contra hge
  push Not at hge
  have hN1 : N1 ≤ V.card := ((le_max_left N1 (N2 + 4)).trans (le_max_left _ _)).trans hVN
  obtain ⟨V', W', hV'card, hW'V', hV'nc, hW'ge, hW'sides, hW'stars⟩ :=
    hnorm V W hN1 hWV hnc q1 q2 q3 hq1 hq2 hq3 hqnc hWprop hWstars hge
  let S0 : Finset ℝ² := V'.filter (fun p => p 0 ≠ 0)
  have hS0_sub : S0 ⊆ V' := Finset.filter_subset _ V'
  have hW'_sub_S0 : W' ⊆ S0 := fun p hp => Finset.mem_filter.mpr ⟨hW'V' hp, (hW'sides p hp).1⟩
  have hS0_card_ge : V'.card - 4 ≤ S0.card := by
    have hZ := x_zero_card_le_four hV'nc
    have hdisj : Disjoint S0 (V'.filter (fun p => p 0 = 0)) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S0 ∪ V'.filter (fun p => p 0 = 0) = V' := by
      ext p; simp only [S0, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hp0 : p 0 = 0 <;> [exact Or.inr ⟨h, hp0⟩; exact Or.inl ⟨h, hp0⟩]
    have hsum : S0.card + (V'.filter (fun p => p 0 = 0)).card = V'.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hV'geN2 : N2 + 4 ≤ V'.card := by
    rw [hV'card]
    exact ((le_max_right N1 (N2 + 4)).trans (le_max_left _ _)).trans hVN
  have h8 : (8 : ℝ) ≤ η * (V'.card : ℝ) := by
    have h1 : (Nat.ceil (8 / η) : ℝ) ≤ (V'.card : ℝ) := by
      rw [hV'card]
      exact_mod_cast (le_max_right _ _).trans hVN
    have h2' : 8 / η ≤ (V'.card : ℝ) := (Nat.le_ceil (8 / η)).trans h1
    linarith [(div_le_iff₀ hη).mp h2']
  let web : ℝ² → ℝ² := fun x =>
    (x 1 / x 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
    ((x 0 + x 1 - 1) / x 0) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²)
  have hS0_nz : ∀ p ∈ S0, p 0 ≠ 0 := fun p hp => (Finset.mem_filter.mp hp).2
  let U : Finset ℝ² := S0.image web
  let WU : Finset ℝ² := W'.image web
  have hUcard : U.card = S0.card :=
    Finset.card_image_of_injOn (web_injOn.mono (fun p hp => hS0_nz p hp))
  have hWUcard : WU.card = W'.card :=
    Finset.card_image_of_injOn (web_injOn.mono (fun p hp => (hW'sides p hp).1))
  have hU_ge_N2 : N2 ≤ U.card := by omega
  have hU_le_V' : (U.card : ℝ) ≤ (V'.card : ℝ) := by
    rw [hUcard]
    exact_mod_cast Finset.card_le_card hS0_sub
  have hV'_le_U4 : V'.card ≤ U.card + 4 := by omega
  have hUnc : NonCollinearFor 5 (U : Set ℝ²) :=
    web_preserves_nonCollinearFor hS0_nz
      (fun A hA => hV'nc A (hA.trans (Finset.coe_subset.mpr hS0_sub)))
  let Aset : Finset ℝ := W'.image (fun p => p 1 / p 0)
  let Bset : Finset ℝ := W'.image (fun p => (p 0 + p 1 - 1) / p 1)
  let Cset : Finset ℝ := W'.image (fun p => (p 0 + p 1 - 1) / p 0)
  have hAcard : Aset.card ≤ U.card + 4 :=
    Finset.card_image_le.trans ((Finset.card_le_card hW'V').trans hV'_le_U4)
  have hBcard : Bset.card ≤ U.card + 4 :=
    Finset.card_image_le.trans ((Finset.card_le_card hW'V').trans hV'_le_U4)
  have hCcard : Cset.card ≤ U.card + 4 :=
    Finset.card_image_le.trans ((Finset.card_le_card hW'V').trans hV'_le_U4)
  have hWU_grid : ∀ u ∈ WU, u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 0 ∈ Aset ∧ u 1 ∈ Cset ∧ (u 1 / u 0) ∈ Bset := by
    intro u hu
    obtain ⟨p, hpW', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp0, hp1, hp01⟩ := hW'sides p hpW'
    obtain ⟨ha0, hb0, hc0, hmul, _⟩ := web_mul_identity hp0 hp1 hp01
    have hu0 : (web p) 0 = p 1 / p 0 := by simp [web]
    have hu1 : (web p) 1 = (p 0 + p 1 - 1) / p 0 := by simp [web]
    have hdiv : (web p) 1 / (web p) 0 = (p 0 + p 1 - 1) / p 1 := by
      rw [hu0, hu1, ← hmul, mul_div_cancel_left₀ _ ha0]
    refine ⟨hu0 ▸ ha0, hu1 ▸ hc0, hu0 ▸ Finset.mem_image_of_mem _ hpW',
      hu1 ▸ Finset.mem_image_of_mem _ hpW', hdiv ▸ Finset.mem_image_of_mem _ hpW'⟩
  have hWU_stars : ∀ u ∈ WU, ∃ Lset : Finset (AffineSubspace ℝ ℝ²),
      (η / 2) * (U.card : ℝ) ≤ Lset.card ∧
      ∀ L ∈ Lset, u ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
    intro u hu
    obtain ⟨p, hpW', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hp0, _, _⟩ := hW'sides p hpW'
    obtain ⟨Ap, hApcard, hAp⟩ := hW'stars p hpW'
    let ApGood := Ap.filter (fun L => ¬ ∃ z ∈ V', z 0 = 0 ∧ z ∈ L)
    have hbad := avoid_x_zero_lines hV'nc hp0 hAp
    have hdisj : Disjoint ApGood (Ap.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L)) := by
      refine Finset.disjoint_left.mpr fun L h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : ApGood ∪ Ap.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L) = Ap := by
      ext L; simp only [ApGood, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : ∃ z ∈ V', z 0 = 0 ∧ z ∈ L <;> [exact Or.inr ⟨h, hx⟩; exact Or.inl ⟨h, hx⟩]
    have hsum : ApGood.card + (Ap.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L)).card = Ap.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hApGood_ge : (η / 2) * (U.card : ℝ) ≤ (ApGood.card : ℝ) := by
      have h1 : (Ap.card : ℝ) - 4 ≤ (ApGood.card : ℝ) := by
        have hs : (ApGood.card : ℝ) + ((Ap.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L)).card : ℝ) = (Ap.card : ℝ) := by
          exact_mod_cast hsum
        have hb : ((Ap.filter (fun L => ∃ z ∈ V', z 0 = 0 ∧ z ∈ L)).card : ℝ) ≤ 4 := by exact_mod_cast hbad
        linarith
      have h2' : (η / 2) * (U.card : ℝ) ≤ (η / 2) * (V'.card : ℝ) :=
        mul_le_mul_of_nonneg_left hU_le_V' (by positivity)
      linarith
    have hGoodS0 : ∀ L ∈ ApGood, L ∈ linesWithPointsFor 4 (S0 : Set ℝ²) := by
      intro L hL
      obtain ⟨hLA, hnoZ⟩ := Finset.mem_filter.mp hL
      have hsub : V'.filter (fun q => q ∈ L) ⊆ S0 := by
        intro q hq
        obtain ⟨hqV', hqL⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hqV', fun hq0 => hnoZ ⟨q, hqV', hq0, hqL⟩⟩
      exact OMA.R_Erdos101_erdos_101_R5.line_mem_four_of_subset hS0_sub (hAp L hLA).2 hsub
    let mapL (L : AffineSubspace ℝ ℝ²) : AffineSubspace ℝ ℝ² :=
      if hL : L ∈ ApGood then (web_preserves_four_lines hS0_nz (hGoodS0 L hL)).choose else ⊥
    have hmapL_spec : ∀ L (hL : L ∈ ApGood),
        mapL L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ q ∈ S0, q ∈ L ↔ web q ∈ mapL L := by
      intro L hL
      dsimp only [mapL]
      rw [dif_pos hL]
      exact (web_preserves_four_lines hS0_nz (hGoodS0 L hL)).choose_spec
    have hmapL_inj : Set.InjOn mapL (ApGood : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have hs1 := hmapL_spec L1 hL1
      have hs2 := hmapL_spec L2 hL2
      have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hGoodS0 L1 hL1)
      have hgt : 1 < (S0.filter (fun q => q ∈ L1)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨hxS0, hxL1⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS0, hyL1⟩ := Finset.mem_filter.mp hy
      have hxL2 : x ∈ L2 := (hs2.2 x hxS0).mpr (heq ▸ (hs1.2 x hxS0).mp hxL1)
      have hyL2 : y ∈ L2 := (hs2.2 y hyS0).mpr (heq ▸ (hs1.2 y hyS0).mp hyL1)
      exact (OMA.R_Erdos101_erdos_101_R5.line_through (hGoodS0 L1 hL1) hxL1 hyL1 hxy).symm.trans
        (OMA.R_Erdos101_erdos_101_R5.line_through (hGoodS0 L2 hL2) hxL2 hyL2 hxy)
    refine ⟨ApGood.image mapL, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hmapL_inj]
      exact hApGood_ge
    · intro L' hL'
      obtain ⟨L, hLG, rfl⟩ := Finset.mem_image.mp hL'
      have hs := hmapL_spec L hLG
      have hpL : p ∈ L := (hAp L (Finset.mem_filter.mp hLG).1).1
      exact ⟨(hs.2 p (hW'_sub_S0 hpW')).mp hpL, hs.1⟩
  have hlt := hsparse U WU hU_ge_N2 (Finset.image_subset_image hW'_sub_S0) hUnc
    Aset Bset Cset hAcard hBcard hCcard hWU_grid hWU_stars
  have hge_WU : (η / 2) * (U.card : ℝ) ≤ (WU.card : ℝ) := by
    rw [hWUcard]
    have hV'pos : (0 : ℝ) < (V'.card : ℝ) := by exact_mod_cast (show 0 < V'.card by omega)
    have h1 : (η / 2) * (U.card : ℝ) ≤ η * (V'.card : ℝ) := by
      have hle1 : (η / 2) * (U.card : ℝ) ≤ (η / 2) * (V'.card : ℝ) :=
        mul_le_mul_of_nonneg_left hU_le_V' (by positivity)
      linarith [mul_pos hη hV'pos]
    exact h1.trans hW'ge
  exact hlt.not_ge hge_WU

end OMA.R_Erdos101_erdos_101_R5_H2_R1
