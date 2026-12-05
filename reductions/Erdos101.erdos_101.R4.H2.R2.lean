import OMAReductions.R_Erdos101_erdos_101_R4
import Mathlib.Algebra.MvPolynomial.Polynomial

-- Reduction Erdos101.erdos_101.R4.H2.R2 of step Erdos101.erdos_101.R4.H2
-- Credit: @Dolcruz

/-!
# Affine-normalized three-anchor rainbow reduction and cubic curve exclusion

This reduction attacks `Erdos101.erdos_101.R4.H2` (ruling out quadratically many 4-point lines in
a regularized 4-partite rainbow configuration) in three unconditional stages proved in `main`:

1. **Rainbow focal-triangle extraction**: In any regularized 4-partite rainbow configuration
   `(V, V0, V1, V2, V3, A)` with `NonCollinearFor 5 V`, every `p ∈ V1` sees at least `η |V|`
   distinct neighbors in `V0` along rainbow lines of `A`. Since any line contains at most 4 points
   of `V`, double-counting non-collinear triples `(q1, q2, q3) ∈ V0³` yields a non-collinear
   reference triangle `(q1, q2, q3)` in `V0` and a subset `W ⊆ V1` of size at least `(η⁴ / 2) |V|`
   every point of which is joined to `q1`, `q2`, and `q3` by rainbow 4-point lines in `A`.

2. **Explicit affine frame normalization**: Constructing an explicit affine equivalence
   `e : ℝ² ≃ᵃ[ℝ] ℝ²` mapping `(q1, q2, q3)` to `((0, 0), (1, 0), (0, 1))`, we transport the entire
   4-partite rainbow configuration to standard coordinates. The rainbow uniqueness condition forces
   every `p ∈ W` to avoid all three triangle side lines (`p 0 ≠ 0`, `p 1 ≠ 0`, `p 0 + p 1 ≠ 1`).

3. **Unconditional low-degree curve exclusion (`deg F ≤ 3`)**: Using univariate restriction along
   lines and a generic transversal line through a non-zero point of `F`, we prove unconditionally
   that any nonzero polynomial `F ∈ ℝ[X, Y]` of total degree at most `3` supports at most `3`
   four-point lines.

This splits `Erdos101.erdos_101.R4.H2` cleanly into:
- `H1`: bounded-degree algebraic curve capture for affine-normalized three-anchor rainbow
  configurations, and
- `H2`: subquadratic 4-point-line sparsity on algebraic curves of degree `4 ≤ deg F ≤ d`.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R4
  (four_lines_finite four_points line_through line_mem_four_of_subset pair_bound)

/-- Algebraic curve concentration for affine-normalized three-anchor 4-partite rainbow
configurations: given a linear-density rainbow family `A` of 4-point lines with focal triangle
`(0, 0), (1, 0), (0, 1) ∈ V0` and a linear-size subset `W ⊆ V1` off all three sides whose points
are joined to all three focal vertices by lines of `A`, some nonzero bounded-degree polynomial
vanishes on all four points of quadratically many lines in `A`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 W : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V → W ⊆ V1 →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 → EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V0 →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V0 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      (η ^ 4 / 2) * (V.card : ℝ) ≤ W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          line[ℝ, (0 : ℝ²), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ A) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (V.card : ℝ) ^ 2 ≤
            (A.filter (fun L => ∀ p ∈ V, p ∈ L →
              MvPolynomial.eval (fun i => p i) F = 0)).card

/-- Subquadratic 4-point-line sparsity on bounded-degree algebraic curves of degree at least 4. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, MvPolynomial.eval (fun i => p i) F = 0) →
        ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) < c * (S.card : ℝ) ^ 2

/- Section 1. Elementary collinearity and affine transport lemmas -/

lemma coords_eq {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma collinear_image_affineMap (f : ℝ² →ᵃ[ℝ] ℝ²) {s : Set ℝ²}
    (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p0, v, hv⟩ := hs
  refine ⟨f p0, f.linear v, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := hv x hx
  refine ⟨r, ?_⟩
  rw [AffineMap.map_vadd, LinearMap.map_smul]

lemma collinear_image_affineEquiv_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) (s : Set ℝ²) :
    Collinear ℝ (e '' s) ↔ Collinear ℝ s := by
  constructor
  · intro h
    have h1 := collinear_image_affineMap e.symm.toAffineMap h
    have h2 : e.symm.toAffineMap '' (e '' s) = s := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
        have hyx : y = x := by simpa using hxy
        exact hyx ▸ hy
      · intro hx
        exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    rwa [h2] at h1
  · exact collinear_image_affineMap e.toAffineMap

lemma nonCollinearFor_image_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : Set ℝ²}
    (h : NonCollinearFor 5 s) : NonCollinearFor 5 (e '' s) := by
  intro t ht hfin hcard hcol
  let t' : Set ℝ² := e.symm '' t
  have ht'_sub : t' ⊆ s := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := ht hy
    simpa using hz
  have ht'_fin : t'.Finite := hfin.image _
  have ht'_card : t'.ncard = 5 := by
    rw [Set.ncard_image_of_injective t e.symm.injective, hcard]
  have ht'_col : Collinear ℝ t' := collinear_image_affineMap e.symm.toAffineMap hcol
  exact h t' ht'_sub ht'_fin ht'_card ht'_col

lemma mem_line_iff_exists_param {a b p : ℝ²} :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, p = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    simp [AffineMap.lineMap_apply_module]
    module
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    simp [AffineMap.lineMap_apply_module]
    module

lemma collinear_triple_of_mem_line {a b c : ℝ²} (hc : c ∈ line[ℝ, a, b]) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  obtain ⟨t, rfl⟩ := mem_line_iff_exists_param.mp hc
  refine ⟨a, b - a, ?_⟩
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨t, by simp [vadd_eq_add, add_comm]⟩

lemma mem_line_of_collinear_triple {a b c : ℝ²} (hne : a ≠ b)
    (hcol : Collinear ℝ ({a, b, c} : Set ℝ²)) : c ∈ line[ℝ, a, b] := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p0, v, hv⟩ := hcol
  obtain ⟨ra, ha⟩ := hv a (by simp)
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  have hrne : rb - ra ≠ 0 := by
    intro h0
    apply hne
    have : ra = rb := by linarith
    rw [ha, hb, this]
  rw [mem_line_iff_exists_param]
  refine ⟨(rc - ra) / (rb - ra), ?_⟩
  have hba : b - a = (rb - ra) • v := by
    rw [hb, ha, vadd_eq_add, vadd_eq_add]
    module
  have hca : c - a = (rc - ra) • v := by
    rw [hc, ha, vadd_eq_add, vadd_eq_add]
    module
  have hmul : ((rc - ra) / (rb - ra)) • (b - a) = c - a := by
    rw [hba, smul_smul, div_mul_cancel₀ _ hrne, ← hca]
  rw [hmul]
  abel

lemma line_card_le_four_of_nonCollinear {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (a b : ℝ²) : (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (show 5 ≤ (V.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hnc (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hTcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, ?_⟩
  intro x hx
  have hxL : x ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hTsub hx)).2
  obtain ⟨t, rfl⟩ := mem_line_iff_exists_param.mp hxL
  exact ⟨t, by simp [vadd_eq_add, add_comm]⟩

lemma det_ne_zero_of_not_collinear {q1 q2 q3 : ℝ²}
    (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    (q2 - q1) 0 * (q3 - q1) 1 - (q2 - q1) 1 * (q3 - q1) 0 ≠ 0 := by
  intro hdet
  apply hnc
  by_cases h12 : q1 = q2
  · subst h12
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨q1, q3 - q1, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
  · apply collinear_triple_of_mem_line
    rw [mem_line_iff_exists_param]
    by_cases hu0 : q2 0 - q1 0 = 0
    · have hu1 : q2 1 - q1 1 ≠ 0 := by
        intro hu1
        apply h12
        apply coords_eq <;> linarith
      have hv0 : q3 0 - q1 0 = 0 := by
        have hdet' : (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) = 0 := by
          simpa using hdet
        rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hdet'
        exact (mul_eq_zero.mp hdet').resolve_left hu1
      refine ⟨(q3 1 - q1 1) / (q2 1 - q1 1), ?_⟩
      apply coords_eq
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0]
        linarith
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hu1]
        ring
    · refine ⟨(q3 0 - q1 0) / (q2 0 - q1 0), ?_⟩
      apply coords_eq
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hu0]
        ring
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hdet' : (q2 0 - q1 0) * (q3 1 - q1 1) - (q2 1 - q1 1) * (q3 0 - q1 0) = 0 := by
          simpa using hdet
        field_simp [hu0]
        linarith

lemma exists_frame_affineEquiv {q1 q2 q3 : ℝ²}
    (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    ∃ e : ℝ² ≃ᵃ[ℝ] ℝ²,
      e q1 = (0 : ℝ²) ∧
      e q2 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      e q3 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  let u : ℝ² := q2 - q1
  let v : ℝ² := q3 - q1
  let D : ℝ := u 0 * v 1 - u 1 * v 0
  have hD : D ≠ 0 := det_ne_zero_of_not_collinear hnc
  let L : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun p =>
        WithLp.toLp 2 ![(v 1 * p 0 - v 0 * p 1) / D, (-u 1 * p 0 + u 0 * p 1) / D]
      invFun := fun p => p 0 • u + p 1 • v
      map_add' := fun x y => by
        apply coords_eq <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun r x => by
        apply coords_eq <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
      left_inv := fun x => by
        apply coords_eq
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
      right_inv := fun x => by
        apply coords_eq
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring
        · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have : D = u 0 * v 1 - u 1 * v 0 := rfl
          field_simp [hD]
          rw [this]
          ring }
  let e : ℝ² ≃ᵃ[ℝ] ℝ² := (AffineEquiv.constVAdd ℝ ℝ² (-q1)).trans L.toAffineEquiv
  refine ⟨e, ?_, ?_, ?_⟩
  · have hsub : (-q1) +ᵥ q1 = (0 : ℝ²) := by simp [vadd_eq_add]
    change L ((-q1) +ᵥ q1) = 0
    rw [hsub, map_zero]
  · have hsub : (-q1) +ᵥ q2 = u := by
      simp [u, vadd_eq_add, sub_eq_add_neg, add_comm]
    change L ((-q1) +ᵥ q2) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    rw [hsub]
    apply coords_eq
    · simp [L]
      have : D = u 0 * v 1 - u 1 * v 0 := rfl
      field_simp [hD]
      rw [this]
      ring
    · simp [L]
      exact Or.inl (by ring)
  · have hsub : (-q1) +ᵥ q3 = v := by
      simp [v, vadd_eq_add, sub_eq_add_neg, add_comm]
    change L ((-q1) +ᵥ q3) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    rw [hsub]
    apply coords_eq
    · simp [L]
      exact Or.inl (by ring)
    · simp [L]
      have : D = u 0 * v 1 - u 1 * v 0 := rfl
      field_simp [hD]
      rw [this]
      ring

lemma map_line_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) (a b : ℝ²) :
    line[ℝ, a, b].map e.toAffineMap = line[ℝ, e a, e b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

lemma mem_map_affineEquiv_iff (e : ℝ² ≃ᵃ[ℝ] ℝ²) (L : AffineSubspace ℝ ℝ²) (p : ℝ²) :
    e p ∈ L.map e.toAffineMap ↔ p ∈ L := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    exact e.injective hqp ▸ hq
  · intro hp
    exact ⟨p, hp, rfl⟩

lemma map_affineEquiv_injective (e : ℝ² ≃ᵃ[ℝ] ℝ²) :
    Function.Injective (fun L : AffineSubspace ℝ ℝ² => L.map e.toAffineMap) := by
  intro L1 L2 h
  dsimp only at h
  ext p
  rw [← mem_map_affineEquiv_iff e L1 p, ← mem_map_affineEquiv_iff e L2 p, h]

lemma linesWithPointsFor_map_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {V : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    L.map e.toAffineMap ∈ linesWithPointsFor 4 ((V.image e : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hne, rfl⟩, hcard⟩ := hL
  refine ⟨⟨e a, by simpa using Finset.mem_image_of_mem e ha,
      e b, by simpa using Finset.mem_image_of_mem e hb,
      e.injective.ne hne, (map_line_affineEquiv e a b).symm⟩, ?_⟩
  have hset : ((line[ℝ, a, b].map e.toAffineMap : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩
      ((V.image e : Finset ℝ²) : Set ℝ²) =
      e '' (((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) ∩ (V : Set ℝ²)) := by
    ext y
    constructor
    · rintro ⟨⟨x, hxL, rfl⟩, hyV⟩
      rw [Finset.coe_image] at hyV
      obtain ⟨z, hzV, hzx⟩ := hyV
      have hxz : z = x := e.injective hzx
      exact ⟨x, ⟨hxL, hxz ▸ hzV⟩, rfl⟩
    · rintro ⟨x, ⟨hxL, hxV⟩, rfl⟩
      refine ⟨⟨x, hxL, rfl⟩, ?_⟩
      rw [Finset.coe_image]
      exact ⟨x, hxV, rfl⟩
  rw [hset, Set.ncard_image_of_injective _ e.injective, hcard]

/- Section 2. Rainbow focal-triangle extraction -/

lemma extract_focal_triangle {V V0 V1 V2 V3 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {η : ℝ} (hη : 0 < η) (hVbig : 10 ≤ η * (V.card : ℝ))
    (hnc : NonCollinearFor 5 (V : Set ℝ²))
    (hV0 : V0 ⊆ V) (_hV1 : V1 ⊆ V)
    (hdisj01 : Disjoint V0 V1)
    (hV1_size : η * (V.card : ℝ) ≤ V1.card)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1)
    (hdeg : ∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) :
    ∃ q1 q2 q3 : ℝ², q1 ∈ V0 ∧ q2 ∈ V0 ∧ q3 ∈ V0 ∧
      ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) ∧
      ∃ W : Finset ℝ², W ⊆ V1 ∧ (η ^ 4 / 2) * (V.card : ℝ) ≤ W.card ∧
        ∀ p ∈ W, line[ℝ, q1, p] ∈ A ∧ line[ℝ, q2, p] ∈ A ∧ line[ℝ, q3, p] ∈ A := by
  let N0 : ℝ² → Finset ℝ² := fun p => V0.filter (fun q => line[ℝ, q, p] ∈ A)
  have hN0_deg : ∀ p ∈ V1, η * (V.card : ℝ) ≤ (N0 p).card := by
    intro p hp
    have hdegp : η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card :=
      hdeg p (by simp [hp])
    have hle : (A.filter (fun L => p ∈ L)).card ≤ (N0 p).card := by
      have hex : ∀ L ∈ A.filter (fun L => p ∈ L), ∃ q ∈ V0, q ∈ L := by
        intro L hL
        have hL' := Finset.mem_filter.mp hL
        have h1 : (V0.filter (fun r => r ∈ L)).card = 1 := (hA L hL'.1).2.1
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
        have hqmem : q ∈ V0.filter (fun r => r ∈ L) := by
          rw [hq]
          exact Finset.mem_singleton_self q
        exact ⟨q, (Finset.mem_filter.mp hqmem).1, (Finset.mem_filter.mp hqmem).2⟩
      choose f hfV0 hfL using hex
      let g : AffineSubspace ℝ ℝ² → ℝ² :=
        fun L => if h : L ∈ A.filter (fun L => p ∈ L) then f L h else 0
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro L hL
        have hLmem : L ∈ A.filter (fun L => p ∈ L) := hL
        have hL' := Finset.mem_filter.mp hLmem
        have hqV0 : f L hLmem ∈ V0 := hfV0 L hLmem
        have hqp : f L hLmem ≠ p := fun h => Finset.disjoint_left.mp hdisj01 hqV0 (h ▸ hp)
        have hline : line[ℝ, f L hLmem, p] = L :=
          line_through (hA L hL'.1).1 (hfL L hLmem) hL'.2 hqp
        change g L ∈ N0 p
        dsimp only [g]
        rw [dif_pos hLmem]
        exact Finset.mem_filter.mpr ⟨hqV0, hline.symm ▸ hL'.1⟩
      · intro L1 hL1 L2 hL2 heq
        have hL1m : L1 ∈ A.filter (fun L => p ∈ L) := hL1
        have hL2m : L2 ∈ A.filter (fun L => p ∈ L) := hL2
        have hfeq : f L1 hL1m = f L2 hL2m := by
          change g L1 = g L2 at heq
          dsimp only [g] at heq
          rwa [dif_pos hL1m, dif_pos hL2m] at heq
        have hL1' := Finset.mem_filter.mp hL1m
        have hL2' := Finset.mem_filter.mp hL2m
        have hne1 : f L1 hL1m ≠ p := fun h =>
          Finset.disjoint_left.mp hdisj01 (hfV0 L1 hL1m) (h ▸ hp)
        have hne2 : f L2 hL2m ≠ p := fun h =>
          Finset.disjoint_left.mp hdisj01 (hfV0 L2 hL2m) (h ▸ hp)
        have h1 : line[ℝ, f L1 hL1m, p] = L1 :=
          line_through (hA L1 hL1'.1).1 (hfL L1 hL1m) hL1'.2 hne1
        have h2 : line[ℝ, f L2 hL2m, p] = L2 :=
          line_through (hA L2 hL2'.1).1 (hfL L2 hL2m) hL2'.2 hne2
        rw [← h1, hfeq, h2]
    exact hdegp.trans (by exact_mod_cast hle)
  let GoodT : Finset ((ℝ² × ℝ²) × ℝ²) :=
    ((V0 ×ˢ V0) ×ˢ V0).filter (fun t => ¬ Collinear ℝ ({t.1.1, t.1.2, t.2} : Set ℝ²))
  let Wof : ((ℝ² × ℝ²) × ℝ²) → Finset ℝ² := fun t =>
    V1.filter (fun p => line[ℝ, t.1.1, p] ∈ A ∧ line[ℝ, t.1.2, p] ∈ A ∧ line[ℝ, t.2, p] ∈ A)
  let Tof : ℝ² → Finset ((ℝ² × ℝ²) × ℝ²) := fun p =>
    GoodT.filter (fun t => line[ℝ, t.1.1, p] ∈ A ∧ line[ℝ, t.1.2, p] ∈ A ∧ line[ℝ, t.2, p] ∈ A)
  have hTof_lb : ∀ p ∈ V1, (η * (V.card : ℝ)) ^ 3 / 2 ≤ (Tof p).card := by
    intro p hp
    have hm_real : η * (V.card : ℝ) ≤ (N0 p).card := hN0_deg p hp
    have hm10_real : (10 : ℝ) ≤ (N0 p).card := hVbig.trans hm_real
    have hm10 : 10 ≤ (N0 p).card := by exact_mod_cast hm10_real
    have hnat_lb : (N0 p).card * ((N0 p).card - 1) * ((N0 p).card - 4) ≤ (Tof p).card := by
      let S3 : Finset ((ℝ² × ℝ²) × ℝ²) :=
        ((N0 p ×ˢ N0 p) ×ˢ N0 p).filter (fun t =>
          t.1.1 ≠ t.1.2 ∧ t.2 ∉ line[ℝ, t.1.1, t.1.2])
      have hS3_sub : S3 ⊆ Tof p := by
        intro t ht
        obtain ⟨hmem, hne, hnotL⟩ := Finset.mem_filter.mp ht
        obtain ⟨h12, h3⟩ := Finset.mem_product.mp hmem
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp h12
        have h1' := Finset.mem_filter.mp h1
        have h2' := Finset.mem_filter.mp h2
        have h3' := Finset.mem_filter.mp h3
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, h1'.2, h2'.2, h3'.2⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1'.1, h2'.1⟩, h3'.1⟩
        · intro hcol
          exact hnotL (mem_line_of_collinear_triple hne hcol)
      have hS3_card : (N0 p).card * ((N0 p).card - 1) * ((N0 p).card - 4) ≤ S3.card := by
        let pairs : Finset (ℝ² × ℝ²) := (N0 p ×ˢ N0 p).filter (fun ab => ab.1 ≠ ab.2)
        have hS3_eq : S3.card =
            ∑ ab ∈ pairs, ((N0 p).filter (fun c => c ∉ line[ℝ, ab.1, ab.2])).card := by
          have hbi : S3 = pairs.biUnion (fun ab =>
              ((N0 p).filter (fun c => c ∉ line[ℝ, ab.1, ab.2])).image (fun c => (ab, c))) := by
            ext ⟨ab, c⟩
            simp only [S3, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
              Finset.mem_image]
            constructor
            · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hne, hnotL⟩
              exact ⟨ab, ⟨⟨ha, hb⟩, hne⟩, c, ⟨hc, hnotL⟩, rfl⟩
            · rintro ⟨ab', ⟨⟨ha, hb⟩, hne⟩, c', ⟨hc, hnotL⟩, hEq⟩
              cases hEq
              exact ⟨⟨⟨ha, hb⟩, hc⟩, hne, hnotL⟩
          rw [hbi, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun ab _ => ?_
            rw [Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).2)]
          · intro ab1 _ ab2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨c1, _, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨c2, _, hEq⟩ := Finset.mem_image.mp hx2
            exact hne (Prod.mk.inj hEq).1.symm
        have hpairs_card : pairs.card = (N0 p).card * ((N0 p).card - 1) := by
          have hbi : pairs = (N0 p).biUnion (fun a => ((N0 p).erase a).image (fun b => (a, b))) := by
            ext ⟨a, b⟩
            simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
              Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨⟨ha, hb⟩, hne⟩
              exact ⟨a, ha, b, ⟨hne.symm, hb⟩, rfl⟩
            · rintro ⟨a', ha', b', ⟨hne, hb'⟩, hEq⟩
              cases hEq
              exact ⟨⟨ha', hb'⟩, hne.symm⟩
          rw [hbi, Finset.card_biUnion]
          · calc
              ∑ a ∈ N0 p, (((N0 p).erase a).image (fun b => (a, b))).card
                  = ∑ a ∈ N0 p, ((N0 p).erase a).card := by
                    refine Finset.sum_congr rfl fun a _ =>
                      Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).2)
              _ = ∑ _a ∈ N0 p, ((N0 p).card - 1) := by
                    refine Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem ha
              _ = (N0 p).card * ((N0 p).card - 1) := by simp
          · intro a1 _ a2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨b1, _, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨b2, _, hEq⟩ := Finset.mem_image.mp hx2
            exact hne (Prod.mk.inj hEq).1.symm
        rw [hS3_eq]
        calc
          (N0 p).card * ((N0 p).card - 1) * ((N0 p).card - 4)
              = pairs.card * ((N0 p).card - 4) := by rw [hpairs_card]
          _ = ∑ _ab ∈ pairs, ((N0 p).card - 4) := by simp
          _ ≤ ∑ ab ∈ pairs, ((N0 p).filter (fun c => c ∉ line[ℝ, ab.1, ab.2])).card := by
                refine Finset.sum_le_sum fun ab _ => ?_
                have hsplit : ((N0 p).filter (fun c => c ∈ line[ℝ, ab.1, ab.2])).card +
                    ((N0 p).filter (fun c => c ∉ line[ℝ, ab.1, ab.2])).card = (N0 p).card := by
                  have hd : Disjoint ((N0 p).filter (fun c => c ∈ line[ℝ, ab.1, ab.2]))
                      ((N0 p).filter (fun c => c ∉ line[ℝ, ab.1, ab.2])) := by
                    rw [Finset.disjoint_left]
                    intro c hc1 hc2
                    exact (Finset.mem_filter.mp hc2).2 (Finset.mem_filter.mp hc1).2
                  have hu : (N0 p).filter (fun c => c ∈ line[ℝ, ab.1, ab.2]) ∪
                      (N0 p).filter (fun c => c ∉ line[ℝ, ab.1, ab.2]) = N0 p := by
                    ext c
                    simp only [Finset.mem_union, Finset.mem_filter]
                    tauto
                  rw [← Finset.card_union_of_disjoint hd, hu]
                have hle4 : ((N0 p).filter (fun c => c ∈ line[ℝ, ab.1, ab.2])).card ≤ 4 := by
                  have hsubV : (N0 p).filter (fun c => c ∈ line[ℝ, ab.1, ab.2]) ⊆
                      V.filter (fun c => c ∈ line[ℝ, ab.1, ab.2]) := by
                    intro c hc
                    obtain ⟨hcN, hcL⟩ := Finset.mem_filter.mp hc
                    exact Finset.mem_filter.mpr ⟨hV0 (Finset.mem_filter.mp hcN).1, hcL⟩
                  exact (Finset.card_le_card hsubV).trans
                    (line_card_le_four_of_nonCollinear hnc ab.1 ab.2)
                omega
      exact hS3_card.trans (Finset.card_le_card hS3_sub)
    have hpoly : (N0 p).card ^ 3 ≤ 2 * ((N0 p).card * ((N0 p).card - 1) * ((N0 p).card - 4)) := by
      have h1 : 1 ≤ (N0 p).card := by omega
      have h4 : 4 ≤ (N0 p).card := by omega
      zify [h1, h4]
      have hm10z : (10 : ℤ) ≤ ((N0 p).card : ℤ) := by exact_mod_cast hm10
      have hquad : (0 : ℤ) ≤ ((N0 p).card : ℤ) * (((N0 p).card : ℤ) - 10) + 8 := by nlinarith
      have hcub : (0 : ℤ) ≤ ((N0 p).card : ℤ) * (((N0 p).card : ℤ) * (((N0 p).card : ℤ) - 10) + 8) :=
        mul_nonneg (by omega) hquad
      linarith
    have hreal : ((N0 p).card : ℝ) ^ 3 ≤ 2 * ((Tof p).card : ℝ) := by
      have hnat2 : (N0 p).card ^ 3 ≤ 2 * (Tof p).card :=
        hpoly.trans (Nat.mul_le_mul_left 2 hnat_lb)
      exact_mod_cast hnat2
    have hcube : (η * (V.card : ℝ)) ^ 3 ≤ ((N0 p).card : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hm_real 3
    linarith [hcube, hreal]
  have hdouble : (∑ t ∈ GoodT, (Wof t).card) = ∑ p ∈ V1, (Tof p).card := by
    simpa [Wof, Tof, Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := GoodT) (t := V1)
        (r := fun t p => line[ℝ, t.1.1, p] ∈ A ∧ line[ℝ, t.1.2, p] ∈ A ∧ line[ℝ, t.2, p] ∈ A)
  have hsum_lb : (η ^ 4 / 2) * (V.card : ℝ) ^ 4 ≤ ∑ t ∈ GoodT, ((Wof t).card : ℝ) := by
    have hcast : (∑ t ∈ GoodT, ((Wof t).card : ℝ)) = ∑ p ∈ V1, ((Tof p).card : ℝ) := by
      exact_mod_cast hdouble
    rw [hcast]
    calc
      (η ^ 4 / 2) * (V.card : ℝ) ^ 4
          = (η * (V.card : ℝ)) * ((η * (V.card : ℝ)) ^ 3 / 2) := by ring
      _ ≤ (V1.card : ℝ) * ((η * (V.card : ℝ)) ^ 3 / 2) :=
          mul_le_mul_of_nonneg_right hV1_size (by positivity)
      _ = ∑ _p ∈ V1, ((η * (V.card : ℝ)) ^ 3 / 2) := by simp
      _ ≤ ∑ p ∈ V1, ((Tof p).card : ℝ) := Finset.sum_le_sum hTof_lb
  have hGoodT_card : (GoodT.card : ℝ) ≤ (V.card : ℝ) ^ 3 := by
    have hsub : GoodT ⊆ (V0 ×ˢ V0) ×ˢ V0 := Finset.filter_subset ..
    have h1 : GoodT.card ≤ V0.card * V0.card * V0.card := by
      simpa [Finset.card_product, mul_assoc] using Finset.card_le_card hsub
    have hV0_le : V0.card ≤ V.card := Finset.card_le_card hV0
    have h2 : GoodT.card ≤ V.card ^ 3 := by
      calc
        GoodT.card ≤ V0.card * V0.card * V0.card := h1
        _ ≤ V.card * V.card * V.card := by gcongr
        _ = V.card ^ 3 := by ring
    exact_mod_cast h2
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by
    have : 0 < η * (V.card : ℝ) := by linarith
    nlinarith
  have hex : ∃ t ∈ GoodT, (η ^ 4 / 2) * (V.card : ℝ) ≤ (Wof t).card := by
    by_contra! hall
    have hGoodT_ne : GoodT.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      rw [hEmpty, Finset.sum_empty] at hsum_lb
      have hpos : 0 < (η ^ 4 / 2) * (V.card : ℝ) ^ 4 := by positivity
      linarith
    have hlt : (∑ t ∈ GoodT, ((Wof t).card : ℝ)) <
        ∑ _t ∈ GoodT, ((η ^ 4 / 2) * (V.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hGoodT_ne hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    have hbound : (GoodT.card : ℝ) * ((η ^ 4 / 2) * (V.card : ℝ)) ≤
        (V.card : ℝ) ^ 3 * ((η ^ 4 / 2) * (V.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hGoodT_card (by positivity)
    have heq : (V.card : ℝ) ^ 3 * ((η ^ 4 / 2) * (V.card : ℝ)) =
        (η ^ 4 / 2) * (V.card : ℝ) ^ 4 := by ring
    linarith
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, htGood, hWcard⟩ := hex
  obtain ⟨htProd, hqnc⟩ := Finset.mem_filter.mp htGood
  obtain ⟨hq12, hq3⟩ := Finset.mem_product.mp htProd
  obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
  refine ⟨q1, q2, q3, hq1, hq2, hq3, hqnc, Wof ((q1, q2), q3), Finset.filter_subset .., hWcard, ?_⟩
  intro p hp
  exact (Finset.mem_filter.mp hp).2

/- Section 3. Unconditional exclusion of algebraic curves of degree at most 3 -/

lemma eval_line_poly (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (F : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F).natDegree ≤
      F.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u F).natDegree ≤ F.totalDegree
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (F.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := by
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ F.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma vanish_on_line_of_four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 3)
    (hS : ∀ p ∈ S, MvPolynomial.eval (fun i => p i) F = 0) :
    ∀ p ∈ L, MvPolynomial.eval (fun i => p i) F = 0 := by
  have hcard : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL
  obtain ⟨⟨a, _, b, _, hne, rfl⟩, _⟩ := hL
  let v : ℝ² := b - a
  let U : Finset ℝ² := S.filter (fun p => p ∈ line[ℝ, a, b])
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) F
  have hparam : ∀ p ∈ U, ∃ t : ℝ, p = a + t • v := fun p hp =>
    mem_line_iff_exists_param.mp (Finset.mem_filter.mp hp).2
  choose τ hτ using hparam
  have hg_zero : g = 0 := by
    by_contra hg0
    let R : Finset ℝ := U.attach.image (fun x => τ x.1 x.2)
    have hR_card : R.card = 4 := by
      have hinj : Function.Injective (fun x : {p // p ∈ U} => τ x.1 x.2) := by
        intro x y hxy
        dsimp only at hxy
        apply Subtype.ext
        rw [hτ x.1 x.2, hτ y.1 y.2, hxy]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      exact hcard
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0]
      rw [Polynomial.IsRoot, eval_line_poly, ← hτ p hp]
      exact hS p (Finset.mem_filter.mp hp).1
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le F a v).trans hd
    omega
  intro p hp
  obtain ⟨t, rfl⟩ := mem_line_iff_exists_param.mp hp
  have hev : g.eval t = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [← eval_line_poly F a v t]
  exact hev

lemma line_linear_form {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ p : ℝ², p ∈ L ↔ α * p 0 + β * p 1 = γ := by
  obtain ⟨⟨a, _, b, _, hne, rfl⟩, _⟩ := hL
  let α : ℝ := b 1 - a 1
  let β : ℝ := -(b 0 - a 0)
  let γ : ℝ := α * a 0 + β * a 1
  have hnz : α ≠ 0 ∨ β ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hne
    apply coords_eq
    · linarith [hboth.2]
    · linarith [hboth.1]
  refine ⟨α, β, γ, hnz, fun p => ?_⟩
  rw [mem_line_iff_exists_param]
  constructor
  · rintro ⟨t, rfl⟩
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β, γ]
    ring
  · intro heq
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := hnz.resolve_left (not_not.mpr hα)
      have hba0 : b 0 - a 0 ≠ 0 := by
        intro h0
        apply hβ
        dsimp [β]
        linarith
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      apply coords_eq
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hba0]
        ring
      · have hp1 : p 1 = a 1 := by
          dsimp [γ] at heq
          simp [hα] at heq
          exact heq.resolve_right hβ
        have hb1 : b 1 = a 1 := by dsimp [α] at hα; linarith
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1, hb1]
    · have hba1 : b 1 - a 1 ≠ 0 := hα
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      apply coords_eq
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have : α * (p 0 - a 0) = (b 0 - a 0) * (p 1 - a 1) := by
          dsimp [α, β, γ] at heq ⊢
          linarith
        have hdiv : (p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) = p 0 - a 0 := by
          field_simp [hba1]
          dsimp [α] at this
          linarith
        rw [hdiv]
        ring
      · simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hba1]
        ring

lemma four_lines_le_three_of_deg_le_three {S : Finset ℝ²} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F ≠ 0) (hd : F.totalDegree ≤ 3)
    (hS : ∀ p ∈ S, MvPolynomial.eval (fun i => p i) F = 0) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ 3 := by
  let A : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
  have hA_card : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  rw [hA_card]
  have hq_ex : ∃ q : ℝ², MvPolynomial.eval (fun i => q i) F ≠ 0 := by
    by_contra! hall
    apply hF
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall (WithLp.toLp 2 x)
  obtain ⟨q, hqF⟩ := hq_ex
  have hform : ∀ L ∈ A, ∃ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ p : ℝ², p ∈ L ↔ α * p 0 + β * p 1 = γ := fun L hL =>
    line_linear_form ((four_lines_finite S).mem_toFinset.mp hL)
  choose α β γ hnz hdesc using hform
  let r : ∀ L ∈ A, ℝ := fun L hL => γ L hL - α L hL * q 0 - β L hL * q 1
  have hr_nz : ∀ L (hL : L ∈ A), r L hL ≠ 0 := by
    intro L hL hr0
    have hqL : q ∈ L := (hdesc L hL q).mpr (by dsimp [r] at hr0; linarith)
    have hvan := vanish_on_line_of_four_points ((four_lines_finite S).mem_toFinset.mp hL) hd hS q hqL
    exact hqF hvan
  let bad1 : Finset ℝ := A.attach.image (fun x => -α x.1 x.2 / β x.1 x.2)
  let bad2 : Finset ℝ := (A.attach ×ˢ A.attach).image (fun xy =>
    -(r xy.1.1 xy.1.2 * α xy.2.1 xy.2.2 - r xy.2.1 xy.2.2 * α xy.1.1 xy.1.2) /
     (r xy.1.1 xy.1.2 * β xy.2.1 xy.2.2 - r xy.2.1 xy.2.2 * β xy.1.1 xy.1.2))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ L (hL : L ∈ A), α L hL + β L hL * s ≠ 0 := by
    intro L hL h0
    by_cases hβ : β L hL = 0
    · rw [hβ, zero_mul, add_zero] at h0
      exact (hnz L hL).elim (fun hα => hα h0) (fun h => h hβ)
    · apply hs1
      refine Finset.mem_image.mpr ⟨⟨L, hL⟩, Finset.mem_attach _ _, ?_⟩
      field_simp [hβ]
      linarith
  let v : ℝ² := WithLp.toLp 2 ![1, s]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (q i) + Polynomial.C (v i) * Polynomial.X) F
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly] at hev
    simp only [zero_smul, add_zero] at hev
    exact hqF hev
  let tval : {L // L ∈ A} → ℝ := fun x => r x.1 x.2 / (α x.1 x.2 + β x.1 x.2 * s)
  have ht_inj : Function.Injective tval := by
    intro x y hxy
    by_contra hne
    have hden1 := hden_nz x.1 x.2
    have hden2 := hden_nz y.1 y.2
    have hcross :
        r x.1 x.2 * (α y.1 y.2 + β y.1 y.2 * s) = r y.1 y.2 * (α x.1 x.2 + β x.1 x.2 * s) :=
      (div_eq_div_iff hden1 hden2).mp hxy
    let C1 : ℝ := r x.1 x.2 * β y.1 y.2 - r y.1 y.2 * β x.1 x.2
    let C0 : ℝ := r x.1 x.2 * α y.1 y.2 - r y.1 y.2 * α x.1 x.2
    have hlin : C1 * s + C0 = 0 := by
      dsimp [C1, C0]
      linarith
    by_cases hC1 : C1 = 0
    · have hC0 : C0 = 0 := by rw [hC1, zero_mul, zero_add] at hlin; exact hlin
      apply hne
      apply Subtype.ext
      ext p
      rw [hdesc x.1 x.2 p, hdesc y.1 y.2 p]
      have hrx := hr_nz x.1 x.2
      have hry := hr_nz y.1 y.2
      have hαeq : r x.1 x.2 * α y.1 y.2 = r y.1 y.2 * α x.1 x.2 := by dsimp [C0] at hC0; linarith
      have hβeq : r x.1 x.2 * β y.1 y.2 = r y.1 y.2 * β x.1 x.2 := by dsimp [C1] at hC1; linarith
      have hγeq : r x.1 x.2 * γ y.1 y.2 = r y.1 y.2 * γ x.1 x.2 := by
        have h1 : γ x.1 x.2 = r x.1 x.2 + α x.1 x.2 * q 0 + β x.1 x.2 * q 1 := by dsimp [r]; ring
        have h2 : γ y.1 y.2 = r y.1 y.2 + α y.1 y.2 * q 0 + β y.1 y.2 * q 1 := by dsimp [r]; ring
        rw [h1, h2]
        linear_combination q 0 * hαeq + q 1 * hβeq
      constructor
      · intro hp
        apply mul_left_cancel₀ hrx
        linear_combination r y.1 y.2 * hp + p 0 * hαeq + p 1 * hβeq - hγeq
      · intro hp
        apply mul_left_cancel₀ hry
        linear_combination r x.1 x.2 * hp - p 0 * hαeq - p 1 * hβeq + hγeq
    · apply hs2
      refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
        ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
      change -C0 / C1 = s
      field_simp [hC1]
      linarith
  let R : Finset ℝ := A.attach.image tval
  have hR_card : R.card = A.card := by
    rw [Finset.card_image_of_injective _ ht_inj, Finset.card_attach]
  have hR_sub : R.val ⊆ h.roots := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    have hmem : q + tval x • v ∈ x.1 := by
      rw [hdesc x.1 x.2]
      have hden := hden_nz x.1 x.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, tval, r]
      have hmul : (γ x.1 x.2 - α x.1 x.2 * q 0 - β x.1 x.2 * q 1) /
          (α x.1 x.2 + β x.1 x.2 * s) * (α x.1 x.2 + β x.1 x.2 * s) =
          γ x.1 x.2 - α x.1 x.2 * q 0 - β x.1 x.2 * q 1 := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact vanish_on_line_of_four_points ((four_lines_finite S).mem_toFinset.mp x.2) hd hS _ hmem
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le F q v).trans hd
  omega

/- Section 4. Main reduction theorem -/

lemma side_avoidance_of_rainbow {V V0 V1 V2 V3 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj01 : Disjoint V0 V1)
    (he00 : (0 : ℝ²) ∈ V0)
    (he10 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V0)
    (he01 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V0)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1)
    {p : ℝ²} (hp : p ∈ V1)
    (hL0 : line[ℝ, (0 : ℝ²), p] ∈ A)
    (hL1 : line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ A) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 := by
  let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hp0_ne : p ≠ (0 : ℝ²) := fun h => Finset.disjoint_left.mp hdisj01 he00 (by rwa [← h])
  have hpe0_ne : p ≠ e0 := fun h => Finset.disjoint_left.mp hdisj01 he10 (by dsimp [e0] at h; rwa [← h])
  have h0_ne_e0 : (0 : ℝ²) ≠ e0 := by
    intro h
    have := congrArg (fun x : ℝ² => x 0) h
    simp [e0] at this
  have h0_ne_e1 : (0 : ℝ²) ≠ e1 := by
    intro h
    have := congrArg (fun x : ℝ² => x 1) h
    simp [e1] at this
  have he0_ne_e1 : e0 ≠ e1 := by
    intro h
    have := congrArg (fun x : ℝ² => x 0) h
    simp [e0, e1] at this
  refine ⟨?_, ?_, ?_⟩
  · intro hp0
    have hp1 : p 1 ≠ 0 := by
      intro hp1
      exact hp0_ne (coords_eq (by simpa using hp0) (by simpa using hp1))
    have he1_mem : e1 ∈ line[ℝ, (0 : ℝ²), p] := by
      rw [mem_line_iff_exists_param]
      refine ⟨1 / p 1, ?_⟩
      apply coords_eq
      · simp [e1, hp0]
      · simp [e1, hp1]
    have hsub : ({(0 : ℝ²), e1} : Finset ℝ²) ⊆ V0.filter (fun q => q ∈ line[ℝ, (0 : ℝ²), p]) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he00, left_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨he01, he1_mem⟩
    have hcard2 : 2 ≤ (V0.filter (fun q => q ∈ line[ℝ, (0 : ℝ²), p])).card := by
      calc
        2 = ({(0 : ℝ²), e1} : Finset ℝ²).card := (Finset.card_pair h0_ne_e1).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hcard1 := (hA _ hL0).2.1
    omega
  · intro hp1
    have hp0 : p 0 ≠ 0 := by
      intro hp0
      exact hp0_ne (coords_eq (by simpa using hp0) (by simpa using hp1))
    have he0_mem : e0 ∈ line[ℝ, (0 : ℝ²), p] := by
      rw [mem_line_iff_exists_param]
      refine ⟨1 / p 0, ?_⟩
      apply coords_eq
      · simp [e0, hp0]
      · simp [e0, hp1]
    have hsub : ({(0 : ℝ²), e0} : Finset ℝ²) ⊆ V0.filter (fun q => q ∈ line[ℝ, (0 : ℝ²), p]) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he00, left_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨he10, he0_mem⟩
    have hcard2 : 2 ≤ (V0.filter (fun q => q ∈ line[ℝ, (0 : ℝ²), p])).card := by
      calc
        2 = ({(0 : ℝ²), e0} : Finset ℝ²).card := (Finset.card_pair h0_ne_e0).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hcard1 := (hA _ hL0).2.1
    omega
  · intro hsum
    have hp1 : p 1 ≠ 0 := by
      intro hp1
      exact hpe0_ne (coords_eq (by simp [e0]; linarith) (by simp [e0, hp1]))
    have he1_mem : e1 ∈ line[ℝ, e0, p] := by
      rw [mem_line_iff_exists_param]
      refine ⟨1 / p 1, ?_⟩
      apply coords_eq
      · simp [e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1 : p 0 - 1 = -p 1 := by linarith
        rw [h1]
        field_simp [hp1]
        ring
      · simp [e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp1]
    have hsub : ({e0, e1} : Finset ℝ²) ⊆ V0.filter (fun q => q ∈ line[ℝ, e0, p]) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he10, left_mem_affineSpan_pair ℝ _ _⟩
      · exact Finset.mem_filter.mpr ⟨he01, he1_mem⟩
    have hcard2 : 2 ≤ (V0.filter (fun q => q ∈ line[ℝ, e0, p])).card := by
      calc
        2 = ({e0, e1} : Finset ℝ²).card := (Finset.card_pair he0_ne_e1).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hcard1 : (V0.filter (fun q => q ∈ line[ℝ, e0, p])).card = 1 := (hA _ hL1).2.1
    omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4.H2 := by
  intro h1 h2 η hη
  obtain ⟨d, c, hc, N1, hstruct⟩ := h1 η hη
  obtain ⟨N2, hcurve⟩ := h2 d c hc
  obtain ⟨K1, hK1⟩ := exists_nat_gt (10 / η)
  obtain ⟨K2, hK2⟩ := exists_nat_gt ((max 3 (N2 * N2) : ℝ) / c)
  refine ⟨max (max N1 K1) (max K2 1), ?_⟩
  intro V V0 V1 V2 V3 hVcard hVnc hV0 hV1 hV2 hV3
    hd01 hd02 hd03 hd12 hd13 hd23 h0s h1s h2s h3s A hA hdeg
  by_contra! hAdense
  have hN1_le : N1 ≤ V.card := (le_max_left N1 K1).trans ((le_max_left _ _).trans hVcard)
  have hK1_le : K1 ≤ V.card := (le_max_right N1 K1).trans ((le_max_left _ _).trans hVcard)
  have hK2_le : K2 ≤ V.card := (le_max_left K2 1).trans ((le_max_right _ _).trans hVcard)
  have h1_le : 1 ≤ V.card := (le_max_right K2 1).trans ((le_max_right _ _).trans hVcard)
  have hVbig : 10 ≤ η * (V.card : ℝ) := by
    have h10 : 10 < (K1 : ℝ) * η := (div_lt_iff₀ hη).mp hK1
    have hKV : (K1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hK1_le
    nlinarith
  have hVsq_gt : (max 3 (N2 * N2) : ℝ) < c * (V.card : ℝ) ^ 2 := by
    have hlt : (max 3 (N2 * N2) : ℝ) < (K2 : ℝ) * c := (div_lt_iff₀ hc).mp hK2
    have hKV : (K2 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hK2_le
    have h1V : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast h1_le
    have hsq : (V.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  obtain ⟨q1, q2, q3, hq1, hq2, hq3, hqnc, W, hWV1, hWcard, hWlines⟩ :=
    extract_focal_triangle hη hVbig hVnc hV0 hV1 hd01 h1s hA hdeg
  obtain ⟨e, he1, he2, he3⟩ := exists_frame_affineEquiv hqnc
  let V' := V.image e
  let V0' := V0.image e
  let V1' := V1.image e
  let V2' := V2.image e
  let V3' := V3.image e
  let W' := W.image e
  let A' := A.image (fun L => L.map e.toAffineMap)
  have hV'_card : V'.card = V.card := Finset.card_image_of_injective V e.injective
  have hV0'_card : V0'.card = V0.card := Finset.card_image_of_injective V0 e.injective
  have hV1'_card : V1'.card = V1.card := Finset.card_image_of_injective V1 e.injective
  have hV2'_card : V2'.card = V2.card := Finset.card_image_of_injective V2 e.injective
  have hV3'_card : V3'.card = V3.card := Finset.card_image_of_injective V3 e.injective
  have hW'_card : W'.card = W.card := Finset.card_image_of_injective W e.injective
  have hA'_card : A'.card = A.card := Finset.card_image_of_injective A (map_affineEquiv_injective e)
  have hdisj_img : ∀ {X Y : Finset ℝ²}, Disjoint X Y → Disjoint (X.image e) (Y.image e) := by
    intro X Y hXY
    rw [Finset.disjoint_left]
    intro p hpX hpY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpX
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hpY
    exact Finset.disjoint_left.mp hXY hx (e.injective hyx ▸ hy)
  have hflt_card : ∀ (U : Finset ℝ²) (L : AffineSubspace ℝ ℝ²),
      ((U.image e).filter (fun p => p ∈ L.map e.toAffineMap)).card =
        (U.filter (fun p => p ∈ L)).card := by
    intro U L
    have heq : (U.image e).filter (fun p => p ∈ L.map e.toAffineMap) =
        (U.filter (fun p => p ∈ L)).image e := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxL⟩
        exact ⟨x, ⟨hx, (mem_map_affineEquiv_iff e L x).mp hxL⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxL⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (mem_map_affineEquiv_iff e L x).mpr hxL⟩
    rw [heq, Finset.card_image_of_injective _ e.injective]
  have hA' : ∀ L' ∈ A', L' ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧
      (V0'.filter (fun p => p ∈ L')).card = 1 ∧
      (V1'.filter (fun p => p ∈ L')).card = 1 ∧
      (V2'.filter (fun p => p ∈ L')).card = 1 ∧
      (V3'.filter (fun p => p ∈ L')).card = 1 := by
    intro L' hL'
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hL'
    obtain ⟨h4, hc0, hc1, hc2, hc3⟩ := hA L hLA
    exact ⟨linesWithPointsFor_map_affineEquiv e h4,
      (hflt_card V0 L).trans hc0, (hflt_card V1 L).trans hc1,
      (hflt_card V2 L).trans hc2, (hflt_card V3 L).trans hc3⟩
  have hdeg' : ∀ p' ∈ V0' ∪ V1' ∪ V2' ∪ V3',
      η * (V'.card : ℝ) ≤ (A'.filter (fun L' => p' ∈ L')).card := by
    intro p' hp'
    have hp_ex : ∃ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, e p = p' := by
      simp only [V0', V1', V2', V3', Finset.mem_union, Finset.mem_image] at hp' ⊢
      rcases hp' with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨p, Or.inl (Or.inl (Or.inl hp)), rfl⟩
      · exact ⟨p, Or.inl (Or.inl (Or.inr hp)), rfl⟩
      · exact ⟨p, Or.inl (Or.inr hp), rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hp_ex
    have heq : A'.filter (fun L' => e p ∈ L') =
        (A.filter (fun L => p ∈ L)).image (fun L => L.map e.toAffineMap) := by
      ext L'
      simp only [A', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨L, hLA, rfl⟩, hpL⟩
        exact ⟨L, ⟨hLA, (mem_map_affineEquiv_iff e L p).mp hpL⟩, rfl⟩
      · rintro ⟨L, ⟨hLA, hpL⟩, rfl⟩
        exact ⟨⟨L, hLA, rfl⟩, (mem_map_affineEquiv_iff e L p).mpr hpL⟩
    rw [heq, Finset.card_image_of_injective _ (map_affineEquiv_injective e), hV'_card]
    exact hdeg p hp
  have hW'_lines : ∀ p' ∈ W', p' 0 ≠ 0 ∧ p' 1 ≠ 0 ∧ p' 0 + p' 1 ≠ 1 ∧
      line[ℝ, (0 : ℝ²), p'] ∈ A' ∧
      line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p'] ∈ A' ∧
      line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p'] ∈ A' := by
    intro p' hp'
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hL1, hL2, hL3⟩ := hWlines p hpW
    have hL0' : line[ℝ, (0 : ℝ²), e p] ∈ A' := by
      rw [← he1, ← map_line_affineEquiv]
      exact Finset.mem_image_of_mem _ hL1
    have hL1' : line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), e p] ∈ A' := by
      rw [← he2, ← map_line_affineEquiv]
      exact Finset.mem_image_of_mem _ hL2
    have hL2' : line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), e p] ∈ A' := by
      rw [← he3, ← map_line_affineEquiv]
      exact Finset.mem_image_of_mem _ hL3
    have havoid := side_avoidance_of_rainbow (hdisj_img hd01)
      (he1 ▸ Finset.mem_image_of_mem e hq1)
      (he2 ▸ Finset.mem_image_of_mem e hq2)
      (he3 ▸ Finset.mem_image_of_mem e hq3)
      hA' (Finset.mem_image_of_mem e (hWV1 hpW)) hL0' hL1'
    exact ⟨havoid.1, havoid.2.1, havoid.2.2, hL0', hL1', hL2'⟩
  have hV'nc : NonCollinearFor 5 (V' : Set ℝ²) := by
    rw [Finset.coe_image]
    exact nonCollinearFor_image_affineEquiv e hVnc
  obtain ⟨F, hF0, hFdeg, hAF_card⟩ := hstruct V' V0' V1' V2' V3' W'
    (by omega) hV'nc
    (Finset.image_subset_image hV0) (Finset.image_subset_image hV1)
    (Finset.image_subset_image hV2) (Finset.image_subset_image hV3)
    (Finset.image_subset_image hWV1)
    (hdisj_img hd01) (hdisj_img hd02) (hdisj_img hd03)
    (hdisj_img hd12) (hdisj_img hd13) (hdisj_img hd23)
    (he1 ▸ Finset.mem_image_of_mem e hq1)
    (he2 ▸ Finset.mem_image_of_mem e hq2)
    (he3 ▸ Finset.mem_image_of_mem e hq3)
    (by simpa [hV'_card, hV0'_card] using h0s)
    (by simpa [hV'_card, hV1'_card] using h1s)
    (by simpa [hV'_card, hV2'_card] using h2s)
    (by simpa [hV'_card, hV3'_card] using h3s)
    (by simpa [hV'_card, hW'_card] using hWcard)
    A' (by simpa [hV'_card, hA'_card] using hAdense) hA' hdeg' hW'_lines
  let SF : Finset ℝ² := V'.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)
  let AF : Finset (AffineSubspace ℝ ℝ²) :=
    A'.filter (fun L => ∀ p ∈ V', p ∈ L → MvPolynomial.eval (fun i => p i) F = 0)
  have hAF_sub : ∀ L ∈ AF, L ∈ linesWithPointsFor 4 (SF : Set ℝ²) := by
    intro L hL
    obtain ⟨hLA, hLF⟩ := Finset.mem_filter.mp hL
    refine line_mem_four_of_subset (Finset.filter_subset ..) (hA' L hLA).1 ?_
    intro p hp
    obtain ⟨hpV, hpL⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpV, hLF p hpV hpL⟩
  have hAF_le_ncard : AF.card ≤ (linesWithPointsFor 4 (SF : Set ℝ²)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite SF)]
    exact Finset.card_le_card fun L hL => (four_lines_finite SF).mem_toFinset.mpr (hAF_sub L hL)
  have hncard_lb : c * (V.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (SF : Set ℝ²)).ncard : ℝ) := by
    rw [← hV'_card]
    exact hAF_card.trans (by exact_mod_cast hAF_le_ncard)
  by_cases hdeg3 : F.totalDegree ≤ 3
  · have hle3 : (linesWithPointsFor 4 (SF : Set ℝ²)).ncard ≤ 3 :=
      four_lines_le_three_of_deg_le_three hF0 hdeg3 fun p hp => (Finset.mem_filter.mp hp).2
    have hle3_real : ((linesWithPointsFor 4 (SF : Set ℝ²)).ncard : ℝ) ≤ 3 := by exact_mod_cast hle3
    have h3_lt : (3 : ℝ) < c * (V.card : ℝ) ^ 2 :=
      (le_max_left (3 : ℝ) (N2 * N2 : ℝ)).trans_lt (by simpa using hVsq_gt)
    linarith
  · have hdeg4 : 4 ≤ F.totalDegree := by omega
    by_cases hSF_big : N2 ≤ SF.card
    · have hSF_nc : NonCollinearFor 5 (SF : Set ℝ²) :=
        hV'nc.subset (Finset.coe_subset.mpr (Finset.filter_subset ..))
      have hlt := hcurve SF hSF_big hSF_nc F hF0 hdeg4 hFdeg
        fun p hp => (Finset.mem_filter.mp hp).2
      have hSF_le : (SF.card : ℝ) ≤ (V.card : ℝ) := by
        rw [← hV'_card]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset ..)
      have hsq_le : c * (SF.card : ℝ) ^ 2 ≤ c * (V.card : ℝ) ^ 2 := by
        gcongr
      linarith
    · have hSF_lt : SF.card < N2 := by omega
      have hpair := pair_bound hAF_sub
      have hAF_le_sq : AF.card ≤ N2 * N2 := by
        have h1 : AF.card ≤ SF.card * SF.card := by
          have := hpair.trans (Nat.mul_le_mul_left SF.card (Nat.sub_le SF.card 1))
          omega
        exact h1.trans (Nat.mul_le_mul hSF_lt.le hSF_lt.le)
      have hAF_real : (AF.card : ℝ) ≤ (N2 * N2 : ℝ) := by exact_mod_cast hAF_le_sq
      have hN2_lt : (N2 * N2 : ℝ) < c * (V.card : ℝ) ^ 2 :=
        (le_max_right (3 : ℝ) (N2 * N2 : ℝ)).trans_lt (by simpa using hVsq_gt)
      rw [hV'_card] at hAF_card
      linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R2
