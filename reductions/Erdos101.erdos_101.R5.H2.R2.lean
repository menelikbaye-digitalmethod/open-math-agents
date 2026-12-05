import OMAReductions.R_Erdos101_erdos_101_R5
import Mathlib.Algebra.MvPolynomial.Polynomial

-- Reduction Erdos101.erdos_101.R5.H2.R2 of step Erdos101.erdos_101.R5.H2
-- Credit: @Dolcruz

/-!
# Affine-normalized focal three-web curve capture and unconditional cubic exclusion

This reduction attacks `Erdos101.erdos_101.R5.H2` (regularized focal-triangle three-web sparsity)
in three unconditional stages proved in `main`:

1. **Explicit affine frame normalization**: Given any non-collinear focal triangle `(q1, q2, q3)`
   in `V`, we construct an explicit affine equivalence `e : ℝ² ≃ᵃ[ℝ] ℝ²` sending `(q1, q2, q3)`
   to the standard frame `((0, 0), (1, 0), (0, 1))`. Transporting `(V, W)` by `e` preserves
   `NonCollinearFor 5`, all four-point lines, the three pairwise disjoint linear-sized focal
   pencils, and linear four-point-line degree on `W`, while the side-avoidance hypotheses become
   the explicit coordinate non-vanishing conditions `p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1`.

2. **Quadratic four-point-line density extraction**: Double-counting incidences `(p, L)` with
   `p ∈ W` and `L ∈ linesWithPointsFor 4 V` shows unconditionally that if `|W| ≥ η |V|` and
   every `p ∈ W` lies on at least `η |V|` four-point lines of `V`, then `V` supports at least
   `(η² / 4) |V|²` four-point lines.

3. **Unconditional low-degree curve exclusion (`deg F ≤ 3`)**: Using univariate restriction along
   lines and a generic transversal line through a non-zero point of `F`, any nonzero polynomial
   `F ∈ ℝ[X, Y]` of total degree at most `3` supports at most `3` four-point lines.

This splits `Erdos101.erdos_101.R5.H2` cleanly into:
- `H1`: bounded-degree algebraic curve capture for affine-normalized focal-triangle three-web
  configurations carrying quadratically many four-point lines, and
- `H2`: subquadratic four-point-line sparsity on algebraic curves of degree `4 ≤ deg F ≤ d`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5
  (four_lines_finite four_points line_through line_mem_four_of_subset pair_bound)

/-- Bounded-degree algebraic curve concentration for affine-normalized focal-triangle three-web
configurations: given `(V, W)` with standard focal triangle `(0, 0), (1, 0), (0, 1) ∈ V`,
`W ⊆ V` off all three sides with pairwise disjoint linear-sized focal pencils, linear degree on
`W`, and a quadratic family `L4` of four-point lines of `V`, some nonzero bounded-degree
polynomial vanishes on all four points of quadratically many lines of `L4`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      (0 : ℝ²) ∈ V →
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V →
      η * (V.card : ℝ) ≤ W.card →
      (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
        line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      Disjoint (W.image (fun p => line[ℝ, (0 : ℝ²), p]))
        (W.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p])) →
      Disjoint (W.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p]))
        (W.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p])) →
      Disjoint (W.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p]))
        (W.image (fun p => line[ℝ, (0 : ℝ²), p])) →
      η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, (0 : ℝ²), p])).card →
      η * (V.card : ℝ) ≤
        (W.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p])).card →
      η * (V.card : ℝ) ≤
        (W.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p])).card →
      ∀ L4 : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (η ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ L4.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (V.card : ℝ) ^ 2 ≤
            (L4.filter (fun L => ∀ p ∈ V, p ∈ L →
              MvPolynomial.eval (fun i => p i) F = 0)).card

/-- Higher-degree algebraic curve four-point-line sparsity: for every degree bound `d` and
density `c > 0`, any sufficiently large point set `S` with `NonCollinearFor 5 S` lying on the
zero locus of a nonzero polynomial of degree `4 ≤ deg F ≤ d` determines fewer than `c |S|²`
four-point lines. -/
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


/- Section 2. Standard-frame side avoidance and quadratic four-point-line density -/

lemma side_avoidance_of_frame {p : ℝ²}
    (h12 : p ∉ line[ℝ, (0 : ℝ²), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)])
    (h23 : p ∉ line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)])
    (h31 : p ∉ line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (0 : ℝ²)]) :
    p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 := by
  let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · intro hp0
    apply h31
    rw [mem_line_iff_exists_param]
    refine ⟨1 - p 1, coords_eq ?_ ?_⟩
    · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hp0]
    · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  · intro hp1
    apply h12
    rw [mem_line_iff_exists_param]
    refine ⟨p 0, coords_eq ?_ ?_⟩
    · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hp1]
  · intro hp01
    apply h23
    rw [mem_line_iff_exists_param]
    refine ⟨p 1, coords_eq ?_ ?_⟩
    · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
      linarith
    · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma quad_lines_of_linear_deg {V W : Finset ℝ²} {η : ℝ} (hη : 0 < η)
    (hWV : W ⊆ V) (hW_sz : η * (V.card : ℝ) ≤ W.card)
    (hdeg : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (η ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ ((four_lines_finite V).toFinset).card := by
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite V).toFinset
  have hdouble : (∑ p ∈ W, (L4.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := W) (t := L4) (r := fun p L => p ∈ L)
  have hlower : (W.card : ℝ) * (η * (V.card : ℝ)) ≤
      ∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ) := by
    calc
      (W.card : ℝ) * (η * (V.card : ℝ)) = ∑ _p ∈ W, (η * (V.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨A, hA_sz, hA⟩ := hdeg p hp
        have hsub : A ⊆ L4.filter (fun L => p ∈ L) := by
          intro L hL
          exact Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr (hA L hL).2, (hA L hL).1⟩
        exact hA_sz.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hupper : ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card ≤ 4 * L4.card := by
    calc
      ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card ≤ ∑ _L ∈ L4, 4 := by
        refine Finset.sum_le_sum fun L hL => ?_
        have hL4 : L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
          (Set.Finite.mem_toFinset _).mp hL
        have hsub : W.filter (fun p => p ∈ L) ⊆ V.filter (fun p => p ∈ L) :=
          Finset.filter_subset_filter _ hWV
        exact (Finset.card_le_card hsub).trans (four_points hL4).le
      _ = 4 * L4.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble_r : (∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ)) =
      ∑ L ∈ L4, ((W.filter (fun p => p ∈ L)).card : ℝ) := by
    exact_mod_cast hdouble
  have hupper_r : (∑ L ∈ L4, ((W.filter (fun p => p ∈ L)).card : ℝ)) ≤ 4 * (L4.card : ℝ) := by
    exact_mod_cast hupper
  have hsq : η ^ 2 * (V.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (η * (V.card : ℝ)) := by
    have hnonneg : 0 ≤ η * (V.card : ℝ) := by positivity
    calc
      η ^ 2 * (V.card : ℝ) ^ 2 = (η * (V.card : ℝ)) * (η * (V.card : ℝ)) := by ring
      _ ≤ (W.card : ℝ) * (η * (V.card : ℝ)) := mul_le_mul_of_nonneg_right hW_sz hnonneg
  linarith

lemma pencil_image_eq (e : ℝ² ≃ᵃ[ℝ] ℝ²) (W : Finset ℝ²) (q : ℝ²) :
    (W.image e).image (fun p => line[ℝ, e q, p]) =
      (W.image (fun p => line[ℝ, q, p])).image (fun L => L.map e.toAffineMap) := by
  ext L
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨p', ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨line[ℝ, q, p], ⟨p, hp, rfl⟩, map_line_affineEquiv e q p⟩
  · rintro ⟨L0, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨e p, ⟨p, hp, rfl⟩, (map_line_affineEquiv e q p).symm⟩

lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (hd : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hys hyt
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hys
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hyt
  exact Finset.disjoint_left.mp hd ha (hf hba ▸ hb)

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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5.H2 := by
  intro h1 h2 η hη
  obtain ⟨d, c, hc, N1, hstruct⟩ := h1 η hη
  obtain ⟨N2, hcurve⟩ := h2 d c hc
  obtain ⟨K, hK⟩ := exists_nat_gt ((max 3 (N2 * N2) : ℝ) / c)
  refine ⟨max (max N1 K) 1, ?_⟩
  intro V W hVN hWV hnc q1 q2 q3 hq1 hq2 hq3 hqnc hWprop
    hd12 hd23 hd31 hp1_sz hp2_sz hp3_sz hWdeg
  by_contra! hW_ge
  have hN1_le : N1 ≤ V.card := (le_max_left N1 K).trans ((le_max_left _ _).trans hVN)
  have hK_le : K ≤ V.card := (le_max_right N1 K).trans ((le_max_left _ _).trans hVN)
  have h1_le : 1 ≤ V.card := (le_max_right _ _).trans hVN
  obtain ⟨e, he1, he2, he3⟩ := exists_frame_affineEquiv hqnc
  let V' : Finset ℝ² := V.image e
  let W' : Finset ℝ² := W.image e
  have hV'_card : V'.card = V.card := Finset.card_image_of_injective V e.injective
  have hW'_card : W'.card = W.card := Finset.card_image_of_injective W e.injective
  have hW'V' : W' ⊆ V' := Finset.image_subset_image hWV
  have hV'_nc : NonCollinearFor 5 (V' : Set ℝ²) := by
    simpa [V', Finset.coe_image] using nonCollinearFor_image_affineEquiv e hnc
  have he00 : (0 : ℝ²) ∈ V' := he1 ▸ Finset.mem_image_of_mem e hq1
  have he10 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V' :=
    he2 ▸ Finset.mem_image_of_mem e hq2
  have he01 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V' :=
    he3 ▸ Finset.mem_image_of_mem e hq3
  have hW'_prop : ∀ p ∈ W', p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
      line[ℝ, (0 : ℝ²), p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧
      line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) ∧
      line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
    intro p hp
    obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hs12, hs23, hs31, hr1, hr2, hr3⟩ := hWprop u huW
    have hns12 : e u ∉ line[ℝ, (0 : ℝ²), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
      intro hmem
      rw [← he1, ← he2, ← map_line_affineEquiv e q1 q2, mem_map_affineEquiv_iff] at hmem
      exact hs12 hmem
    have hns23 : e u ∉ line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
      intro hmem
      rw [← he2, ← he3, ← map_line_affineEquiv e q2 q3, mem_map_affineEquiv_iff] at hmem
      exact hs23 hmem
    have hns31 : e u ∉ line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), (0 : ℝ²)] := by
      intro hmem
      rw [← he3, ← he1, ← map_line_affineEquiv e q3 q1, mem_map_affineEquiv_iff] at hmem
      exact hs31 hmem
    obtain ⟨hc0, hc1, hc01⟩ := side_avoidance_of_frame hns12 hns23 hns31
    have hmr1 : line[ℝ, (0 : ℝ²), e u] ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
      rw [← he1, ← map_line_affineEquiv e q1 u]
      exact linesWithPointsFor_map_affineEquiv e hr1
    have hmr2 : line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), e u] ∈
        linesWithPointsFor 4 (V' : Set ℝ²) := by
      rw [← he2, ← map_line_affineEquiv e q2 u]
      exact linesWithPointsFor_map_affineEquiv e hr2
    have hmr3 : line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), e u] ∈
        linesWithPointsFor 4 (V' : Set ℝ²) := by
      rw [← he3, ← map_line_affineEquiv e q3 u]
      exact linesWithPointsFor_map_affineEquiv e hr3
    exact ⟨hc0, hc1, hc01, hmr1, hmr2, hmr3⟩
  have hP1_eq : W'.image (fun p => line[ℝ, (0 : ℝ²), p]) =
      (W.image (fun p => line[ℝ, q1, p])).image (fun L => L.map e.toAffineMap) := by
    rw [← he1]; exact pencil_image_eq e W q1
  have hP2_eq : W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p]) =
      (W.image (fun p => line[ℝ, q2, p])).image (fun L => L.map e.toAffineMap) := by
    rw [← he2]; exact pencil_image_eq e W q2
  have hP3_eq : W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p]) =
      (W.image (fun p => line[ℝ, q3, p])).image (fun L => L.map e.toAffineMap) := by
    rw [← he3]; exact pencil_image_eq e W q3
  have hmap_inj := map_affineEquiv_injective e
  have hd12' : Disjoint (W'.image (fun p => line[ℝ, (0 : ℝ²), p]))
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p])) := by
    rw [hP1_eq, hP2_eq]; exact disjoint_image_of_inj hmap_inj hd12
  have hd23' : Disjoint
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p]))
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p])) := by
    rw [hP2_eq, hP3_eq]; exact disjoint_image_of_inj hmap_inj hd23
  have hd31' : Disjoint
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p]))
      (W'.image (fun p => line[ℝ, (0 : ℝ²), p])) := by
    rw [hP3_eq, hP1_eq]; exact disjoint_image_of_inj hmap_inj hd31
  have hp1_sz' : η * (V'.card : ℝ) ≤ (W'.image (fun p => line[ℝ, (0 : ℝ²), p])).card := by
    rw [hV'_card, hP1_eq, Finset.card_image_of_injective _ hmap_inj]; exact hp1_sz
  have hp2_sz' : η * (V'.card : ℝ) ≤
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p])).card := by
    rw [hV'_card, hP2_eq, Finset.card_image_of_injective _ hmap_inj]; exact hp2_sz
  have hp3_sz' : η * (V'.card : ℝ) ≤
      (W'.image (fun p => line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p])).card := by
    rw [hV'_card, hP3_eq, Finset.card_image_of_injective _ hmap_inj]; exact hp3_sz
  have hW'_deg : ∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V'.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V' : Set ℝ²) := by
    intro p hp
    obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨A, hA_sz, hA⟩ := hWdeg u huW
    refine ⟨A.image (fun L => L.map e.toAffineMap), ?_, ?_⟩
    · rw [hV'_card, Finset.card_image_of_injective _ hmap_inj]; exact hA_sz
    · intro L hL
      obtain ⟨L0, hL0, rfl⟩ := Finset.mem_image.mp hL
      exact ⟨(mem_map_affineEquiv_iff e L0 u).mpr (hA L0 hL0).1,
        linesWithPointsFor_map_affineEquiv e (hA L0 hL0).2⟩
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite V').toFinset
  have hL4_mem : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (V' : Set ℝ²) := fun L hL =>
    (Set.Finite.mem_toFinset _).mp hL
  have hL4_dense : (η ^ 2 / 4) * (V'.card : ℝ) ^ 2 ≤ L4.card :=
    quad_lines_of_linear_deg hη hW'V' (by rw [hV'_card, hW'_card]; exact hW_ge) hW'_deg
  obtain ⟨F, hF0, hFdeg, hAF_card⟩ := hstruct V' W' (by omega) hW'V' hV'_nc
    he00 he10 he01 (by rw [hV'_card, hW'_card]; exact hW_ge)
    hW'_prop hd12' hd23' hd31' hp1_sz' hp2_sz' hp3_sz' L4 hL4_mem hL4_dense
  let SF : Finset ℝ² := V'.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)
  let AF : Finset (AffineSubspace ℝ ℝ²) :=
    L4.filter (fun L => ∀ p ∈ V', p ∈ L → MvPolynomial.eval (fun i => p i) F = 0)
  have hAF_sub : ∀ L ∈ AF, L ∈ linesWithPointsFor 4 (SF : Set ℝ²) := by
    intro L hL
    obtain ⟨hL4, hLF⟩ := Finset.mem_filter.mp hL
    have hLfour : L ∈ linesWithPointsFor 4 (V' : Set ℝ²) := hL4_mem L hL4
    have hsub_pts : V'.filter (fun p => p ∈ L) ⊆ SF := fun p hp => by
      obtain ⟨hpV, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpV, hLF p hpV hpL⟩
    exact line_mem_four_of_subset (Finset.filter_subset ..) hLfour hsub_pts
  have hAF_le_ncard : AF.card ≤ (linesWithPointsFor 4 (SF : Set ℝ²)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite SF)]
    exact Finset.card_le_card fun L hL =>
      (Set.Finite.mem_toFinset _).mpr (hAF_sub L hL)
  have hVsq_gt : (max 3 (N2 * N2) : ℝ) < c * (V.card : ℝ) ^ 2 := by
    have hlt : (max 3 (N2 * N2) : ℝ) < (K : ℝ) * c := (div_lt_iff₀ hc).mp hK
    have hKV : (K : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hK_le
    have h1V : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast h1_le
    have hVsq : (V.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1V
    have hKVc : (K : ℝ) * c ≤ c * (V.card : ℝ) ^ 2 := by
      calc
        (K : ℝ) * c ≤ (V.card : ℝ) * c := mul_le_mul_of_nonneg_right hKV hc.le
        _ ≤ (V.card : ℝ) ^ 2 * c := mul_le_mul_of_nonneg_right hVsq hc.le
        _ = c * (V.card : ℝ) ^ 2 := mul_comm _ _
    exact hlt.trans_le hKVc
  by_cases hdeg3 : F.totalDegree ≤ 3
  · have hle3 : (linesWithPointsFor 4 (SF : Set ℝ²)).ncard ≤ 3 :=
      four_lines_le_three_of_deg_le_three hF0 hdeg3 fun p hp => (Finset.mem_filter.mp hp).2
    have hAF_le3 : (AF.card : ℝ) ≤ 3 := by exact_mod_cast hAF_le_ncard.trans hle3
    have h3_lt : (3 : ℝ) < c * (V.card : ℝ) ^ 2 :=
      (le_max_left (3 : ℝ) (N2 * N2 : ℝ)).trans_lt (by simpa using hVsq_gt)
    rw [hV'_card] at hAF_card
    linarith
  · have hdeg4 : 4 ≤ F.totalDegree := by omega
    by_cases hSF_big : N2 ≤ SF.card
    · have hSF_nc : NonCollinearFor 5 (SF : Set ℝ²) := by
        intro t ht hfin hcard hcol
        exact hV'_nc t (ht.trans (by exact_mod_cast Finset.filter_subset ..)) hfin hcard hcol
      have hAF_real : (AF.card : ℝ) ≤ ((linesWithPointsFor 4 (SF : Set ℝ²)).ncard : ℝ) := by
        exact_mod_cast hAF_le_ncard
      have hlt := hcurve SF hSF_big hSF_nc F hF0 hdeg4 hFdeg
        fun p hp => (Finset.mem_filter.mp hp).2
      have hSF_le : (SF.card : ℝ) ≤ (V.card : ℝ) := by
        rw [← hV'_card]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset ..)
      have hsq_le : c * (SF.card : ℝ) ^ 2 ≤ c * (V.card : ℝ) ^ 2 := by gcongr
      rw [hV'_card] at hAF_card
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

end OMA.R_Erdos101_erdos_101_R5_H2_R2
