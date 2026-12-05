import OMAReductions.R_mo_466455_R1

/-!
# Rigidity of 3-dimensional tetrahedra from edge lengths

For any full-dimensional convex polyhedron in `ℝ^3` with at most `4` vertices:
1. Nonempty interior forces the affine span of the vertices to be all of `ℝ^3`, so `n = 4`
   and the three edge vectors from vertex `0` form a basis of `ℝ^3`.
2. Using dual linear functionals via Riesz representation, every pair of distinct vertices is
   the unique maximizer set of a nonzero linear functional, so every pair `i ≠ j` is an edge.
3. Consequently all pairwise distances between corresponding vertices agree, so the linear map
   matching the two vertex bases is orthogonal and extends to a global Euclidean isometry
   carrying `convexHull ℝ (Set.range v)` onto `convexHull ℝ (Set.range w)`.

Credit: @IvanWest33
-/

namespace OMA.MO466455Tetrahedron

open OMA.S_mo_466455
open scoped BigOperators

private lemma affineSpan_eq_top_of_hasVertices {n : ℕ} {v : Fin n → Space} (hv : HasVertices v) :
    affineSpan ℝ (Set.range v) = ⊤ := by
  obtain ⟨x, hx⟩ := hv.2.1
  let S : AffineSubspace ℝ Space := affineSpan ℝ (Set.range v)
  have hsub : convexHull ℝ (Set.range v) ⊆ (S : Set Space) :=
    convexHull_min (subset_affineSpan ℝ (Set.range v)) S.convex
  have hxS : x ∈ interior (S : Set Space) := interior_mono hsub hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxS)
  have hx_mem : x ∈ S := interior_subset hxS
  ext y
  simp only [AffineSubspace.mem_top, iff_true]
  set t : ℝ := (r / 2) / (‖y - x‖ + 1)
  have ht_pos : 0 < t := by positivity
  have hdist : dist (t • (y - x) + x) x < r := by
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : ‖y - x‖ < ‖y - x‖ + 1 := lt_add_one _
    have h2 : t * ‖y - x‖ < t * (‖y - x‖ + 1) := mul_lt_mul_of_pos_left h1 ht_pos
    have h3 : t * (‖y - x‖ + 1) = r / 2 := by
      dsimp [t]
      field_simp
    linarith
  have hz_mem : t • (y - x) + x ∈ S := hball (Metric.mem_ball.mpr hdist)
  have hdir1 : t • (y - x) ∈ S.direction := by
    have hsub_mem := AffineSubspace.vsub_mem_direction hz_mem hx_mem
    simpa [vsub_eq_sub] using hsub_mem
  have hdir2 : y - x ∈ S.direction := by
    have h := S.direction.smul_mem t⁻¹ hdir1
    rwa [inv_smul_smul₀ ht_pos.ne'] at h
  have hy_mem := AffineSubspace.vadd_mem_of_mem_direction hdir2 hx_mem
  simpa [vadd_eq_add] using hy_mem

private lemma vectorSpan_eq_top_of_hasVertices {n : ℕ} {v : Fin n → Space} (hv : HasVertices v) :
    vectorSpan ℝ (Set.range v) = ⊤ := by
  have h := affineSpan_eq_top_of_hasVertices hv
  rw [← direction_affineSpan, h, AffineSubspace.direction_top]

private lemma eq_four_of_hasVertices_le_four {n : ℕ} {v : Fin n → Space}
    (hv : HasVertices v) (hn : n ≤ 4) : n = 4 := by
  have hn0 : 0 < n := by
    by_contra h
    have hn_eq : n = 0 := by omega
    subst hn_eq
    obtain ⟨x, hx⟩ := hv.2.1
    have hx' : x ∈ convexHull ℝ (Set.range v) := interior_subset hx
    rw [Set.range_eq_empty_iff.mpr inferInstance, convexHull_empty] at hx'
    exact hx'
  let i0 : Fin n := ⟨0, hn0⟩
  let S : Set Space := Set.range (fun i : {i : Fin n // i ≠ i0} => v i.1 - v i0)
  have hle : vectorSpan ℝ (Set.range v) ≤ Submodule.span ℝ S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have hmem : ∀ c : Fin n, v c - v i0 ∈ Submodule.span ℝ S := by
      intro c
      by_cases hc : c = i0
      · subst hc; simp
      · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    have heq : v a -ᵥ v b = (v a - v i0) - (v b - v i0) := by
      simp [vsub_eq_sub]
    dsimp only
    rw [heq]
    exact Submodule.sub_mem _ (hmem a) (hmem b)
  rw [vectorSpan_eq_top_of_hasVertices hv, top_le_iff] at hle
  have hcard : 3 ≤ Fintype.card {i : Fin n // i ≠ i0} := by
    have hfr : Module.finrank ℝ Space = 3 := by simp [Space]
    have h1 : Module.finrank ℝ Space ≤ Fintype.card {i : Fin n // i ≠ i0} := by
      calc Module.finrank ℝ Space
          = Module.finrank ℝ (⊤ : Submodule ℝ Space) := (finrank_top ℝ Space).symm
        _ = Module.finrank ℝ (Submodule.span ℝ S) := by rw [hle]
        _ ≤ (Set.toFinset S).card := finrank_span_le_card S
        _ ≤ Fintype.card {i : Fin n // i ≠ i0} := by
            have htf : S.toFinset =
                Finset.univ.image (fun i : {i : Fin n // i ≠ i0} => v i.1 - v i0) := by
              ext x
              simp [S]
            rw [htf]
            exact Finset.card_image_le.trans (by simp)
    omega
  have hcard_eq : Fintype.card {i : Fin n // i ≠ i0} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {i : Fin n // i = i0} = 1 := Fintype.card_unique
    omega
  omega

private noncomputable def tetBasis {v : Fin 4 → Space} (hv : HasVertices v) :
    Module.Basis (Fin 3) ℝ Space := by
  let e : Fin 3 → Space := fun k => v k.succ - v 0
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    rw [← vectorSpan_eq_top_of_hasVertices hv, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have hmem : ∀ c : Fin 4, v c - v 0 ∈ Submodule.span ℝ (Set.range e) := by
      intro c
      refine Fin.cases ?_ (fun k => Submodule.subset_span ⟨k, rfl⟩) c
      simp
    have heq : v a -ᵥ v b = (v a - v 0) - (v b - v 0) := by simp [vsub_eq_sub]
    dsimp only
    rw [heq]
    exact Submodule.sub_mem _ (hmem a) (hmem b)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Space := by simp [Space]
  exact basisOfTopLeSpanOfCardEqFinrank e hspan hcard

private lemma tetBasis_apply {v : Fin 4 → Space} (hv : HasVertices v) (k : Fin 3) :
    tetBasis hv k = v k.succ - v 0 := by
  simp [tetBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

private lemma edge_of_ne_tet {v : Fin 4 → Space} (hv : HasVertices v) {i j : Fin 4}
    (hij : i ≠ j) : Edge v i j := by
  refine ⟨hij, ?_⟩
  let bv := tetBasis hv
  let f : Fin 4 → ℝ := fun r => if r = i ∨ r = j then 1 else 0
  let φ : Space →ₗ[ℝ] ℝ := bv.constr ℝ (fun k => f k.succ - f 0)
  have hφ : ∀ r : Fin 4, φ (v r - v 0) = f r - f 0 := by
    intro r
    refine Fin.cases ?_ (fun k => ?_) r
    · simp
    · rw [← tetBasis_apply hv k]
      simp [φ, bv]
  let u : Space := (InnerProductSpace.toDual ℝ Space).symm φ.toContinuousLinearMap
  have hu_apply : ∀ x : Space, inner ℝ u x = φ x := fun x => by
    simp [u]
  have hu_ne : u ≠ 0 := by
    have hex : ∃ r : Fin 4, r ≠ i ∧ r ≠ j := by
      have hlt : ({i, j} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
        have hle : ({i, j} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact ⟨r, hr.1, hr.2⟩
    obtain ⟨r2, hr2i, hr2j⟩ := hex
    intro hu0
    have h0 : φ (v i - v r2) = 0 := by
      rw [← hu_apply, hu0, inner_zero_left]
    have h1 : φ (v i - v r2) = 1 := by
      have hsub : v i - v r2 = (v i - v 0) - (v r2 - v 0) := by abel
      rw [hsub, map_sub, hφ i, hφ r2]
      simp [f, hr2i, hr2j]
    linarith
  refine ⟨u, inner ℝ u (v 0) + 1 - f 0, hu_ne, fun r => ?_⟩
  have hval : inner ℝ u (v r) = inner ℝ u (v 0) + f r - f 0 := by
    have hsub : v r = v 0 + (v r - v 0) := by abel
    conv_lhs => rw [hsub]
    rw [inner_add_right, hu_apply (v r - v 0), hφ r]
    ring
  rw [hval]
  constructor
  · have hfr : f r ≤ 1 := by
      by_cases hr : r = i ∨ r = j <;> simp [f, hr]
    linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    have heq : inner ℝ u (v 0) + f r - f 0 = inner ℝ u (v 0) + 1 - f 0 ↔ f r = 1 := by
      constructor <;> intro h <;> linarith
    rw [heq]
    by_cases hr : r = i ∨ r = j <;> simp [f, hr]

private lemma inner_eq_of_dist_eq {x y x' y' : Space}
    (hx : ‖x‖ = ‖x'‖) (hy : ‖y‖ = ‖y'‖) (hxy : ‖x - y‖ = ‖x' - y'‖) :
    inner ℝ x y = inner ℝ x' y' := by
  have h1 := norm_sub_sq_real x y
  have h2 := norm_sub_sq_real x' y'
  rw [hx, hy, hxy] at h1
  linarith

end OMA.MO466455Tetrahedron

theorem OMA.solution : OMA.R_mo_466455_R1.H1 := by
  open OMA.S_mo_466455 OMA.MO466455Tetrahedron in
  intro n v w hn hv hw _ hdist _
  have hn4 : n = 4 := eq_four_of_hasVertices_le_four hv hn
  subst hn4
  have hall_dist : ∀ i j : Fin 4, dist (v i) (v j) = dist (w i) (w j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · exact hdist i j (edge_of_ne_tet hv hij)
  let bv := tetBasis hv
  let bw := tetBasis hw
  let L : Space ≃ₗ[ℝ] Space := bv.equiv bw (Equiv.refl (Fin 3))
  have hL_basis : ∀ k : Fin 3, L (bv k) = bw k := fun k => by
    simp [L]
  have hinner_basis : ∀ k l : Fin 3, inner ℝ (bw k) (bw l) = inner ℝ (bv k) (bv l) := by
    intro k l
    refine (inner_eq_of_dist_eq ?_ ?_ ?_).symm
    · rw [tetBasis_apply, tetBasis_apply, ← dist_eq_norm, ← dist_eq_norm]
      exact hall_dist k.succ 0
    · rw [tetBasis_apply, tetBasis_apply, ← dist_eq_norm, ← dist_eq_norm]
      exact hall_dist l.succ 0
    · rw [tetBasis_apply, tetBasis_apply, tetBasis_apply, tetBasis_apply]
      have h1 : (v k.succ - v 0) - (v l.succ - v 0) = v k.succ - v l.succ := by abel
      have h2 : (w k.succ - w 0) - (w l.succ - w 0) = w k.succ - w l.succ := by abel
      rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm]
      exact hall_dist k.succ l.succ
  have hL_inner : ∀ x y : Space, inner ℝ (L x) (L y) = inner ℝ x y := by
    intro x y
    conv_lhs => rw [← bv.sum_repr x, ← bv.sum_repr y]
    conv_rhs => rw [← bv.sum_repr x, ← bv.sum_repr y]
    simp only [map_sum, map_smul, hL_basis, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hinner_basis]
  have hL_norm : ∀ x : Space, ‖L x‖ = ‖x‖ := by
    intro x
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL_inner]
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  let e : Space ≃ᵢ Space :=
    { toFun := fun x => L (x - v 0) + w 0
      invFun := fun y => L.symm (y - w 0) + v 0
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : (L (x - v 0) + w 0) - (L (y - v 0) + w 0) = L (x - y) := by
          rw [add_sub_add_right_eq_sub, ← map_sub]
          congr 1
          abel
        rw [hsub, hL_norm] }
  have he_v : ∀ i : Fin 4, e (v i) = w i := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [e]
    · change L (v k.succ - v 0) + w 0 = w k.succ
      rw [← tetBasis_apply hv k, hL_basis k, tetBasis_apply hw k, sub_add_cancel]
  let A : Space →ᵃ[ℝ] Space :=
    { toFun := fun x => L (x - v 0) + w 0
      linear := L.toLinearMap
      map_vadd' := fun p q => by
        simp only [vadd_eq_add, LinearEquiv.coe_coe]
        have h : (q + p) - v 0 = q + (p - v 0) := by abel
        rw [h, map_add]
        abel }
  refine ⟨e, ?_⟩
  have heA : (e : Space → Space) = (A : Space → Space) := rfl
  rw [heA, AffineMap.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (he_v i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨v i, ⟨i, rfl⟩, he_v i⟩
