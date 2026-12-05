import OMAStatements.S_mo_497237
import Mathlib

/-
Proof, following the answer of Ilya Bogdanov on the page, for arbitrary weights `a + b = 1`.

Let `s, t ∈ I` and `u = a s + b t`. Write `J s = c₁ + M(B)` and `J t = c₂ + N(B)` with `B` the
open unit ball and `M`, `N` linear automorphisms.

* Principal axes (`principal_axes`). For the automorphism `K = M⁻¹ N` there are an orthonormal
  basis `f`, positive numbers `d i` and a linear map `D` with `D (f i) = d i • f i` and
  `D(B) = K(B)`. Indeed take an orthonormal eigenbasis `e` of the symmetric map `K* K`; the vectors
  `K (e i)` are pairwise orthogonal, so `f i = K (e i) / ‖K (e i)‖` is an orthonormal basis, and
  `D = K ∘ U`, where `U` is the linear isometry with `U (f i) = e i` (it maps `B` onto `B`).
  Hence `N(B) = M(K(B)) = (M ∘ D)(B)`.
* The set `E' = (a c₁ + b c₂) + (M ∘ (a + b D))(B)` is an ellipsoid, because `a + b D` is diagonal
  in the basis `f` with positive entries `a + b d i`. Each of its points is
  `a (c₁ + M x) + b (c₂ + M (D x))` with `c₁ + M x ∈ J s` and `c₂ + M (D x) ∈ J t`, so by convexity
  of `Ω` the set `E'` lies in the slice `Ω_u`.
* Volumes (`volume_affine_image`, `det_of_diag`): with `m = |det M|` and `β = vol(B)`,
  `vol(J s) = m β`, `vol(J t) = m (∏ d i) β` and `vol(E') = m (∏ (a + b d i)) β`.
* By the weighted inequality between the arithmetic and geometric means, `a + b d i ≥ (d i) ^ b`
  (`prod_ge`), so `vol(E') ≥ vol(J s) ^ a * vol(J t) ^ b`. Since `J u` has maximal volume among the
  ellipsoids in `Ω_u`, `vol(J u) ≥ vol(E')`, and taking `-log` gives the convexity inequality.
-/

open MeasureTheory

namespace OMA.Aux497237

open OMA.S_mo_497237

/-- The determinant of a linear map that is diagonal in a basis is the product of the entries. -/
theorem det_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (b : Module.Basis ι ℝ E) (L : E →ₗ[ℝ] E) (c : ι → ℝ)
    (hL : ∀ i, L (b i) = c i • b i) : LinearMap.det L = ∏ i, c i := by
  rw [← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix b b L = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, hL, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Matrix.det_diagonal]

/-- Principal axes: the image of the unit ball under an automorphism `K` is also its image under a
map that is diagonal, with positive entries, in some orthonormal basis. -/
theorem principal_axes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) (K : E ≃ₗ[ℝ] E) :
    ∃ (f : OrthonormalBasis (Fin n) ℝ E) (d : Fin n → ℝ) (D : E →ₗ[ℝ] E),
      (∀ i, 0 < d i) ∧ (∀ i, D (f i) = d i • f i) ∧
        D '' Metric.ball 0 1 = K '' Metric.ball 0 1 := by
  classical
  have hT : (LinearMap.adjoint K.toLinearMap * K.toLinearMap).IsSymmetric :=
    LinearMap.isSymmetric_adjoint_mul_self K.toLinearMap
  have key : ∀ i j, inner ℝ (K (hT.eigenvectorBasis hn i)) (K (hT.eigenvectorBasis hn j)) =
      hT.eigenvalues hn i * inner ℝ (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn j) := by
    intro i j
    have h1 : inner ℝ ((LinearMap.adjoint K.toLinearMap) (K.toLinearMap (hT.eigenvectorBasis hn i)))
        (hT.eigenvectorBasis hn j) = inner ℝ (K.toLinearMap (hT.eigenvectorBasis hn i))
          (K.toLinearMap (hT.eigenvectorBasis hn j)) :=
      LinearMap.adjoint_inner_left K.toLinearMap (hT.eigenvectorBasis hn j)
        (K.toLinearMap (hT.eigenvectorBasis hn i))
    have h2 : (LinearMap.adjoint K.toLinearMap) (K.toLinearMap (hT.eigenvectorBasis hn i)) =
        (hT.eigenvalues hn i : ℝ) • hT.eigenvectorBasis hn i :=
      hT.apply_eigenvectorBasis hn i
    rw [h2, real_inner_smul_left] at h1
    exact h1.symm
  have horth : ∀ i j, i ≠ j →
      inner ℝ (K (hT.eigenvectorBasis hn i)) (K (hT.eigenvectorBasis hn j)) = 0 := by
    intro i j hij
    rw [key, (hT.eigenvectorBasis hn).orthonormal.2 hij, mul_zero]
  have hd : ∀ i, 0 < ‖K (hT.eigenvectorBasis hn i)‖ := by
    intro i
    rw [norm_pos_iff]
    intro h
    have h0 : hT.eigenvectorBasis hn i = 0 := (LinearEquiv.map_eq_zero_iff K).1 h
    have h1 : ‖hT.eigenvectorBasis hn i‖ = 1 := (hT.eigenvectorBasis hn).orthonormal.1 i
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hfv : Orthonormal ℝ
      (fun i => (‖K (hT.eigenvectorBasis hn i)‖)⁻¹ • K (hT.eigenvectorBasis hn i)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hd i).ne']
    · simp only []
      rw [real_inner_smul_left, real_inner_smul_right, horth i j hij, mul_zero, mul_zero]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range
      (fun i => (‖K (hT.eigenvectorBasis hn i)‖)⁻¹ • K (hT.eigenvectorBasis hn i))) := by
    rw [hfv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])]
  have hU : ∀ i, ((OrthonormalBasis.mk hfv hspan).equiv (hT.eigenvectorBasis hn) (Equiv.refl _))
      ((OrthonormalBasis.mk hfv hspan) i) = hT.eigenvectorBasis hn i := fun i => by
    rw [OrthonormalBasis.equiv_apply_basis]; rfl
  refine ⟨OrthonormalBasis.mk hfv hspan, fun i => ‖K (hT.eigenvectorBasis hn i)‖,
    K.toLinearMap ∘ₗ ((OrthonormalBasis.mk hfv hspan).equiv (hT.eigenvectorBasis hn)
      (Equiv.refl _)).toLinearEquiv.toLinearMap, hd, fun i => ?_, ?_⟩
  · have h3 : (K.toLinearMap ∘ₗ ((OrthonormalBasis.mk hfv hspan).equiv (hT.eigenvectorBasis hn)
        (Equiv.refl _)).toLinearEquiv.toLinearMap) ((OrthonormalBasis.mk hfv hspan) i) =
        K (((OrthonormalBasis.mk hfv hspan).equiv (hT.eigenvectorBasis hn) (Equiv.refl _))
          ((OrthonormalBasis.mk hfv hspan) i)) := rfl
    rw [h3, hU, OrthonormalBasis.coe_mk, smul_smul, mul_inv_cancel₀ (hd i).ne', one_smul]
  · have h4 : ⇑(K.toLinearMap ∘ₗ ((OrthonormalBasis.mk hfv hspan).equiv (hT.eigenvectorBasis hn)
        (Equiv.refl _)).toLinearEquiv.toLinearMap) =
        ⇑K ∘ ⇑((OrthonormalBasis.mk hfv hspan).equiv (hT.eigenvectorBasis hn) (Equiv.refl _)) := rfl
    rw [h4, Set.image_comp, LinearIsometryEquiv.image_ball, map_zero]

/-- Volume of the image of a set under an affine map of `ℝ^n`. -/
theorem volume_affine_image {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((fun x => c + A x) '' S) = ENNReal.ofReal |LinearMap.det A| * volume S := by
  have h : (fun x => c + A x) '' S = (fun y => c + y) '' (A '' S) := by
    rw [Set.image_image]
  rw [h, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]

/-- A convex combination of `1` and a positive number is positive. -/
theorem weighted_pos {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hd : 0 < d) :
    0 < a + b * d := by
  rcases eq_or_lt_of_le ha with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]; simpa using hd
  · have := mul_nonneg hb hd.le
    linarith

/-- Weighted AM-GM, multiplied over a finite index set. -/
theorem prod_ge {ι : Type*} [Fintype ι] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i) : (∏ i, d i) ^ b ≤ ∏ i, (a + b * d i) := by
  rw [← Real.finsetProd_rpow _ _ (fun i _ => (hd i).le)]
  refine Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hd i).le _) (fun i _ => ?_)
  have := Real.geom_mean_le_arith_mean2_weighted ha hb zero_le_one (hd i).le hab
  simpa using this

/-- The statement of `main`, proved inside this namespace. -/
theorem main_proof : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)), Convex ℝ Ω →
    ∀ (I : Set ℝ) (J : ℝ → Set (EuclideanSpace ℝ (Fin n))), Convex ℝ I →
      (∀ t ∈ I, IsJohnEllipsoid (slice Ω t) (J t)) →
        ConvexOn ℝ I (fun t => -Real.log (volume (J t)).toReal) := by
  intro n Ω hΩ I J hI hJ
  refine ⟨hI, ?_⟩
  intro s hs t ht a b ha hb hab
  obtain ⟨⟨c₁, M, hM⟩, hsub₁, -⟩ := hJ s hs
  obtain ⟨⟨c₂, N, hN⟩, hsub₂, -⟩ := hJ t ht
  have hu : a • s + b • t ∈ I := hI hs ht ha hb hab
  obtain ⟨⟨c₃, P, hP⟩, -, hmax⟩ := hJ _ hu
  obtain ⟨f, d, D, hd, hD, hDB⟩ :=
    principal_axes (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) (N.trans M.symm)
  -- the volume of the unit ball
  have hβpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  -- determinants
  have hdetM : LinearMap.det (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' M).ne_zero
  have hdetD : LinearMap.det D = ∏ i, d i :=
    det_of_diag f.toBasis D d (fun i => by rw [OrthonormalBasis.coe_toBasis]; exact hD i)
  have hdetL : LinearMap.det (a • LinearMap.id + b • D) = ∏ i, (a + b * d i) :=
    det_of_diag f.toBasis _ _ (fun i => by
      rw [OrthonormalBasis.coe_toBasis, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.id_apply, hD, smul_smul, add_smul])
  have hδpos : 0 < ∏ i, d i := Finset.prod_pos (fun i _ => hd i)
  have hπpos : 0 < ∏ i, (a + b * d i) :=
    Finset.prod_pos (fun i _ => weighted_pos ha hb hab (hd i))
  have hdetA : LinearMap.det ((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
      (a • LinearMap.id + b • D)) ≠ 0 := by
    rw [LinearMap.det_comp, hdetL]
    exact mul_ne_zero hdetM hπpos.ne'
  -- the new ellipsoid
  have hE' : IsEllipsoid ((fun x => (a • c₁ + b • c₂) +
      ((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
        (a • LinearMap.id + b • D)) x) '' Metric.ball 0 1) :=
    ⟨a • c₁ + b • c₂, LinearMap.equivOfDetNeZero _ hdetA, rfl⟩
  have hE'sub : ((fun x => (a • c₁ + b • c₂) +
      ((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
        (a • LinearMap.id + b • D)) x) '' Metric.ball 0 1) ⊆ slice Ω (a • s + b • t) := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : c₁ + M x ∈ slice Ω s := hsub₁ (by rw [hM]; exact ⟨x, hx, rfl⟩)
    have h2 : D x ∈ (N.trans M.symm) '' Metric.ball 0 1 := by
      rw [← hDB]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h2
    have h3 : M (D x) = N y := by
      rw [← hyx]; simp
    have h4 : c₂ + M (D x) ∈ slice Ω t := hsub₂ (by rw [hN, h3]; exact ⟨y, hy, rfl⟩)
    have h5 := hΩ h1 h4 ha hb hab
    have h6 : a • (c₁ + M x, s) + b • (c₂ + M (D x), t) =
        ((a • c₁ + b • c₂) + ((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
          (a • LinearMap.id + b • D)) x, a • s + b • t) := by
      ext1
      · simp only [Prod.fst_add, Prod.smul_fst, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_add, map_smul,
          smul_add]
        abel
      · simp
    rw [h6] at h5
    exact h5
  -- volumes
  have hVs : volume (J s) = ENNReal.ofReal
      |LinearMap.det (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [hM]
    exact volume_affine_image c₁ (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) _
  have hNimg : (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) '' Metric.ball 0 1 =
      ((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ D) '' Metric.ball 0 1 := by
    have h1 : ⇑((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ D) = ⇑M ∘ ⇑D := rfl
    have h2 : (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ⇑M ∘ ⇑(N.trans M.symm) := by
      funext x; simp
    rw [h1, Set.image_comp, hDB, ← Set.image_comp, ← h2]
  have hVt : volume (J t) = ENNReal.ofReal
      (|LinearMap.det (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| * ∏ i, d i) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    have h1 : J t = (fun x => c₂ +
        ((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ D) x) '' Metric.ball 0 1 := by
      rw [hN, ← Set.image_image (fun y => c₂ + y) (⇑N), hNimg, Set.image_image]
    rw [h1, volume_affine_image, LinearMap.det_comp, hdetD, abs_mul, abs_of_pos hδpos]
  have hVE : volume ((fun x => (a • c₁ + b • c₂) +
      ((M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
        (a • LinearMap.id + b • D)) x) '' Metric.ball 0 1) = ENNReal.ofReal
      (|LinearMap.det (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| *
        ∏ i, (a + b * d i)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [volume_affine_image, LinearMap.det_comp, hdetL, abs_mul, abs_of_pos hπpos]
  have hVu : volume (J (a • s + b • t)) ≠ ⊤ := by
    have h1 := volume_affine_image c₃
      (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (Metric.ball 0 1)
    rw [hP]
    exact h1 ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hle := ENNReal.toReal_mono hVu (hmax _ hE' hE'sub)
  rw [hVE, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  beta_reduce
  rw [hVs, hVt, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]
  -- real arithmetic
  have hm : 0 < |LinearMap.det (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| :=
    abs_pos.2 hdetM
  generalize |LinearMap.det (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = m
    at hle hm ⊢
  generalize (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal = β at hle hβpos ⊢
  have hprod := prod_ge ha hb hab d hd
  generalize (∏ i, (a + b * d i)) = π at hle hπpos hprod
  generalize (∏ i, d i) = δ at hδpos hprod ⊢
  generalize (volume (J (a • s + b • t))).toReal = V at hle ⊢
  have hlog1 : Real.log (m * π * β) ≤ Real.log V := Real.log_le_log (by positivity) hle
  have hlog2 : b * Real.log δ ≤ Real.log π := by
    rw [← Real.log_rpow hδpos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hδpos _) hprod
  rw [Real.log_mul (by positivity) hβpos.ne', Real.log_mul hm.ne' hπpos.ne'] at hlog1
  rw [Real.log_mul hm.ne' hβpos.ne', Real.log_mul (by positivity) hβpos.ne',
    Real.log_mul hm.ne' hδpos.ne', smul_eq_mul, smul_eq_mul]
  have ha' : a = 1 - b := by linarith
  subst ha'
  nlinarith [hlog1, hlog2]

end OMA.Aux497237

theorem OMA.solution : type_of% @OMA.S_mo_497237.main :=
  OMA.Aux497237.main_proof
