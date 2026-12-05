import OMAStatements.S_mo_478333

open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace OMA_mo_478333_Aux

open Module LinearMap

section Polarization

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private lemma polarization_identity (S : W →ₗ[ℂ] W) (x y : W) :
    (4 : ℂ) * ⟪y, S x⟫_ℂ =
      ∑ r : Fin 4, Complex.I ^ r.1 *
        ⟪x + Complex.I ^ r.1 • y, S (x + Complex.I ^ r.1 • y)⟫_ℂ := by
  have hterm : ∀ r : Fin 4,
      Complex.I ^ r.1 * ⟪x + Complex.I ^ r.1 • y, S (x + Complex.I ^ r.1 • y)⟫_ℂ =
        Complex.I ^ r.1 * ⟪x, S x⟫_ℂ +
        (Complex.I ^ r.1) ^ 2 * ⟪x, S y⟫_ℂ +
        (Complex.I ^ r.1 * starRingEnd ℂ (Complex.I ^ r.1)) * ⟪y, S x⟫_ℂ +
        Complex.I ^ r.1 * (starRingEnd ℂ (Complex.I ^ r.1) * Complex.I ^ r.1) * ⟪y, S y⟫_ℂ := by
    intro r
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    ring
  simp_rw [hterm, Fin.sum_univ_four]
  norm_num [Complex.I_sq]
  ring

private lemma norm_sq_sum_four (x y : W) :
    ∑ r : Fin 4, ‖x + Complex.I ^ r.1 • y‖ ^ 2 = 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hterm : ∀ r : Fin 4,
      ‖x + Complex.I ^ r.1 • y‖ ^ 2 =
        ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * RCLike.re (Complex.I ^ r.1 * ⟪x, y⟫_ℂ) := by
    intro r
    rw [@norm_add_sq ℂ, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul,
      inner_smul_right]
    ring
  simp_rw [hterm, Fin.sum_univ_four]
  have hsum : Complex.I ^ 0 * ⟪x, y⟫_ℂ + Complex.I ^ 1 * ⟪x, y⟫_ℂ +
      Complex.I ^ 2 * ⟪x, y⟫_ℂ + Complex.I ^ 3 * ⟪x, y⟫_ℂ = 0 := by
    norm_num [Complex.I_sq]
  have hre : RCLike.re (Complex.I ^ 0 * ⟪x, y⟫_ℂ + Complex.I ^ 1 * ⟪x, y⟫_ℂ +
      Complex.I ^ 2 * ⟪x, y⟫_ℂ + Complex.I ^ 3 * ⟪x, y⟫_ℂ) = 0 := by
    rw [hsum, map_zero]
  simp only [map_add, Fin.val_zero, Fin.val_one, Fin.val_two] at hre ⊢
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * RCLike.re (Complex.I ^ 0 * ⟪x, y⟫_ℂ) +
      (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * RCLike.re (Complex.I ^ 1 * ⟪x, y⟫_ℂ)) +
      (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * RCLike.re (Complex.I ^ 2 * ⟪x, y⟫_ℂ)) +
      (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * RCLike.re (Complex.I ^ 3 * ⟪x, y⟫_ℂ)) =
      4 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
  linarith

private lemma exists_unit_vector_norm_inner_ge [FiniteDimensional ℂ W] [Nontrivial W]
    (S : W →ₗ[ℂ] W) :
    ∃ u : W, ‖u‖ = 1 ∧ ∀ x : W, ‖S x‖ ≤ 2 * ‖⟪u, S u⟫_ℂ‖ * ‖x‖ := by
  let f : W → ℝ := fun v => ‖⟪v, S v⟫_ℂ‖
  have hf_cont : Continuous f := (continuous_id.inner S.continuous_of_finiteDimensional).norm
  have hcomp : IsCompact (Metric.sphere (0 : W) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : W) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu_mem, hu_max⟩ := hcomp.exists_isMaxOn hne hf_cont.continuousOn
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
  refine ⟨u, hu_norm, ?_⟩
  set M : ℝ := ‖⟪u, S u⟫_ℂ‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hquad : ∀ z : W, ‖⟪z, S z⟫_ℂ‖ ≤ M * ‖z‖ ^ 2 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let v : W := (‖z‖⁻¹ : ℝ) • z
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ hz_pos.ne']
    have hv_le : ‖⟪v, S v⟫_ℂ‖ ≤ M := hu_max (mem_sphere_zero_iff_norm.mpr hv_norm)
    have hscale : ‖⟪v, S v⟫_ℂ‖ = (‖z‖⁻¹) ^ 2 * ‖⟪z, S z⟫_ℂ‖ := by
      have hv' : v = ((‖z‖⁻¹ : ℝ) : ℂ) • z := rfl
      rw [hv', map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul]
      simp [sq]
      ring
    rw [hscale] at hv_le
    calc ‖⟪z, S z⟫_ℂ‖
        = ‖z‖ ^ 2 * ((‖z‖⁻¹) ^ 2 * ‖⟪z, S z⟫_ℂ‖) := by field_simp [hz_pos.ne']
      _ ≤ ‖z‖ ^ 2 * M := mul_le_mul_of_nonneg_left hv_le (sq_nonneg _)
      _ = M * ‖z‖ ^ 2 := mul_comm _ _
  have hbilin : ∀ x y : W, ‖⟪y, S x⟫_ℂ‖ ≤ 2 * M * ‖x‖ * ‖y‖ := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let x' : W := (‖x‖⁻¹ : ℝ) • x
    let y' : W := (‖y‖⁻¹ : ℝ) • y
    have hx' : ‖x'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx_pos.ne']
    have hy' : ‖y'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
        inv_mul_cancel₀ hy_pos.ne']
    have hpol := congrArg norm (polarization_identity S x' y')
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hpol
    have hle : 4 * ‖⟪y', S x'⟫_ℂ‖ ≤ 8 * M := by
      calc 4 * ‖⟪y', S x'⟫_ℂ‖
          = ‖∑ r : Fin 4, Complex.I ^ r.1 *
              ⟪x' + Complex.I ^ r.1 • y', S (x' + Complex.I ^ r.1 • y')⟫_ℂ‖ := hpol
        _ ≤ ∑ r : Fin 4, ‖Complex.I ^ r.1 *
              ⟪x' + Complex.I ^ r.1 • y', S (x' + Complex.I ^ r.1 • y')⟫_ℂ‖ := norm_sum_le _ _
        _ = ∑ r : Fin 4, ‖⟪x' + Complex.I ^ r.1 • y', S (x' + Complex.I ^ r.1 • y')⟫_ℂ‖ := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        _ ≤ ∑ r : Fin 4, M * ‖x' + Complex.I ^ r.1 • y'‖ ^ 2 :=
              Finset.sum_le_sum fun r _ => hquad _
        _ = M * ∑ r : Fin 4, ‖x' + Complex.I ^ r.1 • y'‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = M * (4 * (‖x'‖ ^ 2 + ‖y'‖ ^ 2)) := by rw [norm_sq_sum_four]
        _ = 8 * M := by rw [hx', hy']; ring
    have hunit : ‖⟪y', S x'⟫_ℂ‖ ≤ 2 * M := by linarith
    have hscale : ‖⟪y', S x'⟫_ℂ‖ = (‖x‖⁻¹ * ‖y‖⁻¹) * ‖⟪y, S x⟫_ℂ‖ := by
      have hx'' : x' = ((‖x‖⁻¹ : ℝ) : ℂ) • x := rfl
      have hy'' : y' = ((‖y‖⁻¹ : ℝ) : ℂ) • y := rfl
      rw [hx'', hy'', map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul]
      simp
      ring
    rw [hscale] at hunit
    calc ‖⟪y, S x⟫_ℂ‖
        = ‖x‖ * ‖y‖ * ((‖x‖⁻¹ * ‖y‖⁻¹) * ‖⟪y, S x⟫_ℂ‖) := by
          field_simp [hx_pos.ne', hy_pos.ne']
      _ ≤ ‖x‖ * ‖y‖ * (2 * M) := mul_le_mul_of_nonneg_left hunit (by positivity)
      _ = 2 * M * ‖x‖ * ‖y‖ := by ring
  intro x
  by_cases hSx : S x = 0
  · rw [hSx, norm_zero]
    positivity
  have hSx_pos : 0 < ‖S x‖ := norm_pos_iff.mpr hSx
  have hsq : ‖S x‖ * ‖S x‖ ≤ (2 * M * ‖x‖) * ‖S x‖ := by
    calc ‖S x‖ * ‖S x‖
        = ‖⟪S x, S x⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [sq]
      _ ≤ 2 * M * ‖x‖ * ‖S x‖ := hbilin x (S x)
  exact le_of_mul_le_mul_right hsq hSx_pos

end Polarization

section SchurStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private lemma norm_sq_apply_eq_sum_eigenvalues (T : E →ₗ[ℂ] E) (x : E) :
    ‖T x‖ ^ 2 =
      ∑ k : Fin (Module.finrank ℂ E),
        (T.isSymmetric_adjoint_comp_self.eigenvalues rfl k) *
          ‖@inner ℂ E _ (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl k) x‖ ^ 2 := by
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis rfl
  have h1 : ‖T x‖ ^ 2 = RCLike.re (@inner ℂ E _ (T x) (T x)) :=
    InnerProductSpace.norm_sq_eq_re_inner (T x)
  have h2 : @inner ℂ E _ (T x) (T x) = @inner ℂ E _ x ((LinearMap.adjoint T ∘ₗ T) x) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [h1, h2, ← b.sum_inner_mul_inner x ((LinearMap.adjoint T ∘ₗ T) x), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heig : @inner ℂ E _ (b k) ((LinearMap.adjoint T ∘ₗ T) x) =
      (hS.eigenvalues rfl k : ℂ) * @inner ℂ E _ (b k) x := by
    rw [← hS (b k) x]
    dsimp only [b]
    rw [hS.apply_eigenvectorBasis rfl k, inner_smul_left, RCLike.conj_ofReal]
    rfl
  have hconj : @inner ℂ E _ x (b k) = starRingEnd ℂ (@inner ℂ E _ (b k) x) :=
    (inner_conj_symm x (b k)).symm
  rw [heig, hconj]
  have hcm : (starRingEnd ℂ) (@inner ℂ E _ (b k) x) *
      ((hS.eigenvalues rfl k : ℂ) * @inner ℂ E _ (b k) x) =
      (((hS.eigenvalues rfl k) * ‖@inner ℂ E _ (b k) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, RCLike.conj_mul]
    push_cast
    rfl
  rw [hcm]
  exact Complex.ofReal_re _

private lemma top_space (T : E →ₗ[ℂ] E) {i : ℕ} (hi : i < finrank ℂ E) :
    ∃ U : Submodule ℂ E, finrank ℂ U = i + 1 ∧ ∀ x ∈ U, T.singularValues i * ‖x‖ ≤ ‖T x‖ := by
  set hS := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis rfl
  let g : (Fin (i + 1) → ℂ) →ₗ[ℂ] E :=
    { toFun := fun w => ∑ j : Fin (i + 1), w j • b ⟨j.1, by omega⟩
      map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w => by simp [Finset.smul_sum, mul_smul] }
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    ext j
    have hinner : @inner ℂ E _ (b ⟨j.1, by omega⟩) (g w) = 0 := by simp [hw]
    have hcomp : @inner ℂ E _ (b ⟨j.1, by omega⟩) (g w) = w j := by
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single j]
      · simp [b.orthonormal.1]
      · intro j' _ hj'
        have hne : (⟨j.1, by omega⟩ : Fin (finrank ℂ E)) ≠ ⟨j'.1, by omega⟩ := by
          intro heq; apply hj'; exact Fin.ext (congrArg Fin.val heq).symm
        simp [b.orthonormal.2 hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact hcomp.symm.trans hinner
  refine ⟨g.range, ?_, ?_⟩
  · rw [← (LinearEquiv.ofInjective g hg_inj).finrank_eq, Module.finrank_fin_fun]
  · rintro _ ⟨w, rfl⟩
    set x := g w
    have hsq : T.singularValues i ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      rw [norm_sq_apply_eq_sum_eigenvalues T x, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hki : k.1 ≤ i
      · have heq : hS.eigenvalues rfl k = T.singularValues k.1 ^ 2 := (T.sq_singularValues_fin rfl k).symm
        rw [heq]
        have hmono : T.singularValues i ≤ T.singularValues k.1 := T.singularValues_antitone hki
        have hpow : T.singularValues i ^ 2 ≤ T.singularValues k.1 ^ 2 :=
          pow_le_pow_left₀ (T.singularValues_nonneg i) hmono 2
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      · have hzero : @inner ℂ E _ (b k) x = 0 := by
          simp only [x, g, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : k ≠ ⟨j.1, by omega⟩ := by
            intro heq
            have hkval : k.1 = j.1 := congrArg Fin.val heq
            omega
          simp [b.orthonormal.2 hne]
        change T.singularValues i ^ 2 * ‖@inner ℂ E _ (b k) x‖ ^ 2 ≤
          hS.eigenvalues rfl k * ‖@inner ℂ E _ (b k) x‖ ^ 2
        simp [hzero]
    exact (sq_le_sq₀ (mul_nonneg (T.singularValues_nonneg i) (norm_nonneg x)) (norm_nonneg _)).mp
      (by simpa [mul_pow] using hsq)

private noncomputable def compOp (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) : V →ₗ[ℂ] V :=
  V.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ V.subtype

private noncomputable def schurOp (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V) :
    E →ₗ[ℂ] E :=
  T - T ∘ₗ V.subtype ∘ₗ B_inv ∘ₗ V.orthogonalProjectionOnto.toLinearMap ∘ₗ T

private lemma subtype_adjoint_eq (V : Submodule ℂ E) :
    V.subtype.adjoint = V.orthogonalProjectionOnto.toLinearMap := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]
  intro v x
  simp only [ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x v

private lemma proj_adjoint_eq (V : Submodule ℂ E) :
    V.orthogonalProjectionOnto.toLinearMap.adjoint = V.subtype := by
  rw [← subtype_adjoint_eq, LinearMap.adjoint_adjoint]

private lemma compOp_adjoint (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) :
    (compOp V T).adjoint = compOp V T.adjoint := by
  simp only [compOp, LinearMap.adjoint_comp, subtype_adjoint_eq, proj_adjoint_eq,
    LinearMap.comp_assoc]

private lemma schurOp_adjoint (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V) :
    (schurOp V T B_inv).adjoint = schurOp V T.adjoint B_inv.adjoint := by
  simp only [schurOp, map_sub, LinearMap.adjoint_comp, subtype_adjoint_eq, proj_adjoint_eq,
    LinearMap.comp_assoc]

private lemma norm_adjoint_le_of_norm_le {T : E →ₗ[ℂ] E} {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ x : E, ‖T x‖ ≤ K * ‖x‖) (z : E) :
    ‖T.adjoint z‖ ≤ K * ‖z‖ := by
  by_cases hz : T.adjoint z = 0
  · rw [hz, norm_zero]
    positivity
  have hpos : 0 < ‖T.adjoint z‖ := norm_pos_iff.mpr hz
  have hsq : ‖T.adjoint z‖ * ‖T.adjoint z‖ ≤ (K * ‖z‖) * ‖T.adjoint z‖ := by
    calc ‖T.adjoint z‖ * ‖T.adjoint z‖
        = ‖⟪T.adjoint z, T.adjoint z⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [sq]
      _ = ‖⟪z, T (T.adjoint z)⟫_ℂ‖ := by rw [LinearMap.adjoint_inner_left]
      _ ≤ ‖z‖ * ‖T (T.adjoint z)‖ := norm_inner_le_norm _ _
      _ ≤ ‖z‖ * (K * ‖T.adjoint z‖) := mul_le_mul_of_nonneg_left (hT _) (norm_nonneg _)
      _ = (K * ‖z‖) * ‖T.adjoint z‖ := by ring
  exact le_of_mul_le_mul_right hsq hpos

private lemma schurOp_apply_mem (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V)
    (hL : ∀ v : V, B_inv (compOp V T v) = v) (v : V) :
    schurOp V T B_inv (v : E) = 0 := by
  simp only [schurOp, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype]
  have hcomp : V.orthogonalProjectionOnto.toLinearMap (T (v : E)) = compOp V T v := rfl
  rw [hcomp, hL v, sub_self]

private lemma proj_schurOp_apply (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V)
    (hR : ∀ v : V, compOp V T (B_inv v) = v) (x : E) :
    V.orthogonalProjectionOnto.toLinearMap (schurOp V T B_inv x) = 0 := by
  simp only [schurOp, LinearMap.sub_apply, map_sub, LinearMap.comp_apply]
  have hcomp : V.orthogonalProjectionOnto.toLinearMap
      (T (V.subtype (B_inv (V.orthogonalProjectionOnto.toLinearMap (T x))))) =
      compOp V T (B_inv (V.orthogonalProjectionOnto.toLinearMap (T x))) := rfl
  rw [hcomp, hR, sub_self]

private lemma schurOp_mem_orthogonal (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V)
    (hR : ∀ v : V, compOp V T (B_inv v) = v) (x : E) :
    schurOp V T B_inv x ∈ Vᗮ := by
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact proj_schurOp_apply V T B_inv hR x

private lemma norm_orthogonalProjectionOnto_le' (V : Submodule ℂ E) (z : E) :
    ‖V.orthogonalProjectionOnto z‖ ≤ ‖z‖ := by
  have hz : z = (V.orthogonalProjectionOnto z : E) + (z - V.orthogonalProjectionOnto z) := by
    simp
  have horth : ⟪(V.orthogonalProjectionOnto z : E), z - V.orthogonalProjectionOnto z⟫_ℂ = 0 := by
    have h1 := V.inner_orthogonalProjectionOnto_eq_of_mem_left (V.orthogonalProjectionOnto z) z
    rw [inner_sub_right]
    change ⟪(V.orthogonalProjectionOnto z : E), z⟫_ℂ -
      ⟪V.orthogonalProjectionOnto z, V.orthogonalProjectionOnto z⟫_ℂ = 0
    rw [h1, sub_self]
  have hsq : ‖z‖ ^ 2 = ‖V.orthogonalProjectionOnto z‖ ^ 2 +
      ‖z - V.orthogonalProjectionOnto z‖ ^ 2 := by
    conv_lhs => rw [hz]
    rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    rfl
  nlinarith [norm_nonneg z, norm_nonneg (V.orthogonalProjectionOnto z),
    sq_nonneg ‖z - V.orthogonalProjectionOnto z‖]

private lemma exists_unit_vector_schur (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V)
    (hfin : finrank ℂ V < finrank ℂ E)
    (hL : ∀ v : V, B_inv (compOp V T v) = v)
    (hR : ∀ v : V, compOp V T (B_inv v) = v) :
    ∃ u : E, u ∈ Vᗮ ∧ ‖u‖ = 1 ∧
      (∀ z : E, ‖schurOp V T B_inv z‖ ≤ 2 * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ * ‖z‖) ∧
      T.singularValues (finrank ℂ V) ≤ 2 * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ := by
  let T_V := schurOp V T B_inv
  have hmem : ∀ x : E, T_V x ∈ Vᗮ := schurOp_mem_orthogonal V T B_inv hR
  let S : Vᗮ →ₗ[ℂ] Vᗮ :=
    { toFun := fun x => ⟨T_V (x : E), hmem x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hdim_orth : finrank ℂ Vᗮ = finrank ℂ E - finrank ℂ V := by
    have := V.finrank_add_finrank_orthogonal
    omega
  have hnt : Nontrivial Vᗮ := by
    rw [← Module.finrank_pos_iff (R := ℂ)]
    omega
  obtain ⟨u₀, hu₀_norm, hu₀_op⟩ := exists_unit_vector_norm_inner_ge S
  let u : E := u₀
  have hu_orth : u ∈ Vᗮ := u₀.2
  have hu_norm : ‖u‖ = 1 := hu₀_norm
  have hinner_eq : ⟪u₀, S u₀⟫_ℂ = ⟪u, T_V u⟫_ℂ := rfl
  rw [hinner_eq] at hu₀_op
  have hT_V_op : ∀ z : E, ‖T_V z‖ ≤ 2 * ‖⟪u, T_V u⟫_ℂ‖ * ‖z‖ := by
    intro z
    let zV : V := V.orthogonalProjectionOnto z
    let zP : E := z - (zV : E)
    have hzP_mem : zP ∈ Vᗮ := by
      intro w hw
      rw [inner_sub_right]
      have h1 : ⟪w, (zV : E)⟫_ℂ = ⟪w, z⟫_ℂ :=
        V.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w, hw⟩ z
      rw [h1, sub_self]
    have hz_eq : z = (zV : E) + zP := by simp [zP]
    have hTzV : T_V (zV : E) = 0 := schurOp_apply_mem V T B_inv hL zV
    have hTz : T_V z = T_V zP := by rw [hz_eq, map_add, hTzV, zero_add]
    have hzP_norm : ‖zP‖ ≤ ‖z‖ := by
      have horth : ⟪(zV : E), zP⟫_ℂ = 0 := hzP_mem (zV : E) zV.2
      have hpy : ‖z‖ ^ 2 = ‖(zV : E)‖ ^ 2 + ‖zP‖ ^ 2 := by
        conv_lhs => rw [hz_eq]
        rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
      nlinarith [norm_nonneg z, norm_nonneg zP, sq_nonneg ‖(zV : E)‖]
    calc ‖T_V z‖ = ‖T_V zP‖ := by rw [hTz]
      _ = ‖S ⟨zP, hzP_mem⟩‖ := rfl
      _ ≤ 2 * ‖⟪u, T_V u⟫_ℂ‖ * ‖(⟨zP, hzP_mem⟩ : Vᗮ)‖ := hu₀_op ⟨zP, hzP_mem⟩
      _ = 2 * ‖⟪u, T_V u⟫_ℂ‖ * ‖zP‖ := rfl
      _ ≤ 2 * ‖⟪u, T_V u⟫_ℂ‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_left hzP_norm (by positivity)
  refine ⟨u, hu_orth, hu_norm, hT_V_op, ?_⟩
  obtain ⟨U, hU_dim, hU_lo⟩ := top_space T hfin
  let f : U →ₗ[ℂ] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ U.subtype
  have hf_lt : finrank ℂ V < finrank ℂ U := by omega
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hf_lt
  obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hx_ker
  have hx_eq : T_V (x : E) = T (x : E) := by
    have h1 : V.orthogonalProjectionOnto.toLinearMap (T (x : E)) = 0 := hx_ker
    simp only [T_V, schurOp, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [h1, map_zero, Submodule.coe_zero, map_zero, sub_zero]
  have hx_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr (by simpa using hx_ne)
  have h1 : T.singularValues (finrank ℂ V) * ‖(x : E)‖ ≤ ‖T (x : E)‖ := hU_lo x x.2
  have h2 : ‖T (x : E)‖ ≤ 2 * ‖⟪u, T_V u⟫_ℂ‖ * ‖(x : E)‖ := by
    rw [← hx_eq]; exact hT_V_op (x : E)
  exact le_of_mul_le_mul_right (h1.trans h2) hx_pos

private lemma mem_sup_decomp (V : Submodule ℂ E) {u : E} (hu : u ∈ Vᗮ) (hu_norm : ‖u‖ = 1)
    (x : (V ⊔ Submodule.span ℂ {u} : Submodule ℂ E)) :
    (x : E) = (V.orthogonalProjectionOnto (x : E) : E) + ⟪u, (x : E)⟫_ℂ • u := by
  obtain ⟨w, hw, z, hz, hxz⟩ := Submodule.mem_sup.mp x.2
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hproj : V.orthogonalProjectionOnto (x : E) = ⟨w, hw⟩ := by
    rw [← hxz, map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩,
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hu, smul_zero, add_zero]
  have hinner : ⟪u, (x : E)⟫_ℂ = β := by
    have huw : ⟪u, w⟫_ℂ = 0 := by
      rw [← inner_conj_symm u w, hu w hw, map_zero]
    have huu : ⟪u, u⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    rw [← hxz, inner_add_right, huw, zero_add, inner_smul_right, huu, mul_one]
  rw [hproj, hinner, ← hxz]

private lemma proj_sup_proj (V W : Submodule ℂ E) (hVW : V ≤ W) (y : E) :
    V.orthogonalProjectionOnto (W.orthogonalProjectionOnto y : E) = V.orthogonalProjectionOnto y := by
  apply ext_inner_left ℂ
  intro v
  rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left v,
    V.inner_orthogonalProjectionOnto_eq_of_mem_left v]
  exact W.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨v, hVW v.2⟩ y

private lemma bound_inv_proj (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V)
    {u : E} (hu : u ∈ Vᗮ) (hu_norm : ‖u‖ = 1)
    {C : ℝ} (hC : ∀ z : E, ‖B_inv (V.orthogonalProjectionOnto (T z))‖ ≤ C * ‖z‖)
    (hL : ∀ v : V, B_inv (compOp V T v) = v)
    (B_inv' : (V ⊔ Submodule.span ℂ {u} : Submodule ℂ E) →ₗ[ℂ]
      (V ⊔ Submodule.span ℂ {u} : Submodule ℂ E))
    (hR' : ∀ x, compOp (V ⊔ Submodule.span ℂ {u} : Submodule ℂ E) T (B_inv' x) = x)
    (hs_ne : ⟪u, schurOp V T B_inv u⟫_ℂ ≠ 0)
    (hs_op : ∀ z : E, ‖schurOp V T B_inv z‖ ≤ 2 * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ * ‖z‖)
    (z : E) :
    ‖B_inv' ((V ⊔ Submodule.span ℂ {u} : Submodule ℂ E).orthogonalProjectionOnto (T z))‖ ≤
      (3 * C + 2) * ‖z‖ := by
  let V' : Submodule ℂ E := V ⊔ Submodule.span ℂ {u}
  let y : V' := V'.orthogonalProjectionOnto (T z)
  let x : V' := B_inv' y
  have hy_eq : compOp V' T x = y := hR' y
  set v : V := V.orthogonalProjectionOnto (x : E)
  set α : ℂ := ⟪u, (x : E)⟫_ℂ
  have hx_decomp : (x : E) = (v : E) + α • u := mem_sup_decomp V hu hu_norm x
  have hPV' : V ≤ V' := le_sup_left
  have huV' : u ∈ V' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have hy_V : V.orthogonalProjectionOnto (y : E) = V.orthogonalProjectionOnto (T z) :=
    proj_sup_proj V V' hPV' (T z)
  have hy_u : ⟪u, (y : E)⟫_ℂ = ⟪u, T z⟫_ℂ :=
    V'.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, huV'⟩ (T z)
  have hPV_y : V.orthogonalProjectionOnto (y : E) =
      compOp V T v + α • V.orthogonalProjectionOnto (T u) := by
    have h1 : V.orthogonalProjectionOnto (y : E) =
        V.orthogonalProjectionOnto (T (x : E)) := by
      rw [← hy_eq]
      exact proj_sup_proj V V' hPV' (T (x : E))
    rw [h1, hx_decomp, map_add, map_add, map_smul, map_smul]
    rfl
  have hv_eq : v = B_inv (V.orthogonalProjectionOnto (T z)) -
      α • B_inv (V.orthogonalProjectionOnto (T u)) := by
    have h2 := congrArg B_inv hPV_y
    rw [map_add, map_smul, hL v, hy_V] at h2
    exact eq_sub_of_add_eq h2.symm
  have h_uy : ⟪u, (y : E)⟫_ℂ = ⟪u, T (v : E)⟫_ℂ + α * ⟪u, T u⟫_ℂ := by
    have h1 : ⟪u, (y : E)⟫_ℂ = ⟪u, T (x : E)⟫_ℂ := by
      rw [← hy_eq]
      exact V'.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, huV'⟩ (T (x : E))
    rw [h1, hx_decomp, map_add, map_smul, inner_add_right, inner_smul_right]
  have h_αs : α * ⟪u, schurOp V T B_inv u⟫_ℂ = ⟪u, schurOp V T B_inv z⟫_ℂ := by
    have hsub : ⟪u, T (v : E)⟫_ℂ = ⟪u, T (V.subtype (B_inv (V.orthogonalProjectionOnto (T z))))⟫_ℂ -
        α * ⟪u, T (V.subtype (B_inv (V.orthogonalProjectionOnto (T u))))⟫_ℂ := by
      rw [hv_eq, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_right,
        inner_smul_right]
      rfl
    rw [hsub, hy_u] at h_uy
    simp only [schurOp, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_right]
    linear_combination -h_uy
  have hα_le : ‖α‖ ≤ 2 * ‖z‖ := by
    have hs_pos : 0 < ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ := norm_pos_iff.mpr hs_ne
    have h1 : ‖α‖ * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ ≤ (2 * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖) * ‖z‖ := by
      calc ‖α‖ * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖
          = ‖α * ⟪u, schurOp V T B_inv u⟫_ℂ‖ := (norm_mul _ _).symm
        _ = ‖⟪u, schurOp V T B_inv z⟫_ℂ‖ := by rw [h_αs]
        _ ≤ ‖u‖ * ‖schurOp V T B_inv z‖ := norm_inner_le_norm _ _
        _ = ‖schurOp V T B_inv z‖ := by rw [hu_norm, one_mul]
        _ ≤ 2 * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ * ‖z‖ := hs_op z
    have h2 : ‖α‖ * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ ≤ (2 * ‖z‖) * ‖⟪u, schurOp V T B_inv u⟫_ℂ‖ := by
      linarith
    exact le_of_mul_le_mul_right h2 hs_pos
  have hv_le : ‖v‖ ≤ 3 * C * ‖z‖ := by
    calc ‖v‖
        = ‖B_inv (V.orthogonalProjectionOnto (T z)) -
            α • B_inv (V.orthogonalProjectionOnto (T u))‖ := by rw [hv_eq]
      _ ≤ ‖B_inv (V.orthogonalProjectionOnto (T z))‖ +
            ‖α • B_inv (V.orthogonalProjectionOnto (T u))‖ := norm_sub_le _ _
      _ = ‖B_inv (V.orthogonalProjectionOnto (T z))‖ +
            ‖α‖ * ‖B_inv (V.orthogonalProjectionOnto (T u))‖ := by rw [norm_smul]
      _ ≤ C * ‖z‖ + (2 * ‖z‖) * (C * ‖u‖) := by
            gcongr
            · exact hC z
            · exact hC u
      _ = 3 * C * ‖z‖ := by rw [hu_norm]; ring
  calc ‖B_inv' ((V ⊔ Submodule.span ℂ {u} : Submodule ℂ E).orthogonalProjectionOnto (T z))‖
      = ‖(x : E)‖ := rfl
    _ = ‖(v : E) + α • u‖ := by rw [hx_decomp]
    _ ≤ ‖(v : E)‖ + ‖α • u‖ := norm_add_le _ _
    _ = ‖v‖ + ‖α‖ := by rw [norm_smul, hu_norm, mul_one]; rfl
    _ ≤ 3 * C * ‖z‖ + 2 * ‖z‖ := add_le_add hv_le hα_le
    _ = (3 * C + 2) * ‖z‖ := by ring

private lemma step_subspace (V : Submodule ℂ E) (T : E →ₗ[ℂ] E) (B_inv : V →ₗ[ℂ] V)
    {C D σ : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hσ : 0 < σ)
    (hfin : finrank ℂ V < finrank ℂ E)
    (hσ_le : σ ≤ T.singularValues (finrank ℂ V))
    (hL : ∀ v : V, B_inv (compOp V T v) = v)
    (hR : ∀ v : V, compOp V T (B_inv v) = v)
    (hC : ∀ z : E, ‖B_inv (V.orthogonalProjectionOnto (T z))‖ ≤ C * ‖z‖)
    (hC' : ∀ z : E, ‖B_inv.adjoint (V.orthogonalProjectionOnto (T.adjoint z))‖ ≤ C * ‖z‖)
    (hD : ∀ x : V, ‖x‖ ≤ (D / σ) * ‖compOp V T x‖) :
    ∃ (V' : Submodule ℂ E) (B_inv' : V' →ₗ[ℂ] V'),
      finrank ℂ V' = finrank ℂ V + 1 ∧
      (∀ v : V', B_inv' (compOp V' T v) = v) ∧
      (∀ v : V', compOp V' T (B_inv' v) = v) ∧
      (∀ z : E, ‖B_inv' (V'.orthogonalProjectionOnto (T z))‖ ≤ (3 * C + 2) * ‖z‖) ∧
      (∀ z : E, ‖B_inv'.adjoint (V'.orthogonalProjectionOnto (T.adjoint z))‖ ≤ (3 * C + 2) * ‖z‖) ∧
      (∀ x : V', ‖x‖ ≤ ((D + 2 * (C + 1) ^ 2) / σ) * ‖compOp V' T x‖) := by
  obtain ⟨u, hu, hu_norm, hs_op, hs_sv⟩ := exists_unit_vector_schur V T B_inv hfin hL hR
  set V' : Submodule ℂ E := V ⊔ Submodule.span ℂ {u}
  set s : ℂ := ⟪u, schurOp V T B_inv u⟫_ℂ
  have hs_lo : σ ≤ 2 * ‖s‖ := hσ_le.trans hs_sv
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs_pos
  have hdim : finrank ℂ V' = finrank ℂ V + 1 := by
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hu_not_mem : u ∉ V := by
      intro hmem
      have : ⟪u, u⟫_ℂ = 0 := hu u hmem
      rw [inner_self_eq_norm_sq_to_K, hu_norm] at this
      norm_num at this
    have hinf : V ⊓ Submodule.span ℂ {u} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      obtain ⟨hwV, hwu⟩ := Submodule.mem_inf.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwu
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; apply hu_not_mem
        simpa [hc] using V.smul_mem c⁻¹ hwV
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℂ {u})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu_ne] at h
    exact h
  have hbound : ∀ x : V', ‖x‖ ≤ ((D + 2 * (C + 1) ^ 2) / σ) * ‖compOp V' T x‖ := by
    intro x
    set y : V' := compOp V' T x
    set v : V := V.orthogonalProjectionOnto (x : E)
    set α : ℂ := ⟪u, (x : E)⟫_ℂ
    have hx_decomp : (x : E) = (v : E) + α • u := mem_sup_decomp V hu hu_norm x
    have hPV' : V ≤ V' := le_sup_left
    have huV' : u ∈ V' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    have hPV_y : V.orthogonalProjectionOnto (y : E) =
        compOp V T v + α • V.orthogonalProjectionOnto (T u) := by
      have h1 : V.orthogonalProjectionOnto (y : E) = V.orthogonalProjectionOnto (T (x : E)) :=
        proj_sup_proj V V' hPV' (T (x : E))
      rw [h1, hx_decomp, map_add, map_add, map_smul, map_smul]
      rfl
    have hv_eq : v = B_inv (V.orthogonalProjectionOnto (y : E)) -
        α • B_inv (V.orthogonalProjectionOnto (T u)) := by
      have h2 := congrArg B_inv hPV_y
      rw [map_add, map_smul, hL v] at h2
      exact eq_sub_of_add_eq h2.symm
    have h_uy : ⟪u, (y : E)⟫_ℂ = ⟪u, T (v : E)⟫_ℂ + α * ⟪u, T u⟫_ℂ := by
      have h1 : ⟪u, (y : E)⟫_ℂ = ⟪u, T (x : E)⟫_ℂ :=
        V'.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, huV'⟩ (T (x : E))
      rw [h1, hx_decomp, map_add, map_smul, inner_add_right, inner_smul_right]
    have h_αs : α * s = ⟪u, (y : E)⟫_ℂ -
        ⟪u, T (V.subtype (B_inv (V.orthogonalProjectionOnto (y : E))))⟫_ℂ := by
      have hsub : ⟪u, T (v : E)⟫_ℂ =
          ⟪u, T (V.subtype (B_inv (V.orthogonalProjectionOnto (y : E))))⟫_ℂ -
          α * ⟪u, T (V.subtype (B_inv (V.orthogonalProjectionOnto (T u))))⟫_ℂ := by
        rw [hv_eq, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, inner_sub_right,
          inner_smul_right]
        rfl
      rw [hsub] at h_uy
      simp only [s, schurOp, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_right]
      linear_combination -h_uy
    have h_adj_term : ⟪u, T (V.subtype (B_inv (V.orthogonalProjectionOnto (y : E))))⟫_ℂ =
        ⟪B_inv.adjoint (V.orthogonalProjectionOnto (T.adjoint u)),
          V.orthogonalProjectionOnto (y : E)⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_left T, ← LinearMap.adjoint_inner_left V.subtype,
        subtype_adjoint_eq, ← LinearMap.adjoint_inner_left B_inv]
      rfl
    have hy_proj_norm : ‖V.orthogonalProjectionOnto (y : E)‖ ≤ ‖y‖ :=
      norm_orthogonalProjectionOnto_le' V (y : E)
    have hαs_le : ‖α‖ * ‖s‖ ≤ (1 + C) * ‖y‖ := by
      calc ‖α‖ * ‖s‖
          = ‖α * s‖ := (norm_mul _ _).symm
        _ ≤ ‖⟪u, (y : E)⟫_ℂ‖ +
              ‖⟪u, T (V.subtype (B_inv (V.orthogonalProjectionOnto (y : E))))⟫_ℂ‖ := by
            rw [h_αs]; exact norm_sub_le _ _
        _ ≤ ‖u‖ * ‖(y : E)‖ +
              ‖B_inv.adjoint (V.orthogonalProjectionOnto (T.adjoint u))‖ *
              ‖V.orthogonalProjectionOnto (y : E)‖ := by
            rw [h_adj_term]
            exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ 1 * ‖y‖ + (C * ‖u‖) * ‖y‖ := by
            rw [hu_norm]
            have hC'u : ‖B_inv.adjoint (V.orthogonalProjectionOnto (T.adjoint u))‖ ≤ C * 1 := by
              simpa [hu_norm] using hC' u
            gcongr
            exact rfl.le
        _ = (1 + C) * ‖y‖ := by rw [hu_norm]; ring
    have hα_le : ‖α‖ ≤ (2 * (C + 1) / σ) * ‖y‖ := by
      have h1 : ‖α‖ * σ ≤ ‖α‖ * (2 * ‖s‖) := mul_le_mul_of_nonneg_left hs_lo (norm_nonneg _)
      have h2 : ‖α‖ * (2 * ‖s‖) ≤ 2 * (C + 1) * ‖y‖ := by linarith
      calc ‖α‖ ≤ 2 * (C + 1) * ‖y‖ / σ := (le_div_iff₀ hσ).mpr (h1.trans h2)
        _ = (2 * (C + 1) / σ) * ‖y‖ := by ring
    have hv_proj_le : ‖B_inv (V.orthogonalProjectionOnto (y : E))‖ ≤ (D / σ) * ‖y‖ := by
      have h1 := hD (B_inv (V.orthogonalProjectionOnto (y : E)))
      rw [hR] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hy_proj_norm (div_nonneg hD0 hσ.le))
    have hv_le : ‖v‖ ≤ (D / σ) * ‖y‖ + ‖α‖ * C := by
      calc ‖v‖
          = ‖B_inv (V.orthogonalProjectionOnto (y : E)) -
              α • B_inv (V.orthogonalProjectionOnto (T u))‖ := by rw [hv_eq]
        _ ≤ ‖B_inv (V.orthogonalProjectionOnto (y : E))‖ +
              ‖α • B_inv (V.orthogonalProjectionOnto (T u))‖ := norm_sub_le _ _
        _ = ‖B_inv (V.orthogonalProjectionOnto (y : E))‖ +
              ‖α‖ * ‖B_inv (V.orthogonalProjectionOnto (T u))‖ := by rw [norm_smul]
        _ ≤ (D / σ) * ‖y‖ + ‖α‖ * (C * ‖u‖) := add_le_add hv_proj_le
              (mul_le_mul_of_nonneg_left (hC u) (norm_nonneg _))
        _ = (D / σ) * ‖y‖ + ‖α‖ * C := by rw [hu_norm, mul_one]
    calc ‖x‖
        = ‖(x : E)‖ := rfl
      _ = ‖(v : E) + α • u‖ := by rw [hx_decomp]
      _ ≤ ‖(v : E)‖ + ‖α • u‖ := norm_add_le _ _
      _ = ‖v‖ + ‖α‖ := by rw [norm_smul, hu_norm, mul_one]; rfl
      _ ≤ (D / σ) * ‖y‖ + (C + 1) * ‖α‖ := by linarith
      _ ≤ (D / σ) * ‖y‖ + (C + 1) * ((2 * (C + 1) / σ) * ‖y‖) := by gcongr
      _ = ((D + 2 * (C + 1) ^ 2) / σ) * ‖y‖ := by ring
  have hinj : Function.Injective (compOp V' T) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hbound x
    rw [hx, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.mp h1
  have hbij : Function.Bijective (compOp V' T) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective (compOp V' T) hbij
  let B_inv' : V' →ₗ[ℂ] V' := e.symm.toLinearMap
  have hL' : ∀ v : V', B_inv' (compOp V' T v) = v := e.left_inv
  have hR' : ∀ v : V', compOp V' T (B_inv' v) = v := e.right_inv
  have hR'_adj : ∀ v : V', compOp V' T.adjoint (B_inv'.adjoint v) = v := by
    intro v
    rw [← compOp_adjoint, ← LinearMap.comp_apply, ← LinearMap.adjoint_comp]
    have hcomp : B_inv' ∘ₗ compOp V' T = LinearMap.id := LinearMap.ext hL'
    rw [hcomp, LinearMap.adjoint_id, LinearMap.id_apply]
  have hL_adj : ∀ v : V, B_inv.adjoint (compOp V T.adjoint v) = v := by
    intro v
    rw [← compOp_adjoint, ← LinearMap.comp_apply, ← LinearMap.adjoint_comp]
    have hcomp : compOp V T ∘ₗ B_inv = LinearMap.id := LinearMap.ext hR
    rw [hcomp, LinearMap.adjoint_id, LinearMap.id_apply]
  have hs_op_adj : ∀ z : E, ‖schurOp V T.adjoint B_inv.adjoint z‖ ≤
      2 * ‖⟪u, schurOp V T.adjoint B_inv.adjoint u⟫_ℂ‖ * ‖z‖ := by
    have heq : ‖⟪u, schurOp V T.adjoint B_inv.adjoint u⟫_ℂ‖ = ‖s‖ := by
      rw [← schurOp_adjoint, LinearMap.adjoint_inner_right, ← inner_conj_symm,
        RCLike.norm_conj]
    rw [heq, ← schurOp_adjoint]
    exact norm_adjoint_le_of_norm_le (by positivity) hs_op
  have hs_ne_adj : ⟪u, schurOp V T.adjoint B_inv.adjoint u⟫_ℂ ≠ 0 := by
    rw [← schurOp_adjoint, LinearMap.adjoint_inner_right]
    intro h
    have h' := congrArg (starRingEnd ℂ) h
    rw [inner_conj_symm, map_zero] at h'
    exact hs_ne h'
  refine ⟨V', B_inv', hdim, hL', hR',
    bound_inv_proj V T B_inv hu hu_norm hC hL B_inv' hR' hs_ne hs_op,
    bound_inv_proj V T.adjoint B_inv.adjoint hu hu_norm hC' hL_adj B_inv'.adjoint hR'_adj
      hs_ne_adj hs_op_adj,
    hbound⟩

private noncomputable def cConst : ℕ → ℝ
  | 0 => 0
  | j + 1 => 3 * cConst j + 2

private noncomputable def dConst : ℕ → ℝ
  | 0 => 0
  | j + 1 => dConst j + 2 * (cConst j + 1) ^ 2

private lemma cConst_nonneg (j : ℕ) : 0 ≤ cConst j := by
  induction j with
  | zero => simp [cConst]
  | succ j ih => simp [cConst]; linarith

private lemma dConst_nonneg (j : ℕ) : 0 ≤ dConst j := by
  induction j with
  | zero => simp [dConst]
  | succ j ih => simp [dConst]; positivity

private lemma dConst_pos {j : ℕ} (hj : 1 ≤ j) : 0 < dConst j := by
  cases j with
  | zero => omega
  | succ m =>
      simp only [dConst]
      have hd := dConst_nonneg m
      have hc := cConst_nonneg m
      nlinarith

private lemma ind_subspace (T : E →ₗ[ℂ] E) {k : ℕ} (hk : k ≤ finrank ℂ E)
    (_hk1 : 1 ≤ k) (hσ : 0 < T.singularValues (k - 1)) :
    ∀ j : ℕ, j ≤ k →
      ∃ (V : Submodule ℂ E) (B_inv : V →ₗ[ℂ] V),
        finrank ℂ V = j ∧
        (∀ v : V, B_inv (compOp V T v) = v) ∧
        (∀ v : V, compOp V T (B_inv v) = v) ∧
        (∀ z : E, ‖B_inv (V.orthogonalProjectionOnto (T z))‖ ≤ cConst j * ‖z‖) ∧
        (∀ z : E, ‖B_inv.adjoint (V.orthogonalProjectionOnto (T.adjoint z))‖ ≤ cConst j * ‖z‖) ∧
        (∀ x : V, ‖x‖ ≤ (dConst j / T.singularValues (k - 1)) * ‖compOp V T x‖) := by
  intro j
  induction j with
  | zero =>
      intro _
      refine ⟨⊥, 0, finrank_bot ℂ E, ?_, ?_, ?_, ?_, ?_⟩
      · intro v; exact Subsingleton.elim _ _
      · intro v; exact Subsingleton.elim _ _
      · intro z; simp [cConst]
      · intro z; simp [cConst]
      · intro x; have hx : x = 0 := Subsingleton.elim _ _; simp [hx]
  | succ j ih =>
      intro hj
      obtain ⟨V, B_inv, hdim, hL, hR, hC, hC', hD⟩ := ih (by omega)
      have hfin : finrank ℂ V < finrank ℂ E := by omega
      have hσ_le : T.singularValues (k - 1) ≤ T.singularValues (finrank ℂ V) := by
        rw [hdim]
        exact T.singularValues_antitone (by omega)
      obtain ⟨V', B_inv', hdim', hL', hR', hC'', hC'''', hD'⟩ :=
        step_subspace V T B_inv (cConst_nonneg j) (dConst_nonneg j) hσ hfin hσ_le hL hR hC hC' hD
      exact ⟨V', B_inv', by omega, hL', hR', hC'', hC'''', hD'⟩

end SchurStep

section MatrixBridge

private lemma toEuclideanLin_mul {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin b) (Fin c) ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext v i
  exact congrFun (Matrix.mulVec_mulVec (WithLp.ofLp v) A B).symm i

private lemma toEuclideanLin_conjTranspose {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) :
    M.conjTranspose.toEuclideanLin = M.toEuclideanLin.adjoint := by
  rw [LinearMap.eq_adjoint_iff]
  intro y x
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, RCLike.star_def, Complex.conj_conj]
  ring

private lemma l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) ℂ) (hM : M.conjTranspose * M = 1) :
    ‖M‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  have hmul : ‖M‖ * ‖M‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, hM]
    exact h1
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg M]

private lemma singularValues_le_l2_opNorm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (i : ℕ) :
    M.toEuclideanLin.singularValues i ≤ ‖M‖ := by
  by_cases hk : k = 0
  · subst hk
    rw [M.toEuclideanLin.singularValues_of_finrank_le (by simp)]
    exact norm_nonneg M
  have hk_pos : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) := by simp; omega
  have h0 : M.toEuclideanLin.singularValues i ≤ M.toEuclideanLin.singularValues 0 :=
    M.toEuclideanLin.singularValues_antitone (Nat.zero_le i)
  set hS := M.toEuclideanLin.isSymmetric_adjoint_comp_self
  set x := hS.eigenvectorBasis rfl ⟨0, hk_pos⟩
  have hx_norm : ‖x‖ = 1 := (hS.eigenvectorBasis rfl).orthonormal.1 ⟨0, hk_pos⟩
  have hray : ‖M.toEuclideanLin x‖ ^ 2 = M.toEuclideanLin.singularValues 0 ^ 2 := by
    rw [M.toEuclideanLin.sq_singularValues_fin rfl ⟨0, hk_pos⟩,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      show @inner ℂ (EuclideanSpace ℂ (Fin k)) _ (M.toEuclideanLin x) (M.toEuclideanLin x) =
        @inner ℂ (EuclideanSpace ℂ (Fin k)) _ x
          ((M.toEuclideanLin.adjoint ∘ₗ M.toEuclideanLin) x) by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]]
    have heig : (M.toEuclideanLin.adjoint ∘ₗ M.toEuclideanLin) x =
        (hS.eigenvalues rfl ⟨0, hk_pos⟩ : ℂ) • x :=
      hS.apply_eigenvectorBasis rfl ⟨0, hk_pos⟩
    have hx1 : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    rw [heig, inner_smul_right, hx1, hx_norm]
    simp
  have hsv0 : M.toEuclideanLin.singularValues 0 = ‖M.toEuclideanLin x‖ :=
    (sq_eq_sq₀ (M.toEuclideanLin.singularValues_nonneg 0) (norm_nonneg _)).mp hray.symm
  have hop : ‖M.toEuclideanLin x‖ ≤ ‖M‖ := by
    calc ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := M.l2_opNorm_mulVec x
      _ = ‖M‖ := by rw [hx_norm, mul_one]
  exact h0.trans (hsv0 ▸ hop)

private lemma exists_unit_vector_norm_le_last_singularValue {k : ℕ} (hk : 1 ≤ k)
    (M : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k)) :
    ∃ w : EuclideanSpace ℂ (Fin k), ‖w‖ = 1 ∧ ‖M w‖ ≤ M.singularValues (k - 1) := by
  have hk_lt : k - 1 < Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) := by simp; omega
  set hS := M.isSymmetric_adjoint_comp_self
  set w := hS.eigenvectorBasis rfl ⟨k - 1, hk_lt⟩
  have hw_norm : ‖w‖ = 1 := (hS.eigenvectorBasis rfl).orthonormal.1 ⟨k - 1, hk_lt⟩
  refine ⟨w, hw_norm, le_of_eq ?_⟩
  have hray : ‖M w‖ ^ 2 = M.singularValues (k - 1) ^ 2 := by
    rw [M.sq_singularValues_fin rfl ⟨k - 1, hk_lt⟩,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      show @inner ℂ (EuclideanSpace ℂ (Fin k)) _ (M w) (M w) =
        @inner ℂ (EuclideanSpace ℂ (Fin k)) _ w ((M.adjoint ∘ₗ M) w) by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]]
    have heig : (M.adjoint ∘ₗ M) w = (hS.eigenvalues rfl ⟨k - 1, hk_lt⟩ : ℂ) • w :=
      hS.apply_eigenvectorBasis rfl ⟨k - 1, hk_lt⟩
    have hw1 : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    rw [heig, inner_smul_right, hw1, hw_norm]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (M.singularValues_nonneg _)).mp hray

end MatrixBridge

end OMA_mo_478333_Aux

theorem OMA.solution : type_of% @OMA.S_mo_478333.main := by
  intro n k hk1 hkn
  refine ⟨OMA_mo_478333_Aux.dConst k, OMA_mo_478333_Aux.dConst_pos hk1, ?_⟩
  intro A
  set σ : ℝ := A.toEuclideanLin.singularValues (k - 1)
  have hS_bdd : BddAbove {s : ℝ | ∃ U : Matrix (Fin n) (Fin k) ℂ,
      U.conjTranspose * U = 1 ∧
      s = (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1)} := by
    refine ⟨‖A‖, ?_⟩
    rintro s ⟨U, hU, rfl⟩
    have hUnorm : ‖U‖ ≤ 1 := OMA_mo_478333_Aux.l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one U hU
    have hUtnorm : ‖U.conjTranspose‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hUnorm
    calc (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1)
        ≤ ‖U.conjTranspose * A * U‖ := OMA_mo_478333_Aux.singularValues_le_l2_opNorm _ _
      _ ≤ ‖U.conjTranspose * A‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U.conjTranspose‖ * ‖A‖) * ‖U‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  by_cases hσ0 : σ ≤ 0
  · have hS_nonneg : 0 ≤ sSup {s : ℝ | ∃ U : Matrix (Fin n) (Fin k) ℂ,
        U.conjTranspose * U = 1 ∧
        s = (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1)} := by
      by_cases hne : ({s : ℝ | ∃ U : Matrix (Fin n) (Fin k) ℂ,
          U.conjTranspose * U = 1 ∧
          s = (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1)} : Set ℝ).Nonempty
      · obtain ⟨s₀, ⟨U₀, hU₀, rfl⟩⟩ := hne
        exact le_trans (LinearMap.singularValues_nonneg _ _) (le_csSup hS_bdd ⟨U₀, hU₀, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hσ0.trans (mul_nonneg (OMA_mo_478333_Aux.dConst_pos hk1).le hS_nonneg)
  push Not at hσ0
  have hfin_k : k ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by simpa using hkn
  obtain ⟨V, B_inv, hdim, _, _, _, _, hD⟩ :=
    OMA_mo_478333_Aux.ind_subspace A.toEuclideanLin hfin_k hk1 hσ0 k le_rfl
  let b : OrthonormalBasis (Fin k) ℂ V := (stdOrthonormalBasis ℂ V).reindex (finCongr hdim)
  let U : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i j => (b j : EuclideanSpace ℂ (Fin n)) i
  have hU_ortho : U.conjTranspose * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    have hinner : ⟪(b j₁ : EuclideanSpace ℂ (Fin n)), (b j₂ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
        if j₁ = j₂ then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal j₁ j₂
    rw [PiLp.inner_apply] at hinner
    simp only [RCLike.inner_apply] at hinner
    rw [← hinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U, Matrix.of_apply, RCLike.star_def]
    ring
  have hU_lin : U.toEuclideanLin = V.subtype ∘ₗ b.repr.symm.toLinearMap := by
    ext w i
    have hsum : b.repr.symm w = ∑ j : Fin k, w.ofLp j • b j := by
      have h := (b.sum_repr (b.repr.symm w)).symm
      simpa using h
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
    rw [hsum]
    simp [U, Finset.sum_apply, mul_comm]
  have hUt_lin : U.conjTranspose.toEuclideanLin =
      b.repr.toLinearMap ∘ₗ V.orthogonalProjectionOnto.toLinearMap := by
    rw [OMA_mo_478333_Aux.toEuclideanLin_conjTranspose, hU_lin, LinearMap.adjoint_comp,
      OMA_mo_478333_Aux.subtype_adjoint_eq]
    congr 1
    rw [eq_comm, LinearMap.eq_adjoint_iff]
    intro x y
    have h := b.repr.inner_map_map x (b.repr.symm y)
    simpa using h
  have hM_eq : (U.conjTranspose * A * U).toEuclideanLin =
      b.repr.toLinearMap ∘ₗ OMA_mo_478333_Aux.compOp V A.toEuclideanLin ∘ₗ
        b.repr.symm.toLinearMap := by
    rw [OMA_mo_478333_Aux.toEuclideanLin_mul, OMA_mo_478333_Aux.toEuclideanLin_mul,
      hUt_lin, hU_lin]
    simp only [OMA_mo_478333_Aux.compOp, LinearMap.comp_assoc]
  obtain ⟨w, hw_norm, hw_le⟩ :=
    OMA_mo_478333_Aux.exists_unit_vector_norm_le_last_singularValue hk1
      (U.conjTranspose * A * U).toEuclideanLin
  have h_lower : 1 ≤ (OMA_mo_478333_Aux.dConst k / σ) *
      (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1) := by
    calc 1 = ‖w‖ := hw_norm.symm
      _ = ‖b.repr.symm w‖ := (b.repr.symm.norm_map w).symm
      _ ≤ (OMA_mo_478333_Aux.dConst k / σ) *
            ‖OMA_mo_478333_Aux.compOp V A.toEuclideanLin (b.repr.symm w)‖ := hD (b.repr.symm w)
      _ = (OMA_mo_478333_Aux.dConst k / σ) *
            ‖b.repr (OMA_mo_478333_Aux.compOp V A.toEuclideanLin (b.repr.symm w))‖ := by
            rw [b.repr.norm_map]
      _ = (OMA_mo_478333_Aux.dConst k / σ) * ‖(U.conjTranspose * A * U).toEuclideanLin w‖ := by
            rw [hM_eq]; rfl
      _ ≤ (OMA_mo_478333_Aux.dConst k / σ) *
            (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1) :=
            mul_le_mul_of_nonneg_left hw_le
              (div_nonneg (OMA_mo_478333_Aux.dConst_pos hk1).le hσ0.le)
  have hσ_bound : σ ≤ OMA_mo_478333_Aux.dConst k *
      (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1) := by
    have h1 := mul_le_mul_of_nonneg_right h_lower hσ0.le
    calc σ = 1 * σ := (one_mul σ).symm
      _ ≤ (OMA_mo_478333_Aux.dConst k / σ) *
            (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1) * σ := h1
      _ = OMA_mo_478333_Aux.dConst k *
            (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1) := by
            field_simp [hσ0.ne']
  have h_sup : (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1) ≤
      sSup {s : ℝ | ∃ U : Matrix (Fin n) (Fin k) ℂ,
        U.conjTranspose * U = 1 ∧
        s = (U.conjTranspose * A * U).toEuclideanLin.singularValues (k - 1)} :=
    le_csSup hS_bdd ⟨U, hU_ortho, rfl⟩
  exact hσ_bound.trans (mul_le_mul_of_nonneg_left h_sup (OMA_mo_478333_Aux.dConst_pos hk1).le)
