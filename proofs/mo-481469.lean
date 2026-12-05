import OMAStatements.S_mo_481469

namespace OMA_mo_481469

open OMA.S_mo_481469

-- ============================================================================
-- Norm helpers, completeness, and finite dimension (finrank = 5)
-- ============================================================================

private lemma aux_norm (z : Aux) : ‖z‖ = ‖(WithLp.ofLp z).1‖ + ‖(WithLp.ofLp z).2‖ := by
  have h := WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) z
  simpa using h

private lemma plane_norm (y : plane) :
    ‖y‖ = max (max ‖y.1.1.1‖ ‖y.1.1.2‖) (‖(WithLp.ofLp y.1.2).1‖ + ‖(WithLp.ofLp y.1.2).2‖) := by
  change ‖(y : Ambient)‖ = _
  rw [Prod.norm_def, Prod.norm_def, aux_norm]

private lemma x_norm (x : X) :
    ‖x‖ = max (max ‖x.1.1‖ ‖x.1.2‖)
      (max (max ‖x.2.1.1.1‖ ‖x.2.1.1.2‖)
        (‖(WithLp.ofLp x.2.1.2).1‖ + ‖(WithLp.ofLp x.2.1.2).2‖)) := by
  rw [Prod.norm_def, Prod.norm_def, plane_norm]

private lemma isClosed_plane : IsClosed (plane : Set Ambient) :=
  plane.closed_of_finiteDimensional

private lemma completeSpace_plane : CompleteSpace plane :=
  isClosed_plane.completeSpace_coe

private lemma completeSpace_X : CompleteSpace X := by
  have : CompleteSpace plane := completeSpace_plane
  infer_instance

private lemma completeSpace_Op : CompleteSpace Op := by
  have : CompleteSpace X := completeSpace_X
  infer_instance

private noncomputable def planeEquiv : plane ≃ₗ[ℂ] (ℂ × ℂ × ℂ) where
  toFun y := (y.1.1.1, y.1.1.2, (WithLp.ofLp y.1.2).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := ⟨((t.1, t.2.1), WithLp.toLp 1 ((t.1 + t.2.1) / 2, t.2.2)),
    by change (t.1 + t.2.1) / 2 = (t.1 + t.2.1) / 2; rfl⟩
  left_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply (WithLp.equiv 1 (ℂ × ℂ)).injective
      apply Prod.ext
      · exact y.2.symm
      · rfl
  right_inv _ := rfl

private lemma finrank_X : Module.finrank ℂ X = 5 := by
  have hp : Module.finrank ℂ plane = 3 := by
    rw [planeEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hp]

-- ============================================================================
-- Explicit contractive Moore-Penrose pair (opA, opG) and hermitian projection opB
-- ============================================================================

private noncomputable def opA : Op :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ((0, 0), ⟨(x.1, WithLp.toLp 1 ((x.1.1 + x.1.2) / 2, 0)),
          by change (x.1.1 + x.1.2) / 2 = (x.1.1 + x.1.2) / 2; rfl⟩)
      map_add' := fun x y => by
        apply Prod.ext
        · simp
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply (WithLp.equiv 1 (ℂ × ℂ)).injective
            apply Prod.ext
            · change ((x.1.1 + y.1.1) + (x.1.2 + y.1.2)) / 2 =
                (x.1.1 + x.1.2) / 2 + (y.1.1 + y.1.2) / 2
              ring
            · simp
      map_smul' := fun c x => by
        apply Prod.ext
        · simp
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply (WithLp.equiv 1 (ℂ × ℂ)).injective
            apply Prod.ext
            · change (c * x.1.1 + c * x.1.2) / 2 = c * ((x.1.1 + x.1.2) / 2)
              ring
            · simp }
    1
    (fun x => by
      rw [one_mul, x_norm]
      have hx1 : ‖x.1.1‖ ≤ ‖x‖ := le_trans (le_max_left _ _) (le_max_left _ _)
      have hx2 : ‖x.1.2‖ ≤ ‖x‖ := le_trans (le_max_right _ _) (le_max_left _ _)
      have havg : ‖(x.1.1 + x.1.2) / 2‖ ≤ ‖x‖ := by
        rw [norm_div, Complex.norm_ofNat]
        linarith [norm_add_le x.1.1 x.1.2]
      change max (max ‖(0 : ℂ)‖ ‖(0 : ℂ)‖)
          (max (max ‖x.1.1‖ ‖x.1.2‖) (‖(x.1.1 + x.1.2) / 2‖ + ‖(0 : ℂ)‖)) ≤ ‖x‖
      rw [norm_zero, add_zero, max_self]
      exact max_le (norm_nonneg x) (max_le (max_le hx1 hx2) havg))

private noncomputable def opG : Op :=
  LinearMap.mkContinuous
    { toFun := fun x => (x.2.1.1, 0)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
    1
    (fun x => by
      rw [one_mul, x_norm]
      have hv1 : ‖x.2.1.1.1‖ ≤ ‖x‖ :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hv2 : ‖x.2.1.1.2‖ ≤ ‖x‖ :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      change max (max ‖x.2.1.1.1‖ ‖x.2.1.1.2‖)
          (max (max ‖(0 : ℂ)‖ ‖(0 : ℂ)‖) (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖)) ≤ ‖x‖
      rw [norm_zero, add_zero, max_self, max_self]
      exact max_le (max_le hv1 hv2) (norm_nonneg x))

private noncomputable def opB : Op :=
  LinearMap.mkContinuous
    { toFun := fun x => ((x.1.1, 0), 0)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
    1
    (fun x => by
      rw [one_mul, x_norm]
      have hu1 : ‖x.1.1‖ ≤ ‖x‖ := le_trans (le_max_left _ _) (le_max_left _ _)
      change max (max ‖x.1.1‖ ‖(0 : ℂ)‖)
          (max (max ‖(0 : ℂ)‖ ‖(0 : ℂ)‖) (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖)) ≤ ‖x‖
      rw [norm_zero, add_zero, max_self, max_self]
      exact max_le (max_le hu1 (norm_nonneg x)) (norm_nonneg x))

private lemma opA_norm_le : ‖opA‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma opG_norm_le : ‖opG‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma opA_apply (x : X) :
    opA x = ((0, 0), ⟨(x.1, WithLp.toLp 1 ((x.1.1 + x.1.2) / 2, 0)), rfl⟩) := rfl

private lemma opG_apply (x : X) : opG x = (x.2.1.1, 0) := rfl

private lemma opB_apply (x : X) : opB x = ((x.1.1, 0), 0) := rfl

private lemma opA_mul_opG_apply (x : X) :
    (opA * opG) x = ((0, 0), ⟨(x.2.1.1, WithLp.toLp 1 ((x.2.1.1.1 + x.2.1.1.2) / 2, 0)), rfl⟩) := rfl

private lemma opG_mul_opA_apply (x : X) :
    (opG * opA) x = (x.1, 0) := rfl

private lemma opABG_apply (x : X) :
    (opA * opB * opG) x = ((0, 0), ⟨((x.2.1.1.1, 0), WithLp.toLp 1 ((x.2.1.1.1 + 0) / 2, 0)), rfl⟩) := rfl

private lemma opA_mul_opG_mul_opA : opA * opG * opA = opA := by
  ext x <;> rfl

private lemma opG_mul_opA_mul_opG : opG * opA * opG = opG := by
  ext x <;> rfl

private lemma opAG_idem : (opA * opG) * (opA * opG) = opA * opG := by
  ext x <;> rfl

private lemma opGA_idem : (opG * opA) * (opG * opA) = opG * opA := by
  ext x <;> rfl

private lemma opB_idem : opB * opB = opB := by
  ext x <;> rfl

private lemma opABG_idem : (opA * opB * opG) * (opA * opB * opG) = opA * opB * opG := by
  ext x <;> rfl

-- ============================================================================
-- Exponential of an idempotent operator and hermitian checks
-- ============================================================================

private lemma idem_pow_succ {A : Type*} [Monoid A] {p : A} (hp : p * p = p) :
    ∀ n : ℕ, p ^ (n + 1) = p
  | 0 => pow_one p
  | n + 1 => by rw [pow_succ, idem_pow_succ hp n, hp]

private lemma exp_smul_idempotent {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (p : A) (hp : p * p = p) (z : ℂ) :
    NormedSpace.exp (z • p) = 1 + (Complex.exp z - 1) • p := by
  have hcexp : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hshift : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp z - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => z ^ n / (n.factorial : ℂ)) 1).mpr hcexp
    simpa using h
  have hsmul : HasSum (fun n : ℕ => (z ^ (n + 1) / ((n + 1).factorial : ℂ)) • p)
      ((Complex.exp z - 1) • p) :=
    hshift.smul_const p
  have hfull : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (z • p) ^ n)
      (1 + (Complex.exp z - 1) • p) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ i ∈ Finset.range 1, ((i.factorial : ℂ)⁻¹) • (z • p) ^ i = 1 := by
      simp
    rw [h0]
    have heq : (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • (z • p) ^ (n + 1)) =
        (fun n : ℕ => (z ^ (n + 1) / ((n + 1).factorial : ℂ)) • p) := by
      funext n
      rw [smul_pow, idem_pow_succ hp n, smul_smul, div_eq_inv_mul]
    rw [heq]
    simpa [add_sub_cancel_left] using hsmul
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact hfull.tsum_eq

private lemma opNorm_eq_one_of_isometry (T : Op) (hiso : ∀ x : X, ‖T x‖ = ‖x‖) : ‖T‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x => by rw [one_mul, hiso x]
  · let x0 : X := ((1, 0), 0)
    have hx0 : ‖x0‖ = 1 := by
      rw [x_norm]
      simp [x0]
    have hle := ContinuousLinearMap.le_opNorm T x0
    rw [hiso x0, hx0, mul_one] at hle
    exact hle

private lemma herm_opAG : herm (opA * opG) := by
  have : CompleteSpace Op := completeSpace_Op
  intro t
  unfold phaseNorm
  rw [exp_smul_idempotent (opA * opG) opAG_idem ((t : ℂ) * Complex.I)]
  apply opNorm_eq_one_of_isometry
  intro x
  set ζ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hval : (1 + (ζ - 1) • (opA * opG)) x =
      (x.1, ⟨((ζ * x.2.1.1.1, ζ * x.2.1.1.2),
        WithLp.toLp 1 (ζ * (WithLp.ofLp x.2.1.2).1, (WithLp.ofLp x.2.1.2).2)), by
          change ζ * (WithLp.ofLp x.2.1.2).1 = (ζ * x.2.1.1.1 + ζ * x.2.1.1.2) / 2
          have hx : (WithLp.ofLp x.2.1.2).1 = (x.2.1.1.1 + x.2.1.1.2) / 2 := x.2.2
          rw [hx]; ring⟩) := by
    apply Prod.ext
    · apply Prod.ext <;> simp [opA_apply, opG_apply]
    · apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext <;> (simp [opA_apply, opG_apply]; ring)
      · apply (WithLp.equiv 1 (ℂ × ℂ)).injective
        apply Prod.ext
        · change (WithLp.ofLp x.2.1.2).1 + (ζ - 1) * ((x.2.1.1.1 + x.2.1.1.2) / 2) =
            ζ * (WithLp.ofLp x.2.1.2).1
          have hx : (WithLp.ofLp x.2.1.2).1 = (x.2.1.1.1 + x.2.1.1.2) / 2 := x.2.2
          rw [hx]; ring
        · change (WithLp.ofLp x.2.1.2).2 + (ζ - 1) * 0 = (WithLp.ofLp x.2.1.2).2
          ring
  rw [hval, x_norm, x_norm]
  simp only [norm_mul, hζ, one_mul]

private lemma herm_opGA : herm (opG * opA) := by
  have : CompleteSpace Op := completeSpace_Op
  intro t
  unfold phaseNorm
  rw [exp_smul_idempotent (opG * opA) opGA_idem ((t : ℂ) * Complex.I)]
  apply opNorm_eq_one_of_isometry
  intro x
  set ζ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hval : (1 + (ζ - 1) • (opG * opA)) x = ((ζ * x.1.1, ζ * x.1.2), x.2) := by
    apply Prod.ext
    · apply Prod.ext <;> (simp [opG_apply, opA_apply]; ring)
    · simp [opG_apply, opA_apply]
  rw [hval, x_norm, x_norm]
  simp only [norm_mul, hζ, one_mul]

private lemma herm_opB : herm opB := by
  have : CompleteSpace Op := completeSpace_Op
  intro t
  unfold phaseNorm
  rw [exp_smul_idempotent opB opB_idem ((t : ℂ) * Complex.I)]
  apply opNorm_eq_one_of_isometry
  intro x
  set ζ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hval : (1 + (ζ - 1) • opB) x = ((ζ * x.1.1, x.1.2), x.2) := by
    apply Prod.ext
    · apply Prod.ext
      · simp [opB_apply]; ring
      · simp [opB_apply]
    · simp [opB_apply]
  rw [hval, x_norm, x_norm]
  simp only [norm_mul, hζ, one_mul]

private lemma phaseNorm_abg_pi : 2 ≤ phaseNorm (opA * opB * opG) Real.pi := by
  have : CompleteSpace Op := completeSpace_Op
  unfold phaseNorm
  rw [exp_smul_idempotent (opA * opB * opG) opABG_idem ((Real.pi : ℂ) * Complex.I),
    Complex.exp_pi_mul_I]
  let x0 : X := ((0, 0), ⟨((1, -1), WithLp.toLp 1 (0, 1)), by
    change (0 : ℂ) = (1 + -1) / 2; ring⟩)
  have hx0 : ‖x0‖ = 1 := by
    rw [x_norm]
    simp [x0]
  have hval : (1 + (-1 - 1 : ℂ) • (opA * opB * opG)) x0 =
      ((0, 0), ⟨((-1, -1), WithLp.toLp 1 (-1, 1)), by
        change (-1 : ℂ) = (-1 + -1) / 2; ring⟩) := by
    apply Prod.ext
    · apply Prod.ext <;> simp [x0, opA_apply, opB_apply, opG_apply]
    · apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext <;> simp [x0, opA_apply, opB_apply, opG_apply]
      · apply (WithLp.equiv 1 (ℂ × ℂ)).injective
        apply Prod.ext
        · change (0 : ℂ) + (-1 - 1) * ((1 + 0) / 2) = -1; ring
        · change (1 : ℂ) + (-1 - 1) * 0 = 1; ring
  have hnorm_val : ‖(1 + (-1 - 1 : ℂ) • (opA * opB * opG)) x0‖ = 2 := by
    rw [hval, x_norm]
    norm_num
  have hle := ContinuousLinearMap.le_opNorm (1 + (-1 - 1 : ℂ) • (opA * opB * opG)) x0
  rw [hnorm_val, hx0, mul_one] at hle
  exact hle

-- ============================================================================
-- Main theorem assembly
-- ============================================================================

theorem main_proof : CompleteSpace X ∧ CompleteSpace Op ∧ Module.finrank ℂ X = 5 ∧
    ∃ a g b : Op, mp a g ∧ herm b ∧ ¬herm (a * b * g) ∧
      2 ≤ phaseNorm (a * b * g) Real.pi := by
  refine ⟨completeSpace_X, completeSpace_Op, finrank_X, opA, opG, opB, ?_, herm_opB, ?_,
    phaseNorm_abg_pi⟩
  · exact ⟨opA_mul_opG_mul_opA, opG_mul_opA_mul_opG, herm_opAG, herm_opGA,
      opA_norm_le, opG_norm_le⟩
  · intro hh
    have h1 : phaseNorm (opA * opB * opG) Real.pi = 1 := hh Real.pi
    linarith [phaseNorm_abg_pi]

end OMA_mo_481469

theorem OMA.solution : type_of% @OMA.S_mo_481469.main := OMA_mo_481469.main_proof
