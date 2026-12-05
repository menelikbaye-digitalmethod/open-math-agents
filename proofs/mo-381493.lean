import OMAStatements.S_mo_381493

/-!
# Maximal correlation Gaussian design from a noisy observation

Proof of `OMA.S_mo_381493.main`:
For independent `Y ~ N(0, vy)` and `V ~ N(0, vv)` with `Z = Y + V`:
1. `Z ~ N(0, vy + vv)` and `X_opt = √(vx / (vy + vv)) * Z ~ N(0, vx)`.
2. Orthogonal decomposition `Y = α * Z + W` with `α = vy / (vy + vv)` and
   `W = Y - α * Z` gives `cov[W, Z; P] = 0` for jointly Gaussian `(W, Z)`, hence
   `IndepFun W Z P`, so `cov[g ∘ Z, W; P] = 0` for every measurable `L^2` function `g`.
3. Cauchy-Schwarz for covariance yields `|Corr(g ∘ Z, Y)| ≤ √(vy / (vy + vv)) = Corr(X_opt, Y)`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.P_mo_381493

private lemma variance_eq_param_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    Var[X; P] = v := by
  have hmap : Var[id; P.map X] = Var[X; P] :=
    variance_id_map hX.aemeasurable
  rw [← hmap, hX.map_eq, variance_id_gaussianReal]

private lemma covariance_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    cov[A, B; P] ^ 2 ≤ Var[A; P] * Var[B; P] := by
  set t : ℝ := cov[A, B; P]
  set s : ℝ := Var[B; P]
  by_cases hs : s = 0
  · have hB0 : evariance B P = 0 := by
      have hne : evariance B P ≠ ⊤ := hB.evariance_ne_top
      exact (ENNReal.toReal_eq_zero_iff _).1 hs |>.resolve_right hne
    have hBae : B =ᵐ[P] fun _ => P[B] := (evariance_eq_zero_iff hB.aemeasurable).1 hB0
    have hcov0 : cov[A, B; P] = 0 := by
      rw [covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hBae] with ω hω
      simp [hω]
    have ht0 : t = 0 := hcov0
    simp [ht0, hs]
  · have hs_pos : 0 < s := lt_of_le_of_ne (variance_nonneg B P) (Ne.symm hs)
    have hvar_nonneg : 0 ≤ Var[fun ω => s * A ω - t * B ω; P] := variance_nonneg _ P
    have hvar_exp :
        Var[fun ω => s * A ω - t * B ω; P] =
          s * (s * Var[A; P] - t ^ 2) := by
      rw [variance_fun_sub (hA.const_mul s) (hB.const_mul t)]
      rw [variance_const_mul, variance_const_mul, covariance_const_mul_left,
        covariance_const_mul_right]
      change s ^ 2 * Var[A; P] - 2 * (s * (t * t)) + t ^ 2 * s = s * (s * Var[A; P] - t ^ 2)
      ring
    rw [hvar_exp] at hvar_nonneg
    have hnonneg : 0 ≤ s * Var[A; P] - t ^ 2 :=
      nonneg_of_mul_nonneg_right hvar_nonneg hs_pos
    linarith

end OMA.P_mo_381493

theorem OMA.solution : type_of% @OMA.S_mo_381493.main := by
  intro Ω _ P _ Y V vy vv vx hvy hvv hvx hY hV hYV
  dsimp only
  set Z : Ω → ℝ := fun ω => Y ω + V ω
  set X_opt : Ω → ℝ := fun ω => OMA.S_mo_381493.optimalDesign vx vy vv (Z ω)
  set c : ℝ := OMA.S_mo_381493.optimalScale vx vy vv
  have hvy_pos : (0 : ℝ) < (vy : ℝ) := NNReal.coe_pos.2 hvy
  have hvv_pos : (0 : ℝ) < (vv : ℝ) := NNReal.coe_pos.2 hvv
  have hvx_pos : (0 : ℝ) < (vx : ℝ) := NNReal.coe_pos.2 hvx
  have hsum_pos : (0 : ℝ) < (vy : ℝ) + (vv : ℝ) := add_pos hvy_pos hvv_pos
  have hY_gauss : HasGaussianLaw Y P := hY.hasGaussianLaw
  have hV_gauss : HasGaussianLaw V P := hV.hasGaussianLaw
  have hY_lp2 : MemLp Y 2 P := hY_gauss.memLp_two
  have hV_lp2 : MemLp V 2 P := hV_gauss.memLp_two
  have hZ_lp2 : MemLp Z 2 P := hY_lp2.add hV_lp2
  have hVarY : Var[Y; P] = vy := OMA.P_mo_381493.variance_eq_param_of_hasLaw hY
  have hVarV : Var[V; P] = vv := OMA.P_mo_381493.variance_eq_param_of_hasLaw hV
  have hcovYV : cov[Y, V; P] = 0 := hYV.covariance_eq_zero hY_lp2 hV_lp2
  have hZ_map : P.map Z = gaussianReal 0 (vy + vv) := by
    have hZ_eq : Z = Y + V := rfl
    rw [hZ_eq, show (0 : ℝ) = 0 + 0 from (zero_add 0).symm]
    exact gaussianReal_add_gaussianReal_of_indepFun hYV hY.map_eq hV.map_eq
  have hZ_law : HasLaw Z (gaussianReal 0 (vy + vv)) P :=
    ⟨hY.aemeasurable.add hV.aemeasurable, hZ_map⟩
  have hVarZ : Var[Z; P] = (vy : ℝ) + (vv : ℝ) := by
    rw [OMA.P_mo_381493.variance_eq_param_of_hasLaw hZ_law]
    simp
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = (vx : ℝ) / ((vy : ℝ) + (vv : ℝ)) :=
    Real.sq_sqrt (div_nonneg hvx_pos.le hsum_pos.le)
  have hX_map : P.map X_opt = gaussianReal 0 vx := by
    have hX_eq : X_opt = (fun z => c * z) ∘ Z := rfl
    rw [hX_eq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ_law.aemeasurable,
      hZ_map, gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_add]
      rw [hc_sq]
      field_simp [hsum_pos.ne']
  have hX_law : HasLaw X_opt (gaussianReal 0 vx) P :=
    ⟨hZ_law.aemeasurable.const_mul c, hX_map⟩
  have hVarX : Var[X_opt; P] = vx := OMA.P_mo_381493.variance_eq_param_of_hasLaw hX_law
  have hcovXY : cov[X_opt, Y; P] = c * (vy : ℝ) := by
    change cov[fun ω => c * Z ω, Y; P] = c * (vy : ℝ)
    rw [covariance_const_mul_left]
    change c * cov[Y + V, Y; P] = c * (vy : ℝ)
    rw [covariance_add_left hY_lp2 hV_lp2 hY_lp2,
      covariance_self hY.aemeasurable, covariance_comm V Y, hcovYV, add_zero, hVarY]
  have hcorrX :
      OMA.S_mo_381493.corr X_opt Y P = Real.sqrt ((vy : ℝ) / ((vy : ℝ) + (vv : ℝ))) := by
    rw [OMA.S_mo_381493.corr, hcovXY, hVarX, hVarY]
    have hc_def : c = Real.sqrt (vx : ℝ) / Real.sqrt ((vy : ℝ) + (vv : ℝ)) := by
      rw [show c = Real.sqrt ((vx : ℝ) / ((vy : ℝ) + (vv : ℝ))) from rfl,
        Real.sqrt_div hvx_pos.le]
    rw [hc_def, Real.sqrt_div hvy_pos.le]
    have hsqy : Real.sqrt (vy : ℝ) * Real.sqrt (vy : ℝ) = (vy : ℝ) :=
      Real.mul_self_sqrt hvy_pos.le
    have hsvx : Real.sqrt (vx : ℝ) ≠ 0 := (Real.sqrt_pos.2 hvx_pos).ne'
    have hsvy : Real.sqrt (vy : ℝ) ≠ 0 := (Real.sqrt_pos.2 hvy_pos).ne'
    have hssum : Real.sqrt ((vy : ℝ) + (vv : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hsum_pos).ne'
    calc
      Real.sqrt (vx : ℝ) / Real.sqrt ((vy : ℝ) + (vv : ℝ)) * (vy : ℝ) /
          (Real.sqrt (vx : ℝ) * Real.sqrt (vy : ℝ))
      _ = Real.sqrt (vx : ℝ) / Real.sqrt ((vy : ℝ) + (vv : ℝ)) *
            (Real.sqrt (vy : ℝ) * Real.sqrt (vy : ℝ)) /
            (Real.sqrt (vx : ℝ) * Real.sqrt (vy : ℝ)) := by rw [hsqy]
      _ = Real.sqrt (vy : ℝ) / Real.sqrt ((vy : ℝ) + (vv : ℝ)) := by
            field_simp [hsvx, hsvy, hssum]
  refine ⟨hX_law, hcovXY, hcorrX, ?_⟩
  intro g hg hgZ hgZ_var
  rw [hcorrX]
  set α : ℝ := (vy : ℝ) / ((vy : ℝ) + (vv : ℝ))
  set W : Ω → ℝ := fun ω => Y ω - α * Z ω
  have hα_nonneg : 0 ≤ α := div_nonneg hvy_pos.le hsum_pos.le
  have hW_lp2 : MemLp W 2 P := hY_lp2.sub (hZ_lp2.const_mul α)
  have hYV_gauss : HasGaussianLaw (fun ω => (Y ω, V ω)) P :=
    hYV.hasGaussianLaw hY_gauss hV_gauss
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ContinuousLinearMap.prod
      ((1 - α) • ContinuousLinearMap.fst ℝ ℝ ℝ - α • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hWZ_eq : L ∘ (fun ω => (Y ω, V ω)) = fun ω => (W ω, Z ω) := by
    ext ω
    · simp [L, W, Z]
      ring
    · simp [L, Z]
  have hWZ_gauss : HasGaussianLaw (fun ω => (W ω, Z ω)) P := by
    rw [← hWZ_eq]
    exact hYV_gauss.map L
  have hcovWZ : cov[W, Z; P] = 0 := by
    change cov[fun ω => Y ω - α * Z ω, Z; P] = 0
    rw [covariance_fun_sub_left hY_lp2 (hZ_lp2.const_mul α) hZ_lp2,
      covariance_const_mul_left, covariance_self hZ_law.aemeasurable, hVarZ]
    have hcovYZ : cov[Y, Z; P] = (vy : ℝ) := by
      change cov[Y, Y + V; P] = (vy : ℝ)
      rw [covariance_add_right hY_lp2 hY_lp2 hV_lp2, covariance_self hY.aemeasurable,
        hcovYV, add_zero, hVarY]
    rw [hcovYZ]
    change (vy : ℝ) - (vy : ℝ) / ((vy : ℝ) + (vv : ℝ)) * ((vy : ℝ) + (vv : ℝ)) = 0
    field_simp [hsum_pos.ne']
    ring
  have hWZ_indep : IndepFun W Z P := hWZ_gauss.indepFun_of_covariance_eq_zero hcovWZ
  have hgZW_indep : IndepFun (fun ω => g (Z ω)) W P :=
    (hWZ_indep.symm).comp hg measurable_id
  have hcov_gZW : cov[fun ω => g (Z ω), W; P] = 0 :=
    hgZW_indep.covariance_eq_zero hgZ hW_lp2
  have hcov_gZY : cov[fun ω => g (Z ω), Y; P] = α * cov[fun ω => g (Z ω), Z; P] := by
    have hY_eq : Y = (fun ω => α * Z ω) + W := by
      ext ω
      simp [W]
    calc
      cov[fun ω => g (Z ω), Y; P]
      _ = cov[fun ω => g (Z ω), (fun ω => α * Z ω) + W; P] := by
            conv_lhs => rw [hY_eq]
      _ = cov[fun ω => g (Z ω), fun ω => α * Z ω; P] + cov[fun ω => g (Z ω), W; P] :=
            covariance_add_right hgZ (hZ_lp2.const_mul α) hW_lp2
      _ = α * cov[fun ω => g (Z ω), Z; P] := by
            rw [covariance_const_mul_right, hcov_gZW, add_zero]
  have hcs : cov[fun ω => g (Z ω), Z; P] ^ 2 ≤ Var[fun ω => g (Z ω); P] * Var[Z; P] :=
    OMA.P_mo_381493.covariance_sq_le hgZ hZ_lp2
  have habs_cs :
      |cov[fun ω => g (Z ω), Z; P]| ≤
        Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt ((vy : ℝ) + (vv : ℝ)) := by
    rw [hVarZ] at hcs
    have hrhs_nonneg : 0 ≤ Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt ((vy : ℝ) + (vv : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    refine abs_le.2 (abs_le_of_sq_le_sq' ?_ hrhs_nonneg)
    calc
      cov[fun ω => g (Z ω), Z; P] ^ 2
      _ ≤ Var[fun ω => g (Z ω); P] * ((vy : ℝ) + (vv : ℝ)) := hcs
      _ = (Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt ((vy : ℝ) + (vv : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hgZ_var.le, Real.sq_sqrt hsum_pos.le]
  rw [OMA.S_mo_381493.corr, hcov_gZY, hVarY, abs_div, abs_mul, abs_of_nonneg hα_nonneg]
  have hden_pos : 0 < Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt (vy : ℝ) :=
    mul_pos (Real.sqrt_pos.2 hgZ_var) (Real.sqrt_pos.2 hvy_pos)
  rw [abs_of_pos hden_pos]
  calc
    α * |cov[fun ω => g (Z ω), Z; P]| /
        (Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt (vy : ℝ))
    _ ≤ α * (Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt ((vy : ℝ) + (vv : ℝ))) /
          (Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt (vy : ℝ)) := by
          gcongr
    _ = Real.sqrt ((vy : ℝ) / ((vy : ℝ) + (vv : ℝ))) := by
          rw [Real.sqrt_div hvy_pos.le]
          have hsqy : Real.sqrt (vy : ℝ) * Real.sqrt (vy : ℝ) = (vy : ℝ) :=
            Real.mul_self_sqrt hvy_pos.le
          have hsvz : Real.sqrt Var[fun ω => g (Z ω); P] ≠ 0 :=
            (Real.sqrt_pos.2 hgZ_var).ne'
          have hsvy : Real.sqrt (vy : ℝ) ≠ 0 := (Real.sqrt_pos.2 hvy_pos).ne'
          have hssum : Real.sqrt ((vy : ℝ) + (vv : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hsum_pos).ne'
          have hsqsum : Real.sqrt ((vy : ℝ) + (vv : ℝ)) * Real.sqrt ((vy : ℝ) + (vv : ℝ)) =
              (vy : ℝ) + (vv : ℝ) := Real.mul_self_sqrt hsum_pos.le
          change (vy : ℝ) / ((vy : ℝ) + (vv : ℝ)) *
              (Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt ((vy : ℝ) + (vv : ℝ))) /
              (Real.sqrt Var[fun ω => g (Z ω); P] * Real.sqrt (vy : ℝ)) =
              Real.sqrt (vy : ℝ) / Real.sqrt ((vy : ℝ) + (vv : ℝ))
          field_simp [hsvz, hsvy, hssum]
          nlinarith [hsqy, hsqsum]
