import OMAStatements.S_mo_352602

namespace Mo352602Proof

open UpperHalfPlane CongruenceSubgroup ModularForm ModularFormClass CuspFormClass
  SlashInvariantForm SlashInvariantFormClass Matrix Matrix.SpecialLinearGroup
  Complex Filter Topology
open scoped MatrixGroups ModularForm Real Manifold

/-! ### Section 1: Basic lemmas on `Gamma0` and rational power series -/

private lemma one_mem_strictPeriods_Gamma0 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma Gamma0_coe_le_SL (N : ℕ) : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
  rintro g ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

private lemma neg_one_mem_Gamma0_coe (N : ℕ) :
    (-1 : GL (Fin 2) ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  refine ⟨-1, ?_, ?_⟩
  · simp [Gamma0_mem]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.mapGL]

private def IsRatSeries (p : PowerSeries ℂ) : Prop :=
  ∀ n : ℕ, ∃ r : ℚ, p.coeff n = (r : ℂ)

private lemma isRatSeries_zero : IsRatSeries 0 := fun _ ↦ ⟨0, by simp⟩

private lemma isRatSeries_one : IsRatSeries 1 := fun n ↦ by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [PowerSeries.coeff_one, hn]⟩

private lemma isRatSeries_sub {p q : PowerSeries ℂ} (hp : IsRatSeries p) (hq : IsRatSeries q) :
    IsRatSeries (p - q) := fun n ↦ by
  obtain ⟨r₁, hr₁⟩ := hp n
  obtain ⟨r₂, hr₂⟩ := hq n
  exact ⟨r₁ - r₂, by simp [hr₁, hr₂]⟩

private lemma isRatSeries_smul_rat (c : ℚ) {p : PowerSeries ℂ} (hp : IsRatSeries p) :
    IsRatSeries ((c : ℂ) • p) := fun n ↦ by
  obtain ⟨r, hr⟩ := hp n
  exact ⟨c * r, by simp [hr]⟩

private lemma isRatSeries_mul {p q : PowerSeries ℂ} (hp : IsRatSeries p) (hq : IsRatSeries q) :
    IsRatSeries (p * q) := fun n ↦ by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b)]
  have hterm : ∀ i ∈ Finset.range (n + 1), ∃ r : ℚ, p.coeff i * q.coeff (n - i) = (r : ℂ) := by
    intro i _
    obtain ⟨r₁, hr₁⟩ := hp i
    obtain ⟨r₂, hr₂⟩ := hq (n - i)
    exact ⟨r₁ * r₂, by simp [hr₁, hr₂]⟩
  choose f hf using hterm
  refine ⟨∑ i ∈ (Finset.range (n + 1)).attach, f i.1 i.2, ?_⟩
  rw [Rat.cast_sum, ← Finset.sum_attach (Finset.range (n + 1))]
  exact Finset.sum_congr rfl fun i _ ↦ hf i.1 i.2

private lemma isRatSeries_pow {p : PowerSeries ℂ} (hp : IsRatSeries p) (m : ℕ) :
    IsRatSeries (p ^ m) := by
  induction m with
  | zero => simpa using isRatSeries_one
  | succ m ih => rw [pow_succ]; exact isRatSeries_mul ih hp

private lemma isRatSeries_of_mul_right {p q : PowerSeries ℂ} (hpq : IsRatSeries (p * q))
    (hq : IsRatSeries q) (hq0 : q.coeff 0 = 1) : IsRatSeries p := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r, hr⟩ := hpq n
    rw [PowerSeries.coeff_mul] at hr
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ p.coeff a * q.coeff b),
      Finset.sum_range_succ, Nat.sub_self, hq0, mul_one] at hr
    have hprev : ∀ i ∈ Finset.range n, ∃ c : ℚ, p.coeff i * q.coeff (n - i) = (c : ℂ) := by
      intro i hi
      obtain ⟨r₁, hr₁⟩ := ih i (Finset.mem_range.mp hi)
      obtain ⟨r₂, hr₂⟩ := hq (n - i)
      exact ⟨r₁ * r₂, by simp [hr₁, hr₂]⟩
    choose f hf using hprev
    refine ⟨r - ∑ i ∈ (Finset.range n).attach, f i.1 i.2, ?_⟩
    have hsum : ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n - i) =
        ((∑ i ∈ (Finset.range n).attach, f i.1 i.2 : ℚ) : ℂ) := by
      rw [Rat.cast_sum, ← Finset.sum_attach (Finset.range n)]
      exact Finset.sum_congr rfl fun i _ ↦ hf i.1 i.2
    rw [Rat.cast_sub, ← hr, hsum]
    ring

private lemma isRatSeries_qExpansion_E {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    IsRatSeries (qExpansion 1 (ModularForm.E hk)) := by
  intro m
  rw [EisensteinSeries.E_qExpansion_coeff hk hk2 m]
  split_ifs with hm
  · exact ⟨1, by simp⟩
  · refine ⟨-(2 * (k : ℚ) / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ), ?_⟩
    push_cast
    rfl

private lemma isRatSeries_qExpansion_E₄ : IsRatSeries (qExpansion 1 ModularForm.E₄) :=
  isRatSeries_qExpansion_E (by norm_num) ⟨2, rfl⟩

private lemma isRatSeries_qExpansion_E₆ : IsRatSeries (qExpansion 1 ModularForm.E₆) :=
  isRatSeries_qExpansion_E (by norm_num) ⟨3, rfl⟩

private lemma isRatSeries_qExpansion_discriminant :
    IsRatSeries (qExpansion 1 ModularForm.discriminant) := by
  let g : ModularForm 𝒮ℒ 12 :=
    (ModularForm.E₄.pow 3).mcast (by decide) - (ModularForm.E₆.pow 2).mcast (by decide)
  have hfun : (ModularForm.discriminant : ℍ → ℂ) = ((1 / 1728 : ℚ) : ℂ) • (g : ℍ → ℂ) := by
    ext z
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    have h4 : (ModularForm.E₄.pow 3) z = ModularForm.E₄ z ^ 3 :=
      congrFun (ModularForm.coe_pow ModularForm.E₄ 3) z
    have h6 : (ModularForm.E₆.pow 2) z = ModularForm.E₆ z ^ 2 :=
      congrFun (ModularForm.coe_pow ModularForm.E₆ 2) z
    simp [g, h4, h6, div_eq_inv_mul]
  rw [hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ g]
  apply isRatSeries_smul_rat
  have hsub := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
    ((ModularForm.E₄.pow 3).mcast (by decide) : ModularForm 𝒮ℒ 12)
    ((ModularForm.E₆.pow 2).mcast (by decide) : ModularForm 𝒮ℒ 12)
  change IsRatSeries (qExpansion 1 (⇑((ModularForm.E₄.pow 3).mcast (by decide)) -
    ⇑((ModularForm.E₆.pow 2).mcast (by decide))))
  rw [hsub]
  simpa [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] using
    isRatSeries_sub (isRatSeries_pow isRatSeries_qExpansion_E₄ 3)
      (isRatSeries_pow isRatSeries_qExpansion_E₆ 2)

/-! ### Section 2: Level-1 forms of weight `12 * m` as polynomials in `j` -/

private noncomputable def jFun (τ : ℍ) : ℂ :=
  ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

private lemma mdifferentiable_jFun : MDiff jFun :=
  (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private lemma jFun_smul_SL (γ : SL(2, ℤ)) (τ : ℍ) : jFun (γ • τ) = jFun τ := by
  have h1 := SlashInvariantForm.slash_action_eqn'' (ModularForm.E₄.pow 3)
    (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ, rfl⟩) τ
  have h2 := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
    (show (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ, rfl⟩) τ
  simp only [ModularForm.coe_pow, Pi.pow_apply, CuspForm.coe_discriminant] at h1 h2
  have hden : denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) ≠ 0 :=
    zpow_ne_zero _ (denom_ne_zero _ _)
  have hsmul : (γ : GL (Fin 2) ℝ) • τ = γ • τ := rfl
  rw [hsmul] at h1 h2
  simp only [jFun]
  rw [show ((3 : ℕ) : ℤ) * (4 : ℤ) = (12 : ℤ) by norm_num] at h1
  rw [h1, h2]
  field_simp [hden, ModularForm.discriminant_ne_zero τ]

private lemma levelOne_div_discriminant_pow_eq_eval_jFun (m : ℕ)
    (h : ModularForm 𝒮ℒ (12 * (m : ℤ))) :
    ∃ P : Polynomial ℂ, ∀ τ : ℍ, h τ / ModularForm.discriminant τ ^ m = P.eval (jFun τ) := by
  induction m with
  | zero =>
    let h0 : ModularForm 𝒮ℒ 0 := h.mcast (by simp)
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero h0
    refine ⟨Polynomial.C c, fun τ ↦ ?_⟩
    have hτ : h τ = c := by
      have := congrFun hc τ
      simpa [h0] using this
    simp [hτ]
  | succ m ih =>
    let c : ℂ := (qExpansion 1 h).coeff 0
    let ePow : ModularForm 𝒮ℒ (12 * ((m + 1 : ℕ) : ℤ)) :=
      (ModularForm.E₄.pow (3 * (m + 1))).mcast (by push_cast; ring)
    have hePow_zero : (qExpansion 1 ePow).coeff 0 = 1 := by
      have hq : qExpansion 1 ePow = qExpansion 1 ModularForm.E₄ ^ (3 * (m + 1)) := by
        simpa [ePow] using ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL
          ModularForm.E₄ (3 * (m + 1))
      rw [hq, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff,
        EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩, one_pow]
    let g : ModularForm 𝒮ℒ (12 * ((m + 1 : ℕ) : ℤ)) := h - c • ePow
    have hg0 : (qExpansion 1 g).coeff 0 = 0 := by
      have h1 : qExpansion 1 g = qExpansion 1 h - c • qExpansion 1 ePow := by
        change qExpansion 1 (⇑h - ⇑(c • ePow)) = _
        rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL h (c • ePow)]
        change qExpansion 1 h - qExpansion 1 (c • ⇑ePow) = _
        rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c ePow]
      rw [h1, map_sub, PowerSeries.coeff_smul, hePow_zero, smul_eq_mul, mul_one, sub_self]
    let h' : ModularForm 𝒮ℒ (12 * (m : ℤ)) :=
      (CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)).mcast (by push_cast; ring)
    obtain ⟨P', hP'⟩ := ih h'
    refine ⟨Polynomial.C c * Polynomial.X ^ (m + 1) + P', fun τ ↦ ?_⟩
    have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
    have hmul : ModularForm.discriminant τ * h' τ = h τ - c * (ModularForm.E₄ τ ^ 3) ^ (m + 1) := by
      have h1 := ModularForm.discriminant_mul_discriminantEquiv_apply
        (ModularForm.toCuspForm g hg0) τ
      have hpow : (ModularForm.E₄.pow (3 * (m + 1))) τ = (ModularForm.E₄ τ ^ 3) ^ (m + 1) := by
        rw [ModularForm.coe_pow, Pi.pow_apply, pow_mul]
      change ModularForm.discriminant τ *
        (CuspForm.discriminantEquiv (ModularForm.toCuspForm g hg0)) τ = _
      rw [h1]
      change h τ - c * (ModularForm.E₄.pow (3 * (m + 1))) τ = _
      rw [hpow]
    have hdiv : h τ / ModularForm.discriminant τ ^ (m + 1) =
        c * jFun τ ^ (m + 1) + h' τ / ModularForm.discriminant τ ^ m := by
      have hmul' : ModularForm.discriminant τ * h' τ =
          h τ - c * (ModularForm.E₄ τ ^ 3 * ModularForm.E₄ τ ^ (m * 3)) := by
        rw [hmul]
        congr 2
        rw [pow_succ', ← pow_mul, mul_comm 3 m]
      simp only [jFun, div_pow]
      rw [pow_succ]
      field_simp [hΔ]
      linear_combination -hmul'
    rw [hdiv, hP' τ]
    simp

/-! ### Section 3: Level-N matrix `matB`, `E₄CubedN`, `DeltaN`, `jFunN`, and separation -/

private noncomputable def matB (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  Units.mkOfMulEqOne !![(N : ℝ), 0; 0, 1] !![(N : ℝ)⁻¹, 0; 0, 1] (by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN])

private lemma matB_det (N : ℕ) [NeZero N] : (matB N).det.val = (N : ℝ) := by
  simp [matB, Matrix.det_fin_two]

private lemma matB_det_pos (N : ℕ) [NeZero N] : 0 < (matB N).det.val := by
  rw [matB_det]
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))

private lemma matB_smul_coe (N : ℕ) [NeZero N] (τ : ℍ) :
    ((matB N • τ : ℍ) : ℂ) = (N : ℂ) * (τ : ℂ) := by
  change smulAux' (matB N) τ = _
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp [smulAux', UpperHalfPlane.σ, num, denom, matB, hNpos]

private lemma matB_smul_im (N : ℕ) [NeZero N] (τ : ℍ) :
    (matB N • τ).im = (N : ℝ) * τ.im := by
  have h := congrArg Complex.im (matB_smul_coe N τ)
  simpa using h

private lemma matB_denom (N : ℕ) [NeZero N] (τ : ℍ) : denom (matB N) τ = 1 := by
  simp [denom, matB]

private lemma mapGL_val_apply (A : SL(2, ℤ)) (i j : Fin 2) :
    (Units.val (mapGL ℝ A)) i j = (A.1 i j : ℝ) := rfl

private lemma toGL_map_val_apply (A : SL(2, ℤ)) (i j : Fin 2) :
    (Units.val (toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) A))) i j = (A.1 i j : ℝ) := rfl

open ConjAct Pointwise in
private lemma Gamma0_le_conj_matB (N : ℕ) [NeZero N] :
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ≤ toConjAct (matB N)⁻¹ • 𝒮ℒ := by
  rintro g ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, toConjAct_smul]
  rw [SetLike.mem_coe, Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨c', hc'⟩ := hγ
  let M_mat : Matrix (Fin 2) (Fin 2) ℤ := !![γ 0 0, (N : ℤ) * γ 0 1; c', γ 1 1]
  have hdet : M_mat.det = 1 := by
    have hγdet : γ.1.det = 1 := γ.2
    rw [Matrix.det_fin_two] at hγdet ⊢
    simp only [M_mat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination hγdet + γ 0 1 * hc'
  refine ⟨⟨M_mat, hdet⟩, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  ext i j
  have hc'R : (γ 1 0 : ℝ) = (N : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
  have hM : ∀ a b : Fin 2, (Units.val (mapGL ℝ (⟨M_mat, hdet⟩ : SL(2, ℤ)))) a b = (M_mat a b : ℝ) :=
    fun _ _ ↦ rfl
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hM, mapGL_val_apply]
  fin_cases i <;> fin_cases j <;> simp [M_mat, matB, hc'R] <;> ring

/-- Restrict a modular form to a subgroup. -/
private noncomputable def restrictModularForm {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ₁ ≤ Γ₂) (f : ModularForm Γ₂ k) : ModularForm Γ₁ k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (h hg)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

private noncomputable def E₄CubedN (N : ℕ) [NeZero N] :
    ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 12 :=
  restrictModularForm (Gamma0_le_conj_matB N)
    (ModularForm.translate ((ModularForm.E₄.pow 3).mcast (by decide)) (matB N))

private noncomputable def DeltaN (N : ℕ) [NeZero N] :
    ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 12 :=
  restrictModularForm (Gamma0_le_conj_matB N)
    (ModularForm.translate CuspForm.discriminant (matB N))

private lemma E₄CubedN_apply (N : ℕ) [NeZero N] (τ : ℍ) :
    E₄CubedN N τ = (N : ℂ) ^ (11 : ℤ) * ModularForm.E₄ (matB N • τ) ^ 3 := by
  change (⇑((ModularForm.E₄.pow 3).mcast (by decide)) ∣[(12 : ℤ)] matB N) τ = _
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos (matB_det_pos N)]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  simp only [ContinuousAlgEquiv.refl_apply, ModularForm.coe_mcast, ModularForm.coe_pow,
    Pi.pow_apply, matB_det, abs_of_pos hNR, matB_denom, _root_.one_zpow, mul_one,
    Complex.ofReal_natCast]
  ring

private lemma DeltaN_apply (N : ℕ) [NeZero N] (τ : ℍ) :
    DeltaN N τ = (N : ℂ) ^ (11 : ℤ) * ModularForm.discriminant (matB N • τ) := by
  change (⇑CuspForm.discriminant ∣[(12 : ℤ)] matB N) τ = _
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos (matB_det_pos N)]
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  simp only [ContinuousAlgEquiv.refl_apply, CuspForm.coe_discriminant, matB_det,
    abs_of_pos hNR, matB_denom, _root_.one_zpow, mul_one, Complex.ofReal_natCast]
  ring

private lemma DeltaN_ne_zero (N : ℕ) [NeZero N] (τ : ℍ) : DeltaN N τ ≠ 0 := by
  rw [DeltaN_apply]
  refine mul_ne_zero (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    (ModularForm.discriminant_ne_zero _)

private noncomputable def jFunN (N : ℕ) [NeZero N] (τ : ℍ) : ℂ :=
  E₄CubedN N τ / DeltaN N τ

private lemma jFunN_eq_jFun_matB (N : ℕ) [NeZero N] (τ : ℍ) :
    jFunN N τ = jFun (matB N • τ) := by
  simp only [jFunN, E₄CubedN_apply, DeltaN_apply, jFun]
  have hN : ((N : ℂ) ^ (11 : ℤ)) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne N))
  exact mul_div_mul_left _ _ hN

private lemma jFunN_smul_Gamma0 (N : ℕ) [NeZero N] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    jFunN N (γ • τ) = jFunN N τ := by
  have h1 := SlashInvariantForm.slash_action_eqn'' (E₄CubedN N)
    (show (γ : GL (Fin 2) ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) from ⟨γ, hγ, rfl⟩) τ
  have h2 := SlashInvariantForm.slash_action_eqn'' (DeltaN N)
    (show (γ : GL (Fin 2) ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) from ⟨γ, hγ, rfl⟩) τ
  have hden : denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
  have hsmul : (γ : GL (Fin 2) ℝ) • τ = γ • τ := rfl
  rw [hsmul] at h1 h2
  simp only [jFunN, h1, h2]
  field_simp [hden, DeltaN_ne_zero N τ]

private lemma isRatSeries_qExpansion_translate_matB (N : ℕ) [NeZero N] (f : ModularForm 𝒮ℒ 12)
    (hf : IsRatSeries (qExpansion 1 f)) :
    IsRatSeries (qExpansion 1 (restrictModularForm (Gamma0_le_conj_matB N)
      (ModularForm.translate f (matB N)))) := by
  let g := restrictModularForm (Gamma0_le_conj_matB N) (ModularForm.translate f (matB N))
  let c : ℕ → ℂ := fun n ↦ if N ∣ n then (N : ℂ) ^ (11 : ℤ) * (qExpansion 1 f).coeff (n / N) else 0
  have hsum : ∀ τ : ℍ, HasSum (fun n ↦ c n • Function.Periodic.qParam (1 : ℝ) τ ^ n) (g τ) := by
    intro τ
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hgτ : g τ = (N : ℂ) ^ (11 : ℤ) * f (matB N • τ) := by
      change (⇑f ∣[(12 : ℤ)] matB N) τ = _
      rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos (matB_det_pos N)]
      simp only [ContinuousAlgEquiv.refl_apply, matB_det, abs_of_pos hNR, matB_denom,
        _root_.one_zpow, mul_one, Complex.ofReal_natCast]
      ring
    rw [hgτ]
    have hfsum := ModularForm.hasSum_qExpansion one_pos one_mem_strictPeriods_SL (f := f) (matB N • τ)
    have hfsum' := hfsum.mul_left ((N : ℂ) ^ (11 : ℤ))
    have hqpow : ∀ m : ℕ, Function.Periodic.qParam (1 : ℝ) ((matB N • τ : ℍ) : ℂ) ^ m =
        Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ (N * m) := by
      intro m
      simp only [Function.Periodic.qParam, ofReal_one, div_one, matB_smul_coe, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hinj : Function.Injective (fun m : ℕ ↦ N * m) :=
      mul_right_injective₀ (NeZero.ne N)
    refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
    · intro n hn
      have hndvd : ¬ N ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
      simp [c, hndvd]
    · refine hfsum'.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, c, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne N)), smul_eq_mul, hqpow m]
      ring
  intro n
  have hcoeff := ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma0 N)
    hsum n
  rw [← hcoeff]
  simp only [c]
  split_ifs with hdvd
  · obtain ⟨r, hr⟩ := hf (n / N)
    refine ⟨(N : ℚ) ^ 11 * r, ?_⟩
    rw [hr]
    push_cast
    simp [zpow_ofNat]
  · exact ⟨0, by simp⟩

private lemma isRatSeries_qExpansion_E₄CubedN (N : ℕ) [NeZero N] :
    IsRatSeries (qExpansion 1 (E₄CubedN N)) := by
  apply isRatSeries_qExpansion_translate_matB N
  simpa [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] using
    isRatSeries_pow isRatSeries_qExpansion_E₄ 3

private lemma isRatSeries_qExpansion_DeltaN (N : ℕ) [NeZero N] :
    IsRatSeries (qExpansion 1 (DeltaN N)) := by
  exact isRatSeries_qExpansion_translate_matB N (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
    isRatSeries_qExpansion_discriminant

private lemma tendsto_E₄_atImInfty : Tendsto (fun w : ℍ ↦ ModularForm.E₄ w) atImInfty (𝓝 1) := by
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL
  have h0 : cuspFunction 1 (ModularForm.E₄ : ℍ → ℂ) 0 = 1 := by
    have hq0 := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
    simpa [qExpansion_coeff] using hq0
  have ht := hanal.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  rw [h0] at ht
  exact ht.congr fun τ ↦ SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ
    one_mem_strictPeriods_SL one_ne_zero

private lemma tendsto_norm_jFun_mul_exp :
    Tendsto (fun w : ℍ ↦ ‖jFun w‖ * Real.exp (-2 * π * w.im)) atImInfty (𝓝 1) := by
  have hprod : Tendsto (fun w : ℍ ↦ ∏' n : ℕ, (1 - eta_q n w) ^ 24) atImInfty (𝓝 1) :=
    ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow
  have hratio : Tendsto (fun w : ℍ ↦ ModularForm.E₄ w ^ 3 / ∏' n : ℕ, (1 - eta_q n w) ^ 24)
      atImInfty (𝓝 (1 ^ 3 / 1)) :=
    (tendsto_E₄_atImInfty.pow 3).div hprod one_ne_zero
  simp only [one_pow, div_one] at hratio
  have hnorm : Tendsto (fun w : ℍ ↦ ‖ModularForm.E₄ w ^ 3 / ∏' n : ℕ, (1 - eta_q n w) ^ 24‖)
      atImInfty (𝓝 1) := by
    simpa using hratio.norm
  refine hnorm.congr fun w ↦ ?_
  have hΔ := ModularForm.discriminant_eq_q_prod w
  have hqne : Function.Periodic.qParam (1 : ℝ) w ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hqnorm : ‖Function.Periodic.qParam (1 : ℝ) w‖ = Real.exp (-2 * π * w.im) := by
    simp [Function.Periodic.qParam, Complex.norm_exp]
  rw [jFun, hΔ, ← hqnorm, ← norm_mul]
  congr 1
  field_simp [hqne]

private lemma jFunN_eq_iff_mem_Gamma0 (N : ℕ) [NeZero N] (β : SL(2, ℤ))
    (heq : ∀ τ : ℍ, jFun (matB N • (β • τ)) = jFun (matB N • τ)) :
    β ∈ Gamma0 N := by
  set a : ℤ := β 0 0
  set b : ℤ := β 0 1
  set c : ℤ := β 1 0
  set d : ℤ := β 1 1
  have hdetβ : a * d - b * c = 1 := by
    have := β.2
    rwa [Matrix.det_fin_two] at this
  have hcop_ac : Int.gcd a c = 1 := by
    have hdvd1 : (Int.gcd a c : ℤ) ∣ a * d - b * c :=
      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left a c) d)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right a c) b)
    rw [hdetβ] at hdvd1
    exact Nat.dvd_one.mp (Int.ofNat_dvd_left.mp (by simpa using hdvd1))
  set g₀ : ℕ := Int.gcd ((N : ℤ) * a) c
  have hg₀_eq : g₀ = Int.gcd (N : ℤ) c := by
    simp only [g₀, Int.gcd]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.Coprime.gcd_mul_right_cancel N (by simpa [Int.gcd] using hcop_ac)
  have hg₀_dvd_N : g₀ ∣ N := by
    rw [hg₀_eq]
    simpa [Int.gcd] using Nat.gcd_dvd_left N c.natAbs
  have hg₀_pos : 0 < g₀ := Nat.pos_of_ne_zero (fun h0 ↦ NeZero.ne N (zero_dvd_iff.mp (h0 ▸ hg₀_dvd_N)))
  have hg₀_le_N : g₀ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hg₀_dvd_N
  obtain ⟨u, hu⟩ : (g₀ : ℤ) ∣ (N : ℤ) * a := Int.gcd_dvd_left _ _
  obtain ⟨v, hv⟩ : (g₀ : ℤ) ∣ c := Int.gcd_dvd_right _ _
  have hbez := Int.gcd_eq_gcd_ab ((N : ℤ) * a) c
  set x : ℤ := Int.gcdA ((N : ℤ) * a) c
  set y : ℤ := Int.gcdB ((N : ℤ) * a) c
  have hxuyv : x * u + y * v = 1 := by
    have h1 : (g₀ : ℤ) * (x * u + y * v) = (g₀ : ℤ) * 1 := by
      calc (g₀ : ℤ) * (x * u + y * v)
          = ((g₀ : ℤ) * u) * x + ((g₀ : ℤ) * v) * y := by ring
        _ = ((N : ℤ) * a) * x + c * y := by rw [← hu, ← hv]
        _ = (g₀ : ℤ) := hbez.symm
        _ = (g₀ : ℤ) * 1 := by ring
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg₀_pos.ne') h1
  let δ : SL(2, ℤ) := ⟨!![x, y; -v, u], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith⟩
  set r : ℤ := x * ((N : ℤ) * b) + y * d
  set s : ℤ := -v * ((N : ℤ) * b) + u * d
  have hgs : (g₀ : ℤ) * s = N := by
    calc (g₀ : ℤ) * s = -((g₀ : ℤ) * v) * ((N : ℤ) * b) + ((g₀ : ℤ) * u) * d := by ring
      _ = -c * ((N : ℤ) * b) + ((N : ℤ) * a) * d := by rw [← hu, ← hv]
      _ = (N : ℤ) * (a * d - b * c) := by ring
      _ = N := by rw [hdetβ, mul_one]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have hsZ : 0 < s := by nlinarith [Nat.pos_of_ne_zero (NeZero.ne N)]
    exact_mod_cast hsZ
  have hg₀_posR : (0 : ℝ) < (g₀ : ℝ) := Nat.cast_pos.mpr hg₀_pos
  let U : GL (Fin 2) ℝ := Units.mkOfMulEqOne !![(g₀ : ℝ), (r : ℝ); 0, (s : ℝ)]
    !![(g₀ : ℝ)⁻¹, -(r : ℝ) / ((g₀ : ℝ) * (s : ℝ)); 0, (s : ℝ)⁻¹] (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        (field_simp [hg₀_posR.ne', hs_pos.ne']; try ring))
  have hmat : (δ : GL (Fin 2) ℝ) * matB N * (β : GL (Fin 2) ℝ) = U := by
    apply Units.ext
    ext i j
    have huR : (N : ℝ) * (a : ℝ) = (g₀ : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hvR : (c : ℝ) = (g₀ : ℝ) * (v : ℝ) := by exact_mod_cast hv
    have hxuyvR : (x : ℝ) * (u : ℝ) + (y : ℝ) * (v : ℝ) = 1 := by exact_mod_cast hxuyv
    have hrR : (r : ℝ) = (x : ℝ) * ((N : ℝ) * (b : ℝ)) + (y : ℝ) * (d : ℝ) := by exact_mod_cast rfl
    have hsR : (s : ℝ) = -(v : ℝ) * ((N : ℝ) * (b : ℝ)) + (u : ℝ) * (d : ℝ) := by exact_mod_cast rfl
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, toGL_map_val_apply]
    fin_cases i <;> fin_cases j <;>
      simp [U, δ, matB]
    · linear_combination (x : ℝ) * huR + (y : ℝ) * hvR + (g₀ : ℝ) * hxuyvR
    · linear_combination -hrR
    · linear_combination -(v : ℝ) * huR + (u : ℝ) * hvR
    · linear_combination -hsR
  have hU_det : U.det.val = (g₀ : ℝ) * (s : ℝ) := by
    simp [U, Matrix.det_fin_two]
  have hU_im : ∀ τ : ℍ, (U • τ).im = ((g₀ : ℝ) / (s : ℝ)) * τ.im := by
    intro τ
    change (smulAux' U τ).im = _
    rw [smulAux'_im, hU_det, abs_of_pos (mul_pos hg₀_posR hs_pos)]
    simp only [U, denom, Units.val_mkOfMulEqOne, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_zero, zero_mul, zero_add, Complex.normSq_ofReal]
    field_simp [hs_pos.ne']
    rfl
  have hjU : ∀ τ : ℍ, jFun (U • τ) = jFun (matB N • τ) := by
    intro τ
    have h1 : U • τ = δ • (matB N • (β • τ)) := by
      change U • τ = (δ : GL (Fin 2) ℝ) • (matB N • ((β : GL (Fin 2) ℝ) • τ))
      rw [← mul_smul, ← mul_smul]
      exact congrArg (· • τ) hmat.symm
    rw [h1, jFun_smul_SL δ, heq τ]
  let ray : ℝ → ℍ := fun t ↦ if ht : 0 < t then ⟨t * Complex.I, by simpa using ht⟩ else UpperHalfPlane.I
  have hray_im : ∀ᶠ t : ℝ in atTop, (ray t).im = t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [ray, ht]
  have h1_im : Tendsto (fun t : ℝ ↦ (matB N • ray t).im) atTop atTop := by
    refine Tendsto.congr' ?_ (Tendsto.const_mul_atTop (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) tendsto_id)
    filter_upwards [hray_im] with t ht
    simp [matB_smul_im, ht]
  have h2_im : Tendsto (fun t : ℝ ↦ (U • ray t).im) atTop atTop := by
    refine Tendsto.congr' ?_ (Tendsto.const_mul_atTop (div_pos hg₀_posR hs_pos) tendsto_id)
    filter_upwards [hray_im] with t ht
    simp [hU_im, ht]
  have ht1 : Tendsto (fun t : ℝ ↦ ‖jFun (matB N • ray t)‖ * Real.exp (-2 * π * (matB N • ray t).im))
      atTop (𝓝 1) :=
    tendsto_norm_jFun_mul_exp.comp (tendsto_comap_iff.mpr h1_im)
  have ht2 : Tendsto (fun t : ℝ ↦ ‖jFun (U • ray t)‖ * Real.exp (-2 * π * (U • ray t).im))
      atTop (𝓝 1) :=
    tendsto_norm_jFun_mul_exp.comp (tendsto_comap_iff.mpr h2_im)
  have hdiv : Tendsto (fun t : ℝ ↦
      (‖jFun (U • ray t)‖ * Real.exp (-2 * π * (U • ray t).im)) /
      (‖jFun (matB N • ray t)‖ * Real.exp (-2 * π * (matB N • ray t).im)))
      atTop (𝓝 (1 / 1)) :=
    ht2.div ht1 one_ne_zero
  rw [div_one] at hdiv
  have hexp_tendsto : Tendsto (fun t : ℝ ↦ Real.exp (2 * π * ((N : ℝ) - (g₀ : ℝ) / (s : ℝ)) * t))
      atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    have hne : ∀ᶠ t : ℝ in atTop, ‖jFun (matB N • ray t)‖ ≠ 0 := by
      filter_upwards [ht1.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
      intro h0
      simp [h0] at ht
    filter_upwards [hray_im, hne] with t ht hjt
    rw [hjU (ray t), matB_smul_im, hU_im, ht]
    rw [mul_div_mul_left _ _ hjt, ← Real.exp_sub]
    congr 1
    ring
  have hcoeff_le : (N : ℝ) - (g₀ : ℝ) / (s : ℝ) ≤ 0 := by
    by_contra! hpos
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (2 * π * ((N : ℝ) - (g₀ : ℝ) / (s : ℝ)) * t))
        atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (mul_pos Real.two_pi_pos hpos) tendsto_id)
    exact not_tendsto_nhds_of_tendsto_atTop hlim 1 hexp_tendsto
  have hg₀sR : (g₀ : ℝ) * (s : ℝ) = (N : ℝ) := by exact_mod_cast hgs
  have hg₀_sq : (N : ℝ) ^ 2 ≤ (g₀ : ℝ) ^ 2 := by
    have h1 : (N : ℝ) * (s : ℝ) ≤ (g₀ : ℝ) :=
      (le_div_iff₀ hs_pos).mp (sub_nonpos.mp hcoeff_le)
    nlinarith [hg₀sR]
  have hg₀_ge_N : N ≤ g₀ := by
    have : (N : ℝ) ≤ (g₀ : ℝ) := by nlinarith [hg₀_posR]
    exact_mod_cast this
  have hg₀_eq_N : g₀ = N := le_antisymm hg₀_le_N hg₀_ge_N
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 : (g₀ : ℤ) ∣ c := Int.gcd_dvd_right _ _
  rwa [hg₀_eq_N] at h1

/-! ### Section 4: Holomorphic ring `HolFun`, fraction field `MerFun`, Lagrange interpolation, and `ℂ(j, j_N)` -/

private def HolFun : Subring (ℍ → ℂ) where
  carrier := {f | MDiff f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := mdifferentiable_const
  add_mem' hf hg := hf.add hg
  zero_mem' := mdifferentiable_const
  neg_mem' hf := hf.neg

private instance : Nontrivial HolFun :=
  ⟨⟨0, 1, fun h ↦ by
    have := congrFun (congrArg Subtype.val h) UpperHalfPlane.I
    simp at this⟩⟩

private instance : NoZeroDivisors HolFun where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hfun : (a : ℍ → ℂ) * (b : ℍ → ℂ) = 0 := congrArg Subtype.val hab
    rcases (UpperHalfPlane.mul_eq_zero_iff a.2 b.2).mp hfun with ha | hb
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext hb)

private instance : IsDomain HolFun := NoZeroDivisors.to_isDomain _

private abbrev MerFun := FractionRing HolFun

private noncomputable def toMer : HolFun →+* MerFun := algebraMap HolFun MerFun

private lemma toMer_injective : Function.Injective toMer :=
  IsFractionRing.injective HolFun MerFun

private noncomputable def C_hol : ℂ →+* HolFun where
  toFun c := ⟨Function.const ℍ c, mdifferentiable_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def C_mer : ℂ →+* MerFun := toMer.comp C_hol

private noncomputable def j_hol : HolFun := ⟨jFun, mdifferentiable_jFun⟩

private noncomputable def j_mer : MerFun := toMer j_hol

private noncomputable def delta_hol : HolFun :=
  ⟨ModularForm.discriminant, CuspForm.discriminant.holo'⟩

private lemma delta_hol_ne_zero : delta_hol ≠ 0 := fun h ↦
  ModularForm.discriminant_ne_zero UpperHalfPlane.I
    (congrFun (congrArg Subtype.val h) UpperHalfPlane.I)

private lemma toMer_delta_ne_zero : toMer delta_hol ≠ 0 := by
  intro h
  exact delta_hol_ne_zero (toMer_injective (by simpa using h))

private noncomputable def jN_hol (N : ℕ) [NeZero N] : HolFun :=
  ⟨jFunN N, (E₄CubedN N).holo'.div (DeltaN N).holo' (DeltaN_ne_zero N)⟩

private noncomputable def jN_mer (N : ℕ) [NeZero N] : MerFun := toMer (jN_hol N)

private noncomputable def K1 : Subfield MerFun := Subfield.closure (Set.range C_mer ∪ {j_mer})

private noncomputable def KN (N : ℕ) [NeZero N] : Subfield MerFun :=
  Subfield.closure (Set.range C_mer ∪ {j_mer, jN_mer N})

private noncomputable def KN_rat (N : ℕ) [NeZero N] : Subfield MerFun :=
  Subfield.closure {j_mer, jN_mer N}

private lemma C_mer_mem_K1 (c : ℂ) : C_mer c ∈ K1 :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)

private lemma j_mer_mem_K1 : j_mer ∈ K1 :=
  Subfield.subset_closure (Or.inr rfl)

private lemma K1_le_KN (N : ℕ) [NeZero N] : K1 ≤ KN N := by
  apply Subfield.closure_mono
  rintro x (hx | rfl)
  · exact Or.inl hx
  · exact Or.inr (Or.inl rfl)

private lemma KN_eq_closure_K1_jN (N : ℕ) [NeZero N] :
    Subfield.closure ((K1 : Set MerFun) ∪ {jN_mer N}) = KN N := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro x (hx | rfl)
    · exact K1_le_KN N hx
    · exact Subfield.subset_closure (Or.inr (Or.inr rfl))
  · rw [KN, Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | rfl | rfl)
    · exact Subfield.subset_closure (Or.inl (C_mer_mem_K1 c))
    · exact Subfield.subset_closure (Or.inl j_mer_mem_K1)
    · exact Subfield.subset_closure (Or.inr rfl)

private lemma eval_map_C_hol_apply (P : Polynomial ℂ) (τ : ℍ) :
    ((P.map C_hol).eval j_hol).1 τ = P.eval (jFun τ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.map_add, Subring.coe_add, Pi.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.map_monomial, Subring.coe_mul,
      Subring.coe_pow, Pi.mul_apply, Pi.pow_apply]
    rfl

private lemma toMer_eval_poly_jFun (P : Polynomial ℂ) (f : HolFun)
    (hf : ∀ τ : ℍ, f.1 τ = P.eval (jFun τ)) :
    toMer f = (P.map C_mer).eval j_mer := by
  have h1 : f = (P.map C_hol).eval j_hol := by
    apply Subtype.ext
    funext τ
    rw [hf τ, eval_map_C_hol_apply]
  rw [h1]
  have hmap : toMer ((P.map C_hol).eval j_hol) =
      ((P.map C_hol).map toMer).eval (toMer j_hol) := by
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  rw [hmap, Polynomial.map_map]
  rfl

private lemma eval_map_C_mer_mem_K1 (P : Polynomial ℂ) : (P.map C_mer).eval j_mer ∈ K1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.map_add, Polynomial.eval_add] using K1.add_mem hp hq
  | monomial n a =>
    simpa only [Polynomial.map_monomial, Polynomial.eval_monomial] using
      K1.mul_mem (C_mer_mem_K1 a) (K1.pow_mem j_mer_mem_K1 n)

private lemma levelOne_div_delta_pow_mem_K1 (m : ℕ) (h : ModularForm 𝒮ℒ (12 * (m : ℤ))) :
    toMer ⟨h, h.holo'⟩ / toMer delta_hol ^ m ∈ K1 := by
  obtain ⟨P, hP⟩ := levelOne_div_discriminant_pow_eq_eval_jFun m h
  let f : HolFun :=
    ⟨fun τ ↦ h τ / ModularForm.discriminant τ ^ m,
      h.holo'.div (CuspForm.discriminant.holo'.pow m)
        (fun τ ↦ pow_ne_zero m (ModularForm.discriminant_ne_zero τ))⟩
  have hf_mul : f * delta_hol ^ m = ⟨h, h.holo'⟩ := by
    apply Subtype.ext
    funext τ
    simp only [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply, f, delta_hol]
    exact div_mul_cancel₀ _ (pow_ne_zero m (ModularForm.discriminant_ne_zero τ))
  have hf_eq : toMer f = toMer ⟨h, h.holo'⟩ / toMer delta_hol ^ m := by
    rw [eq_div_iff (pow_ne_zero m toMer_delta_ne_zero), ← map_pow, ← map_mul, hf_mul]
  rw [← hf_eq, toMer_eval_poly_jFun P f hP]
  exact eval_map_C_mer_mem_K1 P

private lemma levelOne_div_mem_K1 (m : ℕ) (h₁ h₂ : ModularForm 𝒮ℒ (12 * (m : ℤ)))
    (hh₂ : (h₂ : ℍ → ℂ) ≠ 0) :
    toMer ⟨h₁, h₁.holo'⟩ / toMer ⟨h₂, h₂.holo'⟩ ∈ K1 := by
  have h1 := levelOne_div_delta_pow_mem_K1 m h₁
  have h2 := levelOne_div_delta_pow_mem_K1 m h₂
  have hΔ : toMer delta_hol ^ m ≠ 0 := pow_ne_zero m toMer_delta_ne_zero
  have hh₂' : toMer ⟨h₂, h₂.holo'⟩ ≠ 0 := by
    intro h0
    have : (⟨h₂, h₂.holo'⟩ : HolFun) = 0 := toMer_injective (by simpa using h0)
    exact hh₂ (congrArg Subtype.val this)
  have heq : toMer ⟨h₁, h₁.holo'⟩ / toMer ⟨h₂, h₂.holo'⟩ =
      (toMer ⟨h₁, h₁.holo'⟩ / toMer delta_hol ^ m) /
      (toMer ⟨h₂, h₂.holo'⟩ / toMer delta_hol ^ m) := by
    field_simp [hΔ, hh₂']
  rw [heq]
  exact K1.div_mem h1 h2

private noncomputable def modularFormOfEquivariantSum {ℋ : Subgroup (GL (Fin 2) ℝ)}
    {α : Type*} [Fintype α] [MulAction ℋ α] {W : ℤ}
    (u : α → ℍ → ℂ)
    (hslash : ∀ (h : GL (Fin 2) ℝ) (hh : h ∈ ℋ) (a : α),
      u a ∣[W] h = u ((⟨h, hh⟩ : ℋ)⁻¹ • a))
    (hholo : ∀ a : α, MDiff (u a))
    (hbdd : ∀ a : α, ∀ {c : OnePoint ℝ}, IsCusp c ℋ → c.IsBoundedAt (u a) W) :
    ModularForm ℋ W where
  toFun := ∑ a : α, u a
  slash_action_eq' h hh := by
    simpa [SlashAction.sum_slash, hslash h hh] using
      Equiv.sum_comp (MulAction.toPerm (⟨h, hh⟩ : ℋ)⁻¹) u
  holo' := by
    classical
    change MDiff (∑ a ∈ Finset.univ, u a)
    induction (Finset.univ : Finset α) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact mdifferentiable_const
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hholo a).add ih
  bdd_at_cusps' hc g hg := by
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, SlashAction.sum_slash, Finset.sum_fn]
    exact .fun_sum fun a _ ↦ hbdd a hc g hg

private lemma quotientFunc_holo {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : ModularForm 𝒢 k) (q : ℋ ⧸ (𝒢.subgroupOf ℋ)) :
    MDiff (SlashInvariantForm.quotientFunc f q) := by
  induction q using Quotient.inductionOn with
  | h r => exact (ModularForm.translate f r.val⁻¹).holo'

private lemma quotientFunc_bdd {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ] {k : ℤ}
    (f : ModularForm 𝒢 k) (q : ℋ ⧸ (𝒢.subgroupOf ℋ)) {c : OnePoint ℝ} (hc : IsCusp c ℋ) :
    c.IsBoundedAt (SlashInvariantForm.quotientFunc f q) k := by
  induction q using Quotient.inductionOn with
  | h r =>
    intro γ hγ
    exact (ModularForm.translate f r.val⁻¹).bdd_at_cusps'
      (by simpa using hc.of_isFiniteRelIndex_conj r.2) γ hγ

private lemma isBoundedAt_mul {c : OnePoint ℝ} {u v : ℍ → ℂ} {k₁ k₂ : ℤ}
    (hu : c.IsBoundedAt u k₁) (hv : c.IsBoundedAt v k₂) :
    c.IsBoundedAt (u * v) (k₁ + k₂) := by
  intro γ hγ
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, ModularForm.mul_slash]
  exact ((hu γ hγ).mul (hv γ hγ)).const_smul_left _

private lemma isBoundedAt_finset_prod {ι : Type*} {c : OnePoint ℝ} {s : Finset ι} {u : ι → ℍ → ℂ} {k : ℤ}
    (hu : ∀ i ∈ s, c.IsBoundedAt (u i) k) :
    c.IsBoundedAt (∏ i ∈ s, u i) (k * (s.card : ℤ)) := by
  intro γ hγ
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, ModularForm.prod_slash]
  apply Asymptotics.IsBigO.const_smul_left
  rw [show (1 : ℍ → ℝ) = (fun _ ↦ ∏ _i ∈ s, (1 : ℝ)) by ext; simp, Finset.prod_fn]
  exact Asymptotics.IsBigO.finsetProd fun i hi ↦ hu i hi γ hγ

private lemma isBoundedAt_pow {c : OnePoint ℝ} {u : ℍ → ℂ} {k : ℤ}
    (hu : c.IsBoundedAt u k) (m : ℕ) :
    c.IsBoundedAt (u ^ m) (k * (m : ℤ)) := by
  have h1 := isBoundedAt_finset_prod (s := (Finset.univ : Finset (Fin m)))
    (u := fun _ ↦ u) (k := k) (fun _ _ ↦ hu)
  simpa [Finset.prod_const, Finset.card_univ] using h1

private lemma pow_slash_of_hasDetOne {ℋ : Subgroup (GL (Fin 2) ℝ)} [ℋ.HasDetOne]
    {h : GL (Fin 2) ℝ} (hh : h ∈ ℋ) {u : ℍ → ℂ} {k : ℤ} (m : ℕ) :
    (u ^ m) ∣[k * (m : ℤ)] h = (u ∣[k] h) ^ m := by
  have h1 := ModularForm.prod_slash (s := (Finset.univ : Finset (Fin m)))
    (f := fun _ ↦ u) (k := k) (g := h)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [h1, Subgroup.HasDetPlusMinusOne.abs_det hh, _root_.one_zpow, one_smul]

private lemma prod_slash_of_hasDetOne {ι : Type*} {ℋ : Subgroup (GL (Fin 2) ℝ)} [ℋ.HasDetOne]
    {h : GL (Fin 2) ℝ} (hh : h ∈ ℋ) {s : Finset ι} {u : ι → ℍ → ℂ} {k : ℤ} :
    (∏ i ∈ s, u i) ∣[k * (s.card : ℤ)] h = ∏ i ∈ s, (u i ∣[k] h) := by
  rw [ModularForm.prod_slash, Subgroup.HasDetPlusMinusOne.abs_det hh, _root_.one_zpow, one_smul]

private lemma mul_slash_of_hasDetOne {ℋ : Subgroup (GL (Fin 2) ℝ)} [ℋ.HasDetOne]
    {h : GL (Fin 2) ℝ} (hh : h ∈ ℋ) {u v : ℍ → ℂ} {k₁ k₂ : ℤ} :
    (u * v) ∣[k₁ + k₂] h = (u ∣[k₁] h) * (v ∣[k₂] h) := by
  rw [ModularForm.mul_slash, Subgroup.HasDetPlusMinusOne.abs_det hh, one_smul]

private lemma prod_X_sub_C_eq_sum_powerset {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (y : ι → K) :
    ∏ i ∈ s, (Polynomial.X - Polynomial.C (y i)) =
      ∑ I ∈ s.powerset, Polynomial.C ((-1 : K) ^ I.card * ∏ i ∈ I, y i) *
        Polynomial.X ^ (s.card - I.card) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, sub_mul, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun I hI ↦ ?_
          have hcard : I.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hI)
          rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hcard, pow_succ']
          ring
        · refine Finset.sum_congr rfl fun I hI ↦ ?_
          have haI : a ∉ I := fun h ↦ ha (Finset.mem_powerset.mp hI h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haI,
            Nat.succ_sub_succ, Finset.prod_insert haI, pow_succ]
          simp only [map_mul, map_neg, map_one]
          ring
      · intro I hI J hJ hIJ
        have haI : a ∉ I := fun h ↦ ha (Finset.mem_powerset.mp hI h)
        have haJ : a ∉ J := fun h ↦ ha (Finset.mem_powerset.mp hJ h)
        have := congrArg (fun t ↦ t.erase a) hIJ
        simpa [Finset.erase_insert haI, Finset.erase_insert haJ] using this
    · rw [Finset.disjoint_left]
      intro I hI hI'
      rcases Finset.mem_image.mp hI' with ⟨J, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hI (Finset.mem_insert_self a J))

private lemma prod_X_sub_C_coeff_eq {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (y : ι → K) (k : ℕ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (y i))).coeff k =
      if k ≤ s.card then
        (-1 : K) ^ (s.card - k) * ∑ I ∈ s.powersetCard (s.card - k), ∏ i ∈ I, y i
      else 0 := by
  rw [prod_X_sub_C_eq_sum_powerset, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : s.powerset.filter (fun I ↦ k = s.card - I.card) = s.powersetCard (s.card - k) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hIs, rfl⟩
        have hle : I.card ≤ s.card := Finset.card_le_card hIs
        exact ⟨hIs, by omega⟩
      · rintro ⟨hIs, hcard⟩
        exact ⟨hIs, by omega⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(Finset.mem_powersetCard.mp hI).2]
  · refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [if_neg]
    have hle : s.card - I.card ≤ s.card := Nat.sub_le _ _
    omega

private lemma poly_div_X_sub_C_eq {F : Type*} [Field F] (Q : Polynomial F) (D : ℕ)
    (hD : Q.natDegree ≤ D) (a : F) (ha : Q.eval a = 0) :
    (Polynomial.X - Polynomial.C a) *
      ∑ r ∈ Finset.range D,
        Polynomial.C (∑ s ∈ Finset.range (D + 1), if r < s then Q.coeff s * a ^ (s - 1 - r) else 0) *
          Polynomial.X ^ r = Q := by
  have hQ_sum : Q = ∑ s ∈ Finset.range (D + 1), Polynomial.C (Q.coeff s) * Polynomial.X ^ s := by
    conv_lhs => rw [Polynomial.as_sum_range' Q (D + 1) (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hQ_eval : Polynomial.C (Q.eval a) =
      ∑ s ∈ Finset.range (D + 1), Polynomial.C (Q.coeff s) * Polynomial.C (a ^ s) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul]
  have hsub : Q = ∑ s ∈ Finset.range (D + 1),
      Polynomial.C (Q.coeff s) * (Polynomial.X ^ s - Polynomial.C (a ^ s)) := by
    calc Q = Q - Polynomial.C (Q.eval a) := by simp [ha]
      _ = (∑ s ∈ Finset.range (D + 1), Polynomial.C (Q.coeff s) * Polynomial.X ^ s) -
          (∑ s ∈ Finset.range (D + 1), Polynomial.C (Q.coeff s) * Polynomial.C (a ^ s)) := by
        rw [← hQ_sum, ← hQ_eval]
      _ = ∑ s ∈ Finset.range (D + 1),
          Polynomial.C (Q.coeff s) * (Polynomial.X ^ s - Polynomial.C (a ^ s)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hfactor : ∀ s ∈ Finset.range (D + 1),
      Polynomial.X ^ s - Polynomial.C (a ^ s) =
        (Polynomial.X - Polynomial.C a) *
          ∑ r ∈ Finset.range D, if r < s then Polynomial.C (a ^ (s - 1 - r)) * Polynomial.X ^ r else 0 := by
    intro s hs
    have hsD : s ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hgeom : (∑ r ∈ Finset.range s, Polynomial.X ^ r * Polynomial.C a ^ (s - 1 - r)) *
        (Polynomial.X - Polynomial.C a) = Polynomial.X ^ s - Polynomial.C a ^ s :=
      geom_sum₂_mul Polynomial.X (Polynomial.C a) s
    rw [map_pow, ← hgeom, mul_comm]
    congr 1
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range D).filter (fun r ↦ r < s) = Finset.range s := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_pow, mul_comm]
  trans ∑ s ∈ Finset.range (D + 1),
      Polynomial.C (Q.coeff s) *
        ((Polynomial.X - Polynomial.C a) *
          ∑ r ∈ Finset.range D, if r < s then Polynomial.C (a ^ (s - 1 - r)) * Polynomial.X ^ r else 0)
  · simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hrs
    · rw [map_mul]; ring
    · simp
  · conv_rhs => rw [hsub]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hfactor s hs]

private lemma mem_adjoin_of_lagrange {F : Type*} [Field F] (K : Subfield F)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (y H : ι → F)
    (hy_inj : ∀ i, i ≠ i₀ → y i ≠ y i₀)
    (hQ : ∀ k : ℕ, (∏ i : ι, (Polynomial.X - Polynomial.C (y i))).coeff k ∈ K)
    (hS : ∀ m : ℕ, (∑ i : ι, H i * y i ^ m) ∈ K) :
    H i₀ ∈ Subfield.closure ((K : Set F) ∪ {y i₀}) := by
  let L := Subfield.closure ((K : Set F) ∪ {y i₀})
  have hK_le : K ≤ L := fun x hx ↦ Subfield.subset_closure (Or.inl hx)
  have hy₀_mem : y i₀ ∈ L := Subfield.subset_closure (Or.inr rfl)
  let Q : Polynomial F := ∏ i : ι, (Polynomial.X - Polynomial.C (y i))
  let D : ℕ := Fintype.card ι
  have hD : Q.natDegree ≤ D := by
    calc Q.natDegree ≤ ∑ _i : ι, (Polynomial.X - Polynomial.C (y _i)).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ _
      _ = D := by simp [D]
  let T : ι → Polynomial F := fun i ↦
    ∑ r ∈ Finset.range D,
      Polynomial.C (∑ s ∈ Finset.range (D + 1), if r < s then Q.coeff s * y i ^ (s - 1 - r) else 0) *
        Polynomial.X ^ r
  have hT_eq : ∀ i : ι, ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y j)) = T i := by
    intro i
    have hQi : Q.eval (y i) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hmul1 : (Polynomial.X - Polynomial.C (y i)) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y j)) = Q :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (y j)) (Finset.mem_univ i)
    have hmul2 : (Polynomial.X - Polynomial.C (y i)) * T i = Q :=
      poly_div_X_sub_C_eq Q D hD (y i) hQi
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (y i)) (hmul1.trans hmul2.symm)
  let R : Polynomial F :=
    ∑ i : ι, Polynomial.C (H i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y j))
  have hR_eval1 : R.eval (y i₀) = H i₀ * ∏ j ∈ Finset.univ.erase i₀, (y i₀ - y j) := by
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single i₀]
    · intro i _ hi
      have hzero : ∏ j ∈ Finset.univ.erase i, (y i₀ - y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₀⟩) (sub_self _)
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hR_mem : R.eval (y i₀) ∈ L := by
    have hR_eq : R = ∑ r ∈ Finset.range D,
        Polynomial.C (∑ s ∈ Finset.range (D + 1),
          if r < s then Q.coeff s * (∑ i : ι, H i * y i ^ (s - 1 - r)) else 0) *
          Polynomial.X ^ r := by
      simp only [R, hT_eq, T, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : ∀ i : ι, Polynomial.C (H i) *
          (Polynomial.C (∑ s ∈ Finset.range (D + 1), if r < s then Q.coeff s * y i ^ (s - 1 - r) else 0) *
            Polynomial.X ^ r) =
          Polynomial.C (H i * ∑ s ∈ Finset.range (D + 1), if r < s then Q.coeff s * y i ^ (s - 1 - r) else 0) *
            Polynomial.X ^ r := by
        intro i; rw [map_mul]; ring
      simp_rw [h1, ← Finset.sum_mul, ← map_sum]
      congr 2
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hrs
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · simp
    rw [hR_eq, Polynomial.eval_finsetSum]
    refine L.sum_mem fun r _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine L.mul_mem (hK_le ?_) (L.pow_mem hy₀_mem r)
    refine K.sum_mem fun s _ ↦ ?_
    split_ifs with hrs
    · exact K.mul_mem (hQ s) (hS (s - 1 - r))
    · exact K.zero_mem
  have hQ'_eval : Q.derivative.eval (y i₀) = ∏ j ∈ Finset.univ.erase i₀, (y i₀ - y j) := by
    have hmul : Q = (Polynomial.X - Polynomial.C (y i₀)) *
        ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (y j)) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (y j))
        (Finset.mem_univ i₀)).symm
    rw [hmul, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp [Polynomial.eval_prod]
  have hQ'_ne : Q.derivative.eval (y i₀) ≠ 0 := by
    rw [hQ'_eval, Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hy_inj j (Finset.mem_erase.mp hj).1).symm
  have hQ'_mem : Q.derivative.eval (y i₀) ∈ L := by
    rw [Polynomial.eval_eq_sum_range]
    refine L.sum_mem fun k _ ↦ ?_
    refine L.mul_mem (hK_le ?_) (L.pow_mem hy₀_mem k)
    rw [Polynomial.coeff_derivative]
    exact K.mul_mem (hQ (k + 1)) (K.add_mem (natCast_mem K k) K.one_mem)
  have hHi₀ : H i₀ = R.eval (y i₀) / Q.derivative.eval (y i₀) := by
    rw [hR_eval1, hQ'_eval, mul_div_cancel_right₀ _ (hQ'_eval ▸ hQ'_ne)]
  rw [hHi₀]
  exact L.div_mem hR_mem hQ'_mem

private abbrev subsetCardAction (G α : Type*) [Group G] [MulAction G α] (m : ℕ) :
    MulAction G {I : Finset α // I.card = m} where
  smul g I := ⟨I.1.map (MulAction.toPerm g).toEmbedding, by simp [I.2]⟩
  one_smul I := by
    apply Subtype.ext
    ext x
    change x ∈ I.1.map (MulAction.toPerm (1 : G)).toEmbedding ↔ x ∈ I.1
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, MulAction.toPerm_apply, one_smul,
      exists_eq_right]
  mul_smul g₁ g₂ I := by
    apply Subtype.ext
    ext x
    change x ∈ I.1.map (MulAction.toPerm (g₁ * g₂)).toEmbedding ↔
      x ∈ (I.1.map (MulAction.toPerm g₂).toEmbedding).map (MulAction.toPerm g₁).toEmbedding
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, MulAction.toPerm_apply, mul_smul]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨g₂ • a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩

private lemma gamma0_modularForm_div_delta_pow_mem_KN (N : ℕ) [NeZero N] (r : ℕ)
    (h : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (12 * (r : ℤ))) :
    toMer ⟨h, h.holo'⟩ / toMer delta_hol ^ r ∈ KN N := by
  classical
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  let 𝒬 := 𝒮ℒ ⧸ (𝒢.subgroupOf 𝒮ℒ)
  let : Fintype 𝒬 := Fintype.ofFinite 𝒬
  let D : ℕ := Fintype.card 𝒬
  let i₀ : 𝒬 := ⟦1⟧
  let numY : 𝒬 → HolFun := fun q ↦ ⟨SlashInvariantForm.quotientFunc (E₄CubedN N) q,
    quotientFunc_holo (E₄CubedN N) q⟩
  let denY : 𝒬 → HolFun := fun q ↦ ⟨SlashInvariantForm.quotientFunc (DeltaN N) q,
    quotientFunc_holo (DeltaN N) q⟩
  have hdenY_ne : ∀ q : 𝒬, toMer (denY q) ≠ 0 := by
    intro q h0
    have hsub : denY q = 0 := toMer_injective (by simpa using h0)
    induction q using Quotient.inductionOn with
    | h g =>
      have hval := congrFun (congrArg Subtype.val hsub) UpperHalfPlane.I
      obtain ⟨γ, hγ⟩ := g.2
      change (⇑(DeltaN N) ∣[(12 : ℤ)] g.val⁻¹) UpperHalfPlane.I = 0 at hval
      rw [← hγ, ← map_inv] at hval
      change (⇑(DeltaN N) ∣[(12 : ℤ)] (γ⁻¹ : SL(2, ℤ))) UpperHalfPlane.I = 0 at hval
      rw [ModularForm.SL_slash_apply] at hval
      exact mul_ne_zero (DeltaN_ne_zero N _) (zpow_ne_zero _ (denom_ne_zero _ _)) hval
  let y : 𝒬 → MerFun := fun q ↦ toMer (numY q) / toMer (denY q)
  let numH : 𝒬 → HolFun := fun q ↦ ⟨SlashInvariantForm.quotientFunc h q, quotientFunc_holo h q⟩
  let H : 𝒬 → MerFun := fun q ↦ toMer (numH q) / toMer delta_hol ^ r
  have hy₀ : y i₀ = jN_mer N := by
    have h1 : numY i₀ = ⟨E₄CubedN N, (E₄CubedN N).holo'⟩ := by
      apply Subtype.ext; simp [numY, i₀]
    have h2 : denY i₀ = ⟨DeltaN N, (DeltaN N).holo'⟩ := by
      apply Subtype.ext; simp [denY, i₀]
    have h3 : jN_hol N * denY i₀ = numY i₀ := by
      rw [h1, h2]
      apply Subtype.ext; funext τ
      simp only [Subring.coe_mul, Pi.mul_apply, jN_hol, jFunN]
      exact div_mul_cancel₀ _ (DeltaN_ne_zero N τ)
    change toMer (numY i₀) / toMer (denY i₀) = toMer (jN_hol N)
    rw [div_eq_iff (hdenY_ne i₀), ← map_mul, h3]
  have hH₀ : H i₀ = toMer ⟨h, h.holo'⟩ / toMer delta_hol ^ r := by
    have h1 : numH i₀ = ⟨h, h.holo'⟩ := by apply Subtype.ext; simp [numH, i₀]
    simp [H, h1]
  have hy_inj : ∀ q : 𝒬, q ≠ i₀ → y q ≠ y i₀ := by
    intro q hq heq
    rw [hy₀] at heq
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨γ, hγ⟩ := g.2
      have hmul : numY ⟦g⟧ = jN_hol N * denY ⟦g⟧ := by
        apply toMer_injective
        rw [map_mul]
        exact (div_eq_iff (hdenY_ne ⟦g⟧)).mp heq
      have hpt : ∀ τ : ℍ, jFun (matB N • (γ⁻¹ • τ)) = jFun (matB N • τ) := by
        intro τ
        have hτ := congrFun (congrArg Subtype.val hmul) τ
        simp only [Subring.coe_mul, Pi.mul_apply, numY, denY, jN_hol,
          SlashInvariantForm.quotientFunc_mk] at hτ
        rw [← hγ, ← map_inv] at hτ
        change (⇑(E₄CubedN N) ∣[(12 : ℤ)] (γ⁻¹ : SL(2, ℤ))) τ =
          jFunN N τ * (⇑(DeltaN N) ∣[(12 : ℤ)] (γ⁻¹ : SL(2, ℤ))) τ at hτ
        rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply] at hτ
        have hden_ne : denom (γ⁻¹ : SL(2, ℤ)) τ ^ (-12 : ℤ) ≠ 0 :=
          zpow_ne_zero _ (denom_ne_zero _ _)
        have hE : E₄CubedN N (γ⁻¹ • τ) = jFunN N τ * DeltaN N (γ⁻¹ • τ) :=
          mul_right_cancel₀ hden_ne (by simpa [mul_assoc] using hτ)
        rw [← jFunN_eq_jFun_matB, ← jFunN_eq_jFun_matB, jFunN, hE,
          mul_div_cancel_right₀ _ (DeltaN_ne_zero N _)]
      have hmem : γ⁻¹ ∈ Gamma0 N := jFunN_eq_iff_mem_Gamma0 N γ⁻¹ hpt
      apply hq
      change (⟦g⟧ : 𝒬) = ⟦1⟧
      rw [Quotient.eq, QuotientGroup.leftRel_apply, mul_one, Subgroup.mem_subgroupOf]
      exact ⟨γ⁻¹, hmem, by rw [map_inv, hγ]; rfl⟩
  let PΔ : ModularForm 𝒮ℒ (12 * (D : ℤ)) :=
    (ModularForm.norm 𝒮ℒ (DeltaN N)).mcast (by
      simp only [D, Nat.card_eq_fintype_card]
      congr 2)
  have hPΔ_ne : (PΔ : ℍ → ℂ) ≠ 0 := by
    have hDeltaN_ne : (DeltaN N : ℍ → ℂ) ≠ 0 := fun h0 ↦
      DeltaN_ne_zero N UpperHalfPlane.I (congrFun h0 UpperHalfPlane.I)
    have hnorm := ModularForm.norm_ne_zero 𝒮ℒ hDeltaN_ne
    intro h0
    exact hnorm (DFunLike.ext' (by simpa [PΔ] using h0))
  have hPΔ_hol : toMer ⟨PΔ, PΔ.holo'⟩ = ∏ q : 𝒬, toMer (denY q) := by
    rw [← map_prod]
    congr 1
    apply Subtype.ext
    funext τ
    simp only [PΔ, denY, ModularForm.coe_mcast, ModularForm.coe_norm, SubmonoidClass.coe_finsetProd,
      Finset.prod_apply]
    convert rfl
  have hPΔ_mer_ne : toMer ⟨PΔ, PΔ.holo'⟩ ≠ 0 := by
    rw [hPΔ_hol]
    exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ hdenY_ne q
  have hQ : ∀ k : ℕ, (∏ q : 𝒬, (Polynomial.X - Polynomial.C (y q))).coeff k ∈ K1 := by
    intro k
    rw [prod_X_sub_C_coeff_eq]
    split_ifs with hk
    · set m := (Finset.univ : Finset 𝒬).card - k
      have hm_le : m ≤ D := Nat.sub_le _ _
      let : MulAction 𝒮ℒ {I : Finset 𝒬 // I.card = m} := subsetCardAction 𝒮ℒ 𝒬 m
      let u : {I : Finset 𝒬 // I.card = m} → ℍ → ℂ := fun I ↦
        (∏ q ∈ I.1, SlashInvariantForm.quotientFunc (E₄CubedN N) q) *
        (∏ q ∈ Finset.univ \ I.1, SlashInvariantForm.quotientFunc (DeltaN N) q)
      have hcard_eq : ∀ I : {I : Finset 𝒬 // I.card = m},
          12 * (I.1.card : ℤ) + 12 * ((Finset.univ \ I.1).card : ℤ) = 12 * (D : ℤ) := by
        intro I
        have hcomp : (Finset.univ \ I.1).card + I.1.card = D := by
          simpa [D] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I.1)
        omega
      let M_k : ModularForm 𝒮ℒ (12 * (D : ℤ)) :=
        modularFormOfEquivariantSum (ℋ := 𝒮ℒ) (W := 12 * (D : ℤ)) u
          (fun g hg I ↦ by
            rw [← hcard_eq I, mul_slash_of_hasDetOne hg,
              prod_slash_of_hasDetOne hg, prod_slash_of_hasDetOne hg]
            simp only [SlashInvariantForm.quotientFunc_smul _ hg]
            let e : Equiv.Perm 𝒬 := MulAction.toPerm (⟨g, hg⟩ : 𝒮ℒ)⁻¹
            have h1 : ∏ q ∈ I.1, SlashInvariantForm.quotientFunc (E₄CubedN N) (e q) =
                ∏ q ∈ I.1.map e.toEmbedding, SlashInvariantForm.quotientFunc (E₄CubedN N) q :=
              (Finset.prod_map I.1 e.toEmbedding _).symm
            have h2 : ∏ q ∈ Finset.univ \ I.1, SlashInvariantForm.quotientFunc (DeltaN N) (e q) =
                ∏ q ∈ (Finset.univ \ I.1).map e.toEmbedding,
                  SlashInvariantForm.quotientFunc (DeltaN N) q :=
              (Finset.prod_map (Finset.univ \ I.1) e.toEmbedding _).symm
            have hcomp_map : (Finset.univ \ I.1).map e.toEmbedding =
                Finset.univ \ I.1.map e.toEmbedding := by
              ext q
              simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨q', hq', rfl⟩ ⟨q'', hq'', heq⟩
                exact hq' (e.injective heq ▸ hq'')
              · intro hq
                refine ⟨e.symm q, fun hmem ↦ hq ⟨e.symm q, hmem, e.apply_symm_apply q⟩,
                  e.apply_symm_apply q⟩
            change (∏ q ∈ I.1, SlashInvariantForm.quotientFunc (E₄CubedN N) (e q)) *
              (∏ q ∈ Finset.univ \ I.1, SlashInvariantForm.quotientFunc (DeltaN N) (e q)) = _
            rw [h1, h2, hcomp_map]
            rfl)
          (fun I ↦ (MDifferentiable.prod fun q _ ↦ quotientFunc_holo (E₄CubedN N) q).mul
            (MDifferentiable.prod fun q _ ↦ quotientFunc_holo (DeltaN N) q))
          (fun I c hc ↦ by
            rw [← hcard_eq I]
            exact isBoundedAt_mul
              (isBoundedAt_finset_prod fun q _ ↦ quotientFunc_bdd (E₄CubedN N) q hc)
              (isBoundedAt_finset_prod fun q _ ↦ quotientFunc_bdd (DeltaN N) q hc))
      have hMk_eq : toMer ⟨M_k, M_k.holo'⟩ =
          toMer ⟨PΔ, PΔ.holo'⟩ * ∑ I ∈ Finset.univ.powersetCard m, ∏ q ∈ I, y q := by
        rw [hPΔ_hol, Finset.mul_sum]
        have hsum_sub : toMer ⟨M_k, M_k.holo'⟩ =
            ∑ I : {I : Finset 𝒬 // I.card = m},
              (∏ q ∈ I.1, toMer (numY q)) * (∏ q ∈ Finset.univ \ I.1, toMer (denY q)) := by
          have hhol : (⟨M_k, M_k.holo'⟩ : HolFun) =
              ∑ I : {I : Finset 𝒬 // I.card = m},
                (∏ q ∈ I.1, numY q) * (∏ q ∈ Finset.univ \ I.1, denY q) := by
            apply Subtype.ext; funext τ
            change (∑ I : {I : Finset 𝒬 // I.card = m}, u I) τ = _
            simp only [u, numY, denY, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
              SubmonoidClass.coe_finsetProd, Finset.sum_apply, Finset.prod_apply, Pi.mul_apply]
          rw [hhol, map_sum]
          refine Finset.sum_congr rfl fun I _ ↦ by simp [map_mul, map_prod]
        rw [hsum_sub]
        let e_sub : {I : Finset 𝒬 // I.card = m} ≃ {I // I ∈ Finset.univ.powersetCard m} :=
          Equiv.subtypeEquivRight (fun I ↦ by simp [Finset.mem_powersetCard])
        rw [← Finset.sum_attach (Finset.univ.powersetCard m)]
        refine Fintype.sum_equiv e_sub _ _ fun I ↦ ?_
        have hprod_split : (∏ q : 𝒬, toMer (denY q)) =
            (∏ q ∈ I.1, toMer (denY q)) * (∏ q ∈ Finset.univ \ I.1, toMer (denY q)) := by
          rw [← Finset.compl_eq_univ_sdiff]
          exact (Finset.prod_mul_prod_compl I.1 _).symm
        rw [hprod_split, show (e_sub I).1 = I.1 from rfl]
        have hprod_y : (∏ q ∈ I.1, toMer (denY q)) * (∏ q ∈ I.1, y q) = ∏ q ∈ I.1, toMer (numY q) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          exact mul_div_cancel₀ _ (hdenY_ne q)
        calc (∏ q ∈ I.1, toMer (numY q)) * (∏ q ∈ Finset.univ \ I.1, toMer (denY q))
            = ((∏ q ∈ I.1, toMer (denY q)) * (∏ q ∈ I.1, y q)) *
                (∏ q ∈ Finset.univ \ I.1, toMer (denY q)) := by rw [hprod_y]
          _ = (∏ q ∈ I.1, toMer (denY q)) * (∏ q ∈ Finset.univ \ I.1, toMer (denY q)) *
                (∏ q ∈ I.1, y q) := by ring
      have hsum_mem : (∑ I ∈ Finset.univ.powersetCard m, ∏ q ∈ I, y q) ∈ K1 := by
        have hdiv : ∑ I ∈ Finset.univ.powersetCard m, ∏ q ∈ I, y q =
            toMer ⟨M_k, M_k.holo'⟩ / toMer ⟨PΔ, PΔ.holo'⟩ := by
          rw [hMk_eq, mul_div_cancel_left₀ _ hPΔ_mer_ne]
        rw [hdiv]
        exact levelOne_div_mem_K1 D M_k PΔ hPΔ_ne
      exact K1.mul_mem (K1.pow_mem (K1.neg_mem K1.one_mem) _) hsum_mem
    · exact K1.zero_mem
  have hS : ∀ m : ℕ, (∑ q : 𝒬, H q * y q ^ m) ∈ K1 := by
    intro m
    let W : ℤ := 12 * ((r + m * D : ℕ) : ℤ)
    have hD_pos : 1 ≤ D := Fintype.card_pos_iff.mpr ⟨i₀⟩
    have hW_eq : ∀ q : 𝒬,
        12 * (r : ℤ) + (12 * (m : ℤ) + (12 * ((Finset.univ.erase q).card : ℤ)) * (m : ℤ)) = W := by
      intro q
      have hcard : (Finset.univ.erase q).card = D - 1 := by
        simp [D, Finset.card_erase_of_mem]
      rw [hcard]
      have : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := Nat.cast_sub hD_pos
      rw [this]
      simp only [W]
      push_cast
      ring
    let u : 𝒬 → ℍ → ℂ := fun q ↦
      SlashInvariantForm.quotientFunc h q *
        ((SlashInvariantForm.quotientFunc (E₄CubedN N) q) ^ m *
         (∏ q' ∈ Finset.univ.erase q, SlashInvariantForm.quotientFunc (DeltaN N) q') ^ m)
    let N_m : ModularForm 𝒮ℒ W :=
      modularFormOfEquivariantSum (ℋ := 𝒮ℒ) (W := W) u
        (fun g hg q ↦ by
          rw [← hW_eq q, mul_slash_of_hasDetOne hg, mul_slash_of_hasDetOne hg,
            pow_slash_of_hasDetOne hg m, pow_slash_of_hasDetOne hg m,
            prod_slash_of_hasDetOne hg]
          simp only [SlashInvariantForm.quotientFunc_smul _ hg]
          let e : Equiv.Perm 𝒬 := MulAction.toPerm (⟨g, hg⟩ : 𝒮ℒ)⁻¹
          have herase : (Finset.univ.erase q).map e.toEmbedding = Finset.univ.erase (e q) := by
            ext q'
            simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
              Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨a, ha, rfl⟩
              exact fun h' ↦ ha (e.injective h')
            · intro hne
              refine ⟨e.symm q', fun h' ↦ hne (by simpa using congrArg e h'), e.apply_symm_apply q'⟩
          have hprod : ∏ q' ∈ Finset.univ.erase q,
              SlashInvariantForm.quotientFunc (DeltaN N) (e q') =
              ∏ q' ∈ Finset.univ.erase (e q), SlashInvariantForm.quotientFunc (DeltaN N) q' := by
            rw [← herase, Finset.prod_map]
            rfl
          change SlashInvariantForm.quotientFunc h (e q) *
            (SlashInvariantForm.quotientFunc (E₄CubedN N) (e q) ^ m *
              (∏ q' ∈ Finset.univ.erase q,
                SlashInvariantForm.quotientFunc (DeltaN N) (e q')) ^ m) = _
          rw [hprod]
          rfl)
        (fun q ↦ (quotientFunc_holo h q).mul
          (((quotientFunc_holo (E₄CubedN N) q).pow m).mul
            ((MDifferentiable.prod fun q' _ ↦ quotientFunc_holo (DeltaN N) q').pow m)))
        (fun q c hc ↦ by
          rw [← hW_eq q]
          exact isBoundedAt_mul (quotientFunc_bdd h q hc)
            (isBoundedAt_mul (isBoundedAt_pow (quotientFunc_bdd (E₄CubedN N) q hc) m)
              (isBoundedAt_pow (isBoundedAt_finset_prod fun q' _ ↦ quotientFunc_bdd (DeltaN N) q' hc) m)))
    let denomForm : ModularForm 𝒮ℒ W :=
      ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow r |>.mul (PΔ.pow m)).mcast
        (by simp only [W]; push_cast; ring)
    have hdenom_ne : (denomForm : ℍ → ℂ) ≠ 0 := by
      intro h0
      have h1 : (CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow r ≠ 0 := fun hz ↦
        pow_ne_zero r (ModularForm.discriminant_ne_zero UpperHalfPlane.I)
          (by simpa [ModularForm.coe_pow] using congrFun (congrArg DFunLike.coe hz) UpperHalfPlane.I)
      have h2 : PΔ.pow m ≠ 0 := by
        intro hz
        have : (PΔ : ℍ → ℂ) ^ m = 0 := by
          simpa [ModularForm.coe_pow] using congrArg DFunLike.coe hz
        have hhol : (⟨PΔ, PΔ.holo'⟩ : HolFun) ^ m = 0 := Subtype.ext (by simpa using this)
        exact hPΔ_ne (congrArg Subtype.val (eq_zero_of_pow_eq_zero hhol))
      have hmul := ModularForm.mul_ne_zero ⟨1, one_mem_strictPeriods_SL, one_pos⟩ h1 h2
      exact hmul (DFunLike.ext' (by simpa [denomForm] using h0))
    have hdenom_mer : toMer ⟨denomForm, denomForm.holo'⟩ =
        toMer delta_hol ^ r * toMer ⟨PΔ, PΔ.holo'⟩ ^ m := by
      rw [← map_pow, ← map_pow, ← map_mul]
      congr 1
      apply Subtype.ext; funext τ
      simp [denomForm, delta_hol, ModularForm.coe_mcast, ModularForm.coe_mul,
        ModularForm.coe_pow, CuspForm.coe_discriminant]
    have hNm_eq : toMer ⟨N_m, N_m.holo'⟩ =
        toMer ⟨denomForm, denomForm.holo'⟩ * ∑ q : 𝒬, H q * y q ^ m := by
      rw [hdenom_mer, Finset.mul_sum]
      have hhol : (⟨N_m, N_m.holo'⟩ : HolFun) =
          ∑ q : 𝒬, numH q * ((numY q) ^ m * (∏ q' ∈ Finset.univ.erase q, denY q') ^ m) := by
        apply Subtype.ext; funext τ
        change (∑ q : 𝒬, u q) τ = _
        simp only [u, numH, numY, denY, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
          Subring.coe_pow, SubmonoidClass.coe_finsetProd, Finset.sum_apply, Finset.prod_apply,
          Pi.mul_apply, Pi.pow_apply]
      rw [hhol, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [map_mul, map_pow, map_prod, H, y]
      have hPΔ_q : toMer ⟨PΔ, PΔ.holo'⟩ =
          toMer (denY q) * ∏ q' ∈ Finset.univ.erase q, toMer (denY q') := by
        rw [hPΔ_hol]
        exact (Finset.mul_prod_erase Finset.univ (fun q' ↦ toMer (denY q')) (Finset.mem_univ q)).symm
      rw [hPΔ_q, mul_pow, div_pow]
      have hΔr : toMer delta_hol ^ r ≠ 0 := pow_ne_zero r toMer_delta_ne_zero
      have hdenm : toMer (denY q) ^ m ≠ 0 := pow_ne_zero m (hdenY_ne q)
      field_simp [hΔr, hdenm]
    have hdenom_mer_ne : toMer ⟨denomForm, denomForm.holo'⟩ ≠ 0 := by
      rw [hdenom_mer]
      exact mul_ne_zero (pow_ne_zero r toMer_delta_ne_zero) (pow_ne_zero m hPΔ_mer_ne)
    have hdiv : ∑ q : 𝒬, H q * y q ^ m =
        toMer ⟨N_m, N_m.holo'⟩ / toMer ⟨denomForm, denomForm.holo'⟩ := by
      rw [hNm_eq, mul_div_cancel_left₀ _ hdenom_mer_ne]
    rw [hdiv]
    exact levelOne_div_mem_K1 (r + m * D) N_m denomForm hdenom_ne
  have hmem := mem_adjoin_of_lagrange K1 i₀ y H hy_inj hQ hS
  rw [hH₀, hy₀, KN_eq_closure_K1_jN N] at hmem
  exact hmem

/-! ### Section 5: Laurent series rationality, minimal polynomial, Galois automorphisms, and main theorem -/

private noncomputable def ratToComplexLaurent : LaurentSeries ℚ →+* LaurentSeries ℂ where
  toFun x := x.map (Rat.castHom ℂ : ℚ →+* ℂ)
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := HahnSeries.map_mul (Rat.castHom ℂ : ℚ →+* ℂ).toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp

private noncomputable def ratLaurent : Subfield (LaurentSeries ℂ) :=
  ratToComplexLaurent.fieldRange

private lemma mem_ratLaurent_iff (x : LaurentSeries ℂ) :
    x ∈ ratLaurent ↔ ∀ n : ℤ, ∃ r : ℚ, x.coeff n = (r : ℂ) := by
  constructor
  · rintro ⟨y, rfl⟩ n
    exact ⟨y.coeff n, rfl⟩
  · intro hx
    choose f hf using hx
    refine ⟨⟨f, x.isPWO_support'.mono fun n hn ↦ ?_⟩, ?_⟩
    · simp only [Function.mem_support, ne_eq] at hn ⊢
      intro h0
      exact hn (Rat.cast_eq_zero.mp (by rwa [← hf n]))
    · ext n
      exact (hf n).symm

private lemma ofPowerSeries_mem_ratLaurent_iff (p : PowerSeries ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ p ∈ ratLaurent ↔ IsRatSeries p := by
  rw [mem_ratLaurent_iff]
  constructor
  · intro h n
    simpa [LaurentSeries.coeff_coe_powerSeries] using h (n : ℤ)
  · intro h n
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · exact ⟨0, by simp⟩
    · exact h n.natAbs

private noncomputable def applyCoeff (ψ : ℂ →ₗ[ℚ] ℚ) : LaurentSeries ℂ →ₗ[ℚ] LaurentSeries ℚ where
  toFun x :=
    { coeff := fun n ↦ ψ (x.coeff n)
      isPWO_support' := x.isPWO_support'.mono fun n hn h0 ↦ hn (by simp [h0]) }
  map_add' x y := by ext n; simp
  map_smul' q x := by ext n; simp [HahnSeries.coeff_smul]

private lemma laurent_coeff_C_mul (c : ℂ) (y : LaurentSeries ℂ) (n : ℤ) :
    (HahnSeries.C c * y).coeff n = c * y.coeff n := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma ratToComplexLaurent_applyCoeff_C_mul (ψ : ℂ →ₗ[ℚ] ℚ) (c : ℂ)
    {v : LaurentSeries ℂ} (hv : v ∈ ratLaurent) :
    ratToComplexLaurent (applyCoeff ψ (HahnSeries.C c * v)) =
      HahnSeries.C ((ψ c : ℚ) : ℂ) * v := by
  obtain ⟨y, rfl⟩ := hv
  ext n
  change (ψ ((HahnSeries.C c * ratToComplexLaurent y).coeff n) : ℂ) = _
  rw [laurent_coeff_C_mul, laurent_coeff_C_mul]
  have hsmul : c * (y.coeff n : ℂ) = y.coeff n • c := by
    rw [Rat.smul_def, mul_comm]
  change (ψ (c * (y.coeff n : ℂ)) : ℂ) = (ψ c : ℂ) * (y.coeff n : ℂ)
  rw [hsmul, map_smul, smul_eq_mul, Rat.cast_mul, mul_comm]

private lemma mem_subfield_closure_eq_div {F : Type*} [Field F] (s : Set F) {z : F}
    (hz : z ∈ Subfield.closure s) :
    ∃ u v : F, u ∈ Subring.closure s ∧ v ∈ Subring.closure s ∧ v ≠ 0 ∧ z = u / v := by
  refine Subfield.closure_induction (p := fun z _ ↦
      ∃ u v : F, u ∈ Subring.closure s ∧ v ∈ Subring.closure s ∧ v ≠ 0 ∧ z = u / v)
    ?_ ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    exact ⟨x, 1, Subring.subset_closure hx, Subring.one_mem _, one_ne_zero, (div_one x).symm⟩
  · exact ⟨1, 1, Subring.one_mem _, Subring.one_mem _, one_ne_zero, by simp⟩
  · rintro _ _ _ _ ⟨u₁, v₁, hu₁, hv₁, hv₁0, rfl⟩ ⟨u₂, v₂, hu₂, hv₂, hv₂0, rfl⟩
    exact ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂,
      Subring.add_mem _ (Subring.mul_mem _ hu₁ hv₂) (Subring.mul_mem _ hu₂ hv₁),
      Subring.mul_mem _ hv₁ hv₂, mul_ne_zero hv₁0 hv₂0, by field_simp [hv₁0, hv₂0]⟩
  · rintro _ _ ⟨u, v, hu, hv, hv0, rfl⟩
    exact ⟨-u, v, Subring.neg_mem _ hu, hv, hv0, by ring⟩
  · rintro _ _ ⟨u, v, hu, hv, hv0, rfl⟩
    by_cases hu0 : u = 0
    · subst hu0
      exact ⟨0, 1, Subring.zero_mem _, Subring.one_mem _, one_ne_zero, by simp⟩
    · exact ⟨v, u, hv, hu, hu0, by simp⟩
  · rintro _ _ _ _ ⟨u₁, v₁, hu₁, hv₁, hv₁0, rfl⟩ ⟨u₂, v₂, hu₂, hv₂, hv₂0, rfl⟩
    exact ⟨u₁ * u₂, v₁ * v₂, Subring.mul_mem _ hu₁ hu₂, Subring.mul_mem _ hv₁ hv₂,
      mul_ne_zero hv₁0 hv₂0, by ring⟩

private noncomputable def C_laur : ℂ →+* LaurentSeries ℂ := HahnSeries.C

private lemma mem_subring_closure_C_union_span (S : Set (LaurentSeries ℂ)) {u : LaurentSeries ℂ}
    (hu : u ∈ Subring.closure (Set.range C_laur ∪ S)) :
    ∃ (T : Finset (LaurentSeries ℂ)),
      (∀ t ∈ T, t ∈ Subfield.closure S) ∧
      ∃ c : LaurentSeries ℂ → ℂ, u = ∑ t ∈ T, HahnSeries.C (c t) * t := by
  classical
  let L₀ := Subfield.closure S
  refine Subring.closure_induction (p := fun u _ ↦
      ∃ (T : Finset (LaurentSeries ℂ)), (∀ t ∈ T, t ∈ L₀) ∧
        ∃ c : LaurentSeries ℂ → ℂ, u = ∑ t ∈ T, HahnSeries.C (c t) * t)
    ?_ ?_ ?_ ?_ ?_ ?_ hu
  · rintro x (⟨c, rfl⟩ | hx)
    · exact ⟨{1}, by simp, fun _ ↦ c, by rw [Finset.sum_singleton, mul_one]; rfl⟩
    · refine ⟨{x}, fun t ht ↦ ?_, fun _ ↦ 1, by simp⟩
      rw [Finset.mem_singleton.mp ht]
      exact Subfield.subset_closure hx
  · exact ⟨∅, by simp, fun _ ↦ 0, by simp⟩
  · exact ⟨{1}, by simp, fun _ ↦ 1, by simp⟩
  · rintro _ _ _ _ ⟨T₁, hT₁, c₁, rfl⟩ ⟨T₂, hT₂, c₂, rfl⟩
    refine ⟨T₁ ∪ T₂, fun t ht ↦ ?_,
      fun t ↦ (if t ∈ T₁ then c₁ t else 0) + (if t ∈ T₂ then c₂ t else 0), ?_⟩
    · rcases Finset.mem_union.mp ht with h1 | h2
      · exact hT₁ t h1
      · exact hT₂ t h2
    · simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · exact Finset.sum_congr rfl fun t ht ↦ by simp [ht]
        · intro t _ ht; simp [ht]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · exact Finset.sum_congr rfl fun t ht ↦ by simp [ht]
        · intro t _ ht; simp [ht]
  · rintro _ _ ⟨T, hT, c, rfl⟩
    refine ⟨T, hT, fun t ↦ -c t, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by simp
  · rintro _ _ _ _ ⟨T₁, hT₁, c₁, rfl⟩ ⟨T₂, hT₂, c₂, rfl⟩
    let T := (T₁ ×ˢ T₂).image (fun p ↦ p.1 * p.2)
    refine ⟨T, ?_, fun t ↦ ∑ p ∈ (T₁ ×ˢ T₂).filter (fun p ↦ p.1 * p.2 = t), c₁ p.1 * c₂ p.2, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact L₀.mul_mem (hT₁ p.1 h1) (hT₂ p.2 h2)
    · rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : LaurentSeries ℂ × LaurentSeries ℂ ↦ p.1 * p.2)
        (t := T) (fun p hp ↦ Finset.mem_image.mpr ⟨p, hp, rfl⟩)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [map_mul, ← (Finset.mem_filter.mp hp).2]
      ring

private instance : CharZero (LaurentSeries ℂ) := ⟨fun p q hpq ↦ by
  have hnat : ∀ n : ℕ, (n : LaurentSeries ℂ) = HahnSeries.C (n : ℂ) := fun n ↦
    (map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)) n).symm
  have h0 := congrArg (fun z : LaurentSeries ℂ ↦ z.coeff 0) hpq
  rw [hnat p, hnat q, HahnSeries.C_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, HahnSeries.coeff_single_same] at h0
  exact Nat.cast_injective h0⟩

private instance (L₀ : Subfield (LaurentSeries ℂ)) : CharZero L₀ :=
  ⟨fun _ _ hpq ↦ Nat.cast_injective (congrArg Subtype.val hpq)⟩

private lemma rat_smul_subfield_laurent (L₀ : Subfield (LaurentSeries ℂ)) (q : ℚ) (z : L₀) :
    ((q • z : L₀) : LaurentSeries ℂ) = HahnSeries.C (q : ℂ) * (z : LaurentSeries ℂ) := by
  have hq_laur : (q : LaurentSeries ℂ) = HahnSeries.C (q : ℂ) := by
    rw [Rat.cast_def, Rat.cast_def, map_div₀, map_intCast, map_natCast]
  have hq_sub : ((q : L₀) : LaurentSeries ℂ) = (q : LaurentSeries ℂ) :=
    map_ratCast L₀.subtype q
  rw [Rat.smul_def, Subfield.coe_mul, hq_sub, hq_laur]

private lemma exists_rat_basis_span (L₀ : Subfield (LaurentSeries ℂ))
    (T : Finset (LaurentSeries ℂ)) (hT : ∀ t ∈ T, t ∈ L₀) :
    ∃ (d : ℕ) (b : Fin d → L₀) (c : LaurentSeries ℂ → Fin d → ℚ),
      LinearIndependent ℚ b ∧
      ∀ t ∈ T, t = ∑ i : Fin d, HahnSeries.C ((c t i : ℚ) : ℂ) * (b i : LaurentSeries ℂ) := by
  classical
  let T_L0 : Finset L₀ := T.attach.image (fun t ↦ (⟨t.1, hT t.1 t.2⟩ : L₀))
  let W : Submodule ℚ L₀ := Submodule.span ℚ (T_L0 : Set L₀)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Finset.finite_toSet T_L0)
  let B := Module.finBasis ℚ W
  let d := Module.finrank ℚ W
  let b : Fin d → L₀ := fun i ↦ (B i : L₀)
  let c : LaurentSeries ℂ → Fin d → ℚ := fun t i ↦
    if ht : t ∈ T then
      B.repr ⟨⟨t, hT t ht⟩, Submodule.subset_span
        (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach T _, rfl⟩)⟩ i
    else 0
  refine ⟨d, b, c, ?_, ?_⟩
  · exact B.linearIndependent.map' W.subtype W.ker_subtype
  · intro t ht
    let w : W := ⟨⟨t, hT t ht⟩, Submodule.subset_span
      (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach T _, rfl⟩)⟩
    have hval : t = ((∑ i : Fin d, (B.repr w i) • B i : W) : L₀).1 :=
      congrArg (fun z : W ↦ (z.1 : LaurentSeries ℂ)) (B.sum_repr w).symm
    calc t = ((∑ i : Fin d, (B.repr w i) • B i : W) : L₀).1 := hval
      _ = ∑ i : Fin d, (((B.repr w i) • B i : W) : L₀).1 := by
          rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
      _ = ∑ i : Fin d, HahnSeries.C ((c t i : ℚ) : ℂ) * (b i : LaurentSeries ℂ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [SetLike.val_smul, rat_smul_subfield_laurent L₀]
          simp only [c, dif_pos ht, w, b]

private lemma exists_nonzero_rat_poly_of_complex_poly (S : Set (LaurentSeries ℂ))
    (hS : S ⊆ (ratLaurent : Set (LaurentSeries ℂ)))
    (x : LaurentSeries ℂ) (hx_rat : x ∈ ratLaurent)
    (m : ℕ) (a : ℕ → LaurentSeries ℂ)
    (ha_mem : ∀ r : ℕ, a r ∈ Subring.closure (Set.range C_laur ∪ S))
    (ham_ne : a m ≠ 0)
    (ha_sum : ∑ r ∈ Finset.range (m + 1), a r * x ^ r = 0) :
    ∃ c : ℕ → Subfield.closure S,
      c m ≠ 0 ∧ ∑ r ∈ Finset.range (m + 1), (c r : LaurentSeries ℂ) * x ^ r = 0 := by
  classical
  let L₀ := Subfield.closure S
  have hL₀_le_rat : L₀ ≤ ratLaurent := Subfield.closure_le.mpr hS
  have hspan : ∀ r : ℕ, ∃ (T : Finset (LaurentSeries ℂ)), (∀ t ∈ T, t ∈ L₀) ∧
      ∃ c : LaurentSeries ℂ → ℂ, a r = ∑ t ∈ T, HahnSeries.C (c t) * t :=
    fun r ↦ mem_subring_closure_C_union_span S (ha_mem r)
  choose Tr hTr cr hcr using hspan
  let T : Finset (LaurentSeries ℂ) := (Finset.range (m + 1)).biUnion Tr
  have hT : ∀ t ∈ T, t ∈ L₀ := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨r, _, htr⟩
    exact hTr r t htr
  obtain ⟨d, b, cbasis, hb_ind, ht_basis⟩ := exists_rat_basis_span L₀ T hT
  let lam : ℕ → Fin d → ℂ := fun r i ↦ ∑ t ∈ Tr r, cr r t * ((cbasis t i : ℚ) : ℂ)
  have ha_lam : ∀ r ∈ Finset.range (m + 1),
      a r = ∑ i : Fin d, HahnSeries.C (lam r i) * (b i : LaurentSeries ℂ) := by
    intro r hr
    rw [hcr r]
    trans ∑ t ∈ Tr r,
        ∑ i : Fin d, HahnSeries.C (cr r t * ((cbasis t i : ℚ) : ℂ)) * (b i : LaurentSeries ℂ)
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t ∈ T := Finset.mem_biUnion.mpr ⟨r, hr, ht⟩
      conv_lhs => arg 2; rw [ht_basis t htT]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_assoc]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum]
  have hex_i₀ : ∃ i₀ : Fin d, lam m i₀ ≠ 0 := by
    by_contra! hall
    apply ham_ne
    rw [ha_lam m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hex_ψ : ∃ ψ : ℂ →ₗ[ℚ] ℚ, ψ (lam m i₀) ≠ 0 := by
    let B := Module.Basis.ofVectorSpace ℚ ℂ
    have hrepr : B.repr (lam m i₀) ≠ 0 := fun h0 ↦ hi₀ (B.repr.injective (by simpa using h0))
    have hex : ∃ j, B.repr (lam m i₀) j ≠ 0 := by
      by_contra! h0
      exact hrepr (Finsupp.ext h0)
    obtain ⟨j, hj⟩ := hex
    exact ⟨B.coord j, hj⟩
  obtain ⟨ψ, hψ⟩ := hex_ψ
  let c_rat : ℕ → L₀ := fun r ↦ ∑ i : Fin d, (ψ (lam r i)) • b i
  refine ⟨c_rat, ?_, ?_⟩
  · exact fun h0 ↦ hψ (Fintype.linearIndependent_iff.mp hb_ind (fun i ↦ ψ (lam m i)) h0 i₀)
  · have h0 : ratToComplexLaurent (applyCoeff ψ (∑ r ∈ Finset.range (m + 1), a r * x ^ r)) = 0 := by
      rw [ha_sum, map_zero, map_zero]
    rw [map_sum, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [ha_lam r hr, Finset.sum_mul, map_sum, map_sum]
    have hcr_coe : (c_rat r : LaurentSeries ℂ) =
        ∑ i : Fin d, HahnSeries.C ((ψ (lam r i) : ℚ) : ℂ) * (b i : LaurentSeries ℂ) := by
      simp only [c_rat, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ rat_smul_subfield_laurent L₀ _ _
    rw [hcr_coe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem_rat : (b i : LaurentSeries ℂ) * x ^ r ∈ ratLaurent :=
      ratLaurent.mul_mem (hL₀_le_rat (b i).2) (ratLaurent.pow_mem hx_rat r)
    rw [mul_assoc, mul_assoc, ratToComplexLaurent_applyCoeff_C_mul ψ (lam r i) hmem_rat]

private abbrev FracPS := FractionRing (PowerSeries ℂ)

private noncomputable def toLaur : FracPS →+* LaurentSeries ℂ :=
  IsFractionRing.lift (g := HahnSeries.ofPowerSeries ℤ ℂ) HahnSeries.ofPowerSeries_injective

private noncomputable def C_fracPS : ℂ →+* FracPS :=
  (algebraMap (PowerSeries ℂ) FracPS).comp PowerSeries.C

private lemma toLaur_C_fracPS (c : ℂ) : toLaur (C_fracPS c) = C_laur c := by
  simp only [toLaur, C_fracPS, RingHom.comp_apply, IsFractionRing.lift_algebraMap, PowerSeries.coe_C]
  rfl

private noncomputable def ratFracPS : Subfield FracPS := ratLaurent.comap toLaur

private lemma algebraMap_mem_ratFracPS_iff (p : PowerSeries ℂ) :
    algebraMap (PowerSeries ℂ) FracPS p ∈ ratFracPS ↔ IsRatSeries p := by
  change toLaur (algebraMap (PowerSeries ℂ) FracPS p) ∈ ratLaurent ↔ IsRatSeries p
  rw [toLaur, IsFractionRing.lift_algebraMap, ofPowerSeries_mem_ratLaurent_iff]

private lemma subfield_map_closure {K L : Type*} [Field K] [Field L] (f : K →+* L) (s : Set K) :
    (Subfield.closure s).map f = Subfield.closure (f '' s) := by
  apply le_antisymm
  · rw [Subfield.map_le_iff_le_comap, Subfield.closure_le]
    intro x hx
    exact Subfield.subset_closure ⟨x, hx, rfl⟩
  · rw [Subfield.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Subfield.subset_closure hx, rfl⟩

private lemma map_mem_subring_closure_image {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {s : Set R} {u : R} (hu : u ∈ Subring.closure s) : f u ∈ Subring.closure (f '' s) := by
  refine Subring.closure_induction (p := fun u _ ↦ f u ∈ Subring.closure (f '' s))
    (fun x hx ↦ Subring.subset_closure ⟨x, hx, rfl⟩)
    (by rw [map_zero]; exact Subring.zero_mem _)
    (by rw [map_one]; exact Subring.one_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Subring.add_mem _ hx hy)
    (fun _ _ hx ↦ by rw [map_neg]; exact Subring.neg_mem _ hx)
    (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact Subring.mul_mem _ hx hy) hu

private lemma exists_nonzero_rat_poly_FracPS (S : Set FracPS)
    (hS : S ⊆ (ratFracPS : Set FracPS))
    (x : FracPS) (hx_rat : x ∈ ratFracPS)
    (m : ℕ) (a : ℕ → FracPS)
    (ha_mem : ∀ r : ℕ, a r ∈ Subring.closure (Set.range C_fracPS ∪ S))
    (ham_ne : a m ≠ 0)
    (ha_sum : ∑ r ∈ Finset.range (m + 1), a r * x ^ r = 0) :
    ∃ c : ℕ → Subfield.closure S,
      c m ≠ 0 ∧ ∑ r ∈ Finset.range (m + 1), (c r : FracPS) * x ^ r = 0 := by
  let S' : Set (LaurentSeries ℂ) := toLaur '' S
  have hS' : S' ⊆ (ratLaurent : Set (LaurentSeries ℂ)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact hS hs
  have hx' : toLaur x ∈ ratLaurent := hx_rat
  have himg : toLaur '' (Set.range C_fracPS ∪ S) = Set.range C_laur ∪ S' := by
    ext y
    simp only [Set.mem_image, Set.mem_union, Set.mem_range, S']
    constructor
    · rintro ⟨z, ⟨c, rfl⟩ | hz, rfl⟩
      · exact Or.inl ⟨c, (toLaur_C_fracPS c).symm⟩
      · exact Or.inr ⟨z, hz, rfl⟩
    · rintro (⟨c, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨C_fracPS c, Or.inl ⟨c, rfl⟩, toLaur_C_fracPS c⟩
      · exact ⟨z, Or.inr hz, rfl⟩
  have ha_mem' : ∀ r : ℕ, toLaur (a r) ∈ Subring.closure (Set.range C_laur ∪ S') := by
    intro r
    have h1 := map_mem_subring_closure_image toLaur (ha_mem r)
    rwa [himg] at h1
  have ham_ne' : toLaur (a m) ≠ 0 :=
    fun h0 ↦ ham_ne (toLaur.injective (h0.trans (map_zero toLaur).symm))
  have ha_sum' : ∑ r ∈ Finset.range (m + 1), toLaur (a r) * (toLaur x) ^ r = 0 := by
    have h0 := congrArg toLaur ha_sum
    rw [map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow]
  obtain ⟨c', hc'm, hc'_sum⟩ := exists_nonzero_rat_poly_of_complex_poly S' hS' (toLaur x)
    hx' m (fun r ↦ toLaur (a r)) ha_mem' ham_ne' ha_sum'
  have hmapS : (Subfield.closure S).map toLaur = Subfield.closure S' :=
    subfield_map_closure toLaur S
  have hex : ∀ r : ℕ, ∃ y : FracPS, y ∈ Subfield.closure S ∧ toLaur y = (c' r : LaurentSeries ℂ) := by
    intro r
    have hmem : (c' r : LaurentSeries ℂ) ∈ (Subfield.closure S).map toLaur := by
      rw [hmapS]; exact (c' r).2
    exact hmem
  choose cval hcmem hceq using hex
  let c : ℕ → Subfield.closure S := fun r ↦ ⟨cval r, hcmem r⟩
  refine ⟨c, ?_, ?_⟩
  · intro h0
    apply hc'm
    apply Subtype.ext
    have h1 : cval m = 0 := congrArg Subtype.val h0
    rw [← hceq m, h1, map_zero]
    rfl
  · apply toLaur.injective
    rw [map_zero, map_sum]
    have h1 : ∑ r ∈ Finset.range (m + 1), toLaur ((c r : FracPS) * x ^ r) =
        ∑ r ∈ Finset.range (m + 1), (c' r : LaurentSeries ℂ) * (toLaur x) ^ r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, map_pow]
      exact congrArg (· * (toLaur x) ^ r) (hceq r)
    rw [h1, hc'_sum]

private lemma minpoly_coeffs_mem_closure_of_ratFracPS (S : Set FracPS)
    (hS : S ⊆ (ratFracPS : Set FracPS))
    (x : FracPS) (hx_rat : x ∈ ratFracPS)
    (hx_int : IsIntegral (Subfield.closure (Set.range C_fracPS ∪ S)) x) :
    ∀ k : ℕ, ((minpoly (Subfield.closure (Set.range C_fracPS ∪ S)) x).coeff k : FracPS) ∈
      Subfield.closure S := by
  classical
  let L : Subfield FracPS := Subfield.closure (Set.range C_fracPS ∪ S)
  let L₀ : Subfield FracPS := Subfield.closure S
  have hL₀_le_L : L₀ ≤ L := Subfield.closure_mono Set.subset_union_right
  let P : Polynomial L := minpoly L x
  let m : ℕ := P.natDegree
  have hP_monic : P.Monic := minpoly.monic hx_int
  have hP_eval : ∑ r ∈ Finset.range (m + 1), (P.coeff r : FracPS) * x ^ r = 0 := by
    have haeval : Polynomial.aeval x P = 0 := minpoly.aeval L x
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap L FracPS)
      (Nat.lt_succ_self m)] at haeval
    exact haeval
  let Rsub : Subring FracPS := Subring.closure (Set.range C_fracPS ∪ S)
  have hfrac : ∀ r : ℕ, ∃ u v : FracPS,
      u ∈ Rsub ∧ v ∈ Rsub ∧ v ≠ 0 ∧ (P.coeff r : FracPS) = u / v :=
    fun r ↦ mem_subfield_closure_eq_div _ (P.coeff r).2
  choose u v hu hv hv0 hdiv using hfrac
  let V : FracPS := ∏ j ∈ Finset.range (m + 1), v j
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hv0 j
  let a : ℕ → FracPS := fun r ↦ u r * ∏ j ∈ (Finset.range (m + 1)).erase r, v j
  have ha_mem : ∀ r : ℕ, a r ∈ Rsub := fun r ↦
    Subring.mul_mem _ (hu r) (Subring.prod_mem _ fun j _ ↦ hv j)
  have ha_eq : ∀ r ∈ Finset.range (m + 1), a r = V * (P.coeff r : FracPS) := by
    intro r hr
    have hVsplit : V = v r * ∏ j ∈ (Finset.range (m + 1)).erase r, v j :=
      (Finset.mul_prod_erase (Finset.range (m + 1)) v hr).symm
    rw [hdiv r, hVsplit, mul_right_comm, mul_div_cancel₀ _ (hv0 r)]
  have ham_ne : a m ≠ 0 := by
    rw [ha_eq m (Finset.mem_range.mpr (Nat.lt_succ_self m)),
      show (P.coeff m : FracPS) = 1 from congrArg Subtype.val hP_monic.leadingCoeff,
      mul_one]
    exact hV0
  have ha_sum : ∑ r ∈ Finset.range (m + 1), a r * x ^ r = 0 := by
    calc ∑ r ∈ Finset.range (m + 1), a r * x ^ r
        = ∑ r ∈ Finset.range (m + 1), (V * (P.coeff r : FracPS)) * x ^ r :=
          Finset.sum_congr rfl fun r hr ↦ by rw [ha_eq r hr]
      _ = V * ∑ r ∈ Finset.range (m + 1), (P.coeff r : FracPS) * x ^ r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ mul_assoc V _ _
      _ = 0 := by rw [hP_eval, mul_zero]
  obtain ⟨c_rat, hcm_ne, hc_rat_sum⟩ :=
    exists_nonzero_rat_poly_FracPS S hS x hx_rat m a ha_mem ham_ne ha_sum
  have hcm_coe_ne : (c_rat m : FracPS) ≠ 0 :=
    fun h0 ↦ hcm_ne (Subtype.ext h0)
  -- Build monic degree-m polynomial Q ∈ L[X] with coefficients in L₀ and Q(x) = 0
  let qcoeff : ℕ → L := fun r ↦
    ⟨(c_rat r : FracPS) / (c_rat m : FracPS),
      hL₀_le_L (L₀.div_mem (c_rat r).2 (c_rat m).2)⟩
  let Q : Polynomial L := ∑ r ∈ Finset.range (m + 1), Polynomial.C (qcoeff r) * Polynomial.X ^ r
  have hQ_coeff : ∀ k : ℕ, Q.coeff k = if k < m + 1 then qcoeff k else 0 := by
    intro k
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp
  have hQ_deg_le : Q.natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hQ_coeff k, if_neg (by omega)]
  have hQ_coeff_m : Q.coeff m = 1 := by
    rw [hQ_coeff m, if_pos (Nat.lt_succ_self m)]
    apply Subtype.ext
    exact div_self hcm_coe_ne
  have hQ_deg : Q.natDegree = m :=
    le_antisymm hQ_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff_m]; exact one_ne_zero))
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQ_coeff_m]
  have hQ_eval : Polynomial.aeval x Q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (f := algebraMap L FracPS)
      (Nat.lt_succ_of_le hQ_deg_le)]
    have hsum_eq : ∑ r ∈ Finset.range (m + 1), (Q.coeff r : FracPS) * x ^ r =
        (∑ r ∈ Finset.range (m + 1), (c_rat r : FracPS) * x ^ r) / (c_rat m : FracPS) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hQ_coeff r, if_pos (Finset.mem_range.mp hr)]
      exact div_mul_eq_mul_div (c_rat r : FracPS) (c_rat m : FracPS) (x ^ r)
    change ∑ r ∈ Finset.range (m + 1), (Q.coeff r : FracPS) * x ^ r = 0
    rw [hsum_eq, hc_rat_sum, zero_div]
  have hPdvdQ : P ∣ Q := minpoly.dvd L x hQ_eval
  have hPQ : P = Q :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hQ_monic hPdvdQ hQ_deg_le).symm
  intro k
  rw [show minpoly L x = P from rfl, hPQ, hQ_coeff k]
  split_ifs with hk
  · exact L₀.div_mem (c_rat k).2 (c_rat m).2
  · exact L₀.zero_mem

/-! ### Periodic bounded holomorphic functions and embedding into `LaurentSeries ℂ` -/

private def PerBdd : Subring HolFun where
  carrier := {f | Function.Periodic (f.1 ∘ UpperHalfPlane.ofComplex) 1 ∧ IsBoundedAtImInfty f.1}
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩
  one_mem' := ⟨fun _ ↦ rfl, UpperHalfPlane.atImInfty.const_boundedAtFilter _⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨fun _ ↦ rfl, UpperHalfPlane.zero_form_isBoundedAtImInfty⟩
  neg_mem' hf := ⟨fun x ↦ congrArg Neg.neg (hf.1 x), hf.2.neg⟩

private instance : IsDomain PerBdd := NoZeroDivisors.to_isDomain _

private noncomputable def modularFormToPerBdd {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) : PerBdd :=
  ⟨⟨f, f.holo'⟩,
    ⟨SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0 N),
      ModularFormClass.bdd_at_infty f⟩⟩

private noncomputable def levelOneToPerBdd {k : ℤ} (f : ModularForm 𝒮ℒ k) : PerBdd :=
  ⟨⟨f, f.holo'⟩,
    ⟨SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL,
      ModularFormClass.bdd_at_infty f⟩⟩

private noncomputable def C_perBdd : ℂ →+* PerBdd where
  toFun c := ⟨C_hol c, ⟨fun _ ↦ rfl, UpperHalfPlane.atImInfty.const_boundedAtFilter _⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def qExpPerBdd : PerBdd →+* PowerSeries ℂ where
  toFun f := qExpansion 1 f.1.1
  map_one' := UpperHalfPlane.qExpansion_one 1
  map_mul' f g := UpperHalfPlane.qExpansion_mul
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos f.2.1 f.1.2 f.2.2)
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos g.2.1 g.1.2 g.2.2)
  map_zero' := UpperHalfPlane.qExpansion_zero 1
  map_add' f g := UpperHalfPlane.qExpansion_add
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos f.2.1 f.1.2 f.2.2)
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos g.2.1 g.1.2 g.2.2)

private lemma qExpPerBdd_injective : Function.Injective qExpPerBdd := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  apply Subtype.ext
  exact (UpperHalfPlane.qExpansion_eq_zero_iff one_pos f.2.1 f.1.2 f.2.2).mp hf

private noncomputable def toFracPSPerBdd : PerBdd →+* FracPS :=
  (algebraMap (PowerSeries ℂ) FracPS).comp qExpPerBdd

private lemma toFracPSPerBdd_injective : Function.Injective toFracPSPerBdd :=
  (IsFractionRing.injective (PowerSeries ℂ) FracPS).comp qExpPerBdd_injective

private lemma toFracPSPerBdd_C (c : ℂ) : toFracPSPerBdd (C_perBdd c) = C_fracPS c := by
  have h1 : qExpansion 1 (Function.const ℍ c) = PowerSeries.C c := by
    have hsm : qExpansion 1 (c • (1 : ℍ → ℂ)) = c • qExpansion 1 (1 : ℍ → ℂ) :=
      UpperHalfPlane.qExpansion_smul (f := (1 : ℍ → ℂ))
        (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (fun _ ↦ rfl)
          mdifferentiable_const (UpperHalfPlane.atImInfty.const_boundedAtFilter _)) c
    rw [show Function.const ℍ c = c • (1 : ℍ → ℂ) by ext; simp, hsm, UpperHalfPlane.qExpansion_one]
    ext n
    simp [PowerSeries.coeff_C]
  exact congrArg (algebraMap (PowerSeries ℂ) FracPS) h1

private abbrev FracPerBdd := FractionRing PerBdd

private noncomputable def ι_mer : FracPerBdd →+* MerFun :=
  IsFractionRing.lift (g := toMer.comp PerBdd.subtype)
    (toMer_injective.comp Subtype.val_injective)

private lemma ι_mer_injective : Function.Injective ι_mer := ι_mer.injective

private noncomputable def Φ_laur : FracPerBdd →+* FracPS :=
  IsFractionRing.lift (g := toFracPSPerBdd) toFracPSPerBdd_injective

private lemma Φ_laur_injective : Function.Injective Φ_laur := Φ_laur.injective

/-! ### Galois automorphisms of `MerFun` and UFD factorisation -/

private noncomputable def compSL_hol (γ : SL(2, ℤ)) : HolFun ≃+* HolFun where
  toFun f := ⟨fun τ ↦ f.1 (γ⁻¹ • τ),
    f.2.comp (UpperHalfPlane.mdifferentiable_smul (by simp))⟩
  invFun f := ⟨fun τ ↦ f.1 (γ • τ),
    f.2.comp (UpperHalfPlane.mdifferentiable_smul (by simp))⟩
  left_inv f := by
    apply Subtype.ext; funext τ
    change f.1 ((γ⁻¹ : SL(2, ℤ)) • (γ : SL(2, ℤ)) • τ) = f.1 τ
    rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv f := by
    apply Subtype.ext; funext τ
    change f.1 ((γ : SL(2, ℤ)) • (γ⁻¹ : SL(2, ℤ)) • τ) = f.1 τ
    rw [← mul_smul, mul_inv_cancel, one_smul]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable def autSL (γ : SL(2, ℤ)) : MerFun ≃+* MerFun :=
  IsFractionRing.ringEquivOfRingEquiv (compSL_hol γ)

private lemma autSL_toMer (γ : SL(2, ℤ)) (f : HolFun) :
    autSL γ (toMer f) = toMer (compSL_hol γ f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (compSL_hol γ) f

private lemma autSL_fixes_KN (N : ℕ) [NeZero N] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N)
    {z : MerFun} (hz : z ∈ KN N) : autSL γ z = z := by
  refine Subfield.closure_induction (p := fun z _ ↦ autSL γ z = z)
    ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (⟨c, rfl⟩ | rfl | rfl)
    · rw [C_mer, RingHom.comp_apply, autSL_toMer]
      exact congrArg toMer rfl
    · rw [j_mer, autSL_toMer]
      refine congrArg toMer ?_
      apply Subtype.ext; funext τ
      exact jFun_smul_SL γ⁻¹ τ
    · rw [jN_mer, autSL_toMer]
      refine congrArg toMer ?_
      apply Subtype.ext; funext τ
      exact jFunN_smul_Gamma0 N (inv_mem hγ) τ
  · exact map_one _
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro x _ hx; rw [map_neg, hx]
  · intro x _ hx; rw [map_inv₀, hx]
  · intro x y _ _ hx hy; rw [map_mul, hx, hy]

private lemma autSL_modularForm_div_delta_pow {M : ℕ} [NeZero M] {r : ℕ}
    (f : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) (12 * (r : ℤ)))
    {N : ℕ} [NeZero N] (g : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))
    {γ : SL(2, ℤ)} (hγ : mapGL ℝ γ = g.val) :
    autSL γ (toMer ⟨f, f.holo'⟩ / toMer delta_hol ^ r) =
      toMer ⟨SlashInvariantForm.quotientFunc f
        (⟦g⟧ : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ⧸
          ((Gamma0 M : Subgroup (GL (Fin 2) ℝ)).subgroupOf (Gamma0 N : Subgroup (GL (Fin 2) ℝ)))),
        quotientFunc_holo f _⟩ / toMer delta_hol ^ r := by
  rw [map_div₀, map_pow, autSL_toMer, autSL_toMer]
  have hnum : compSL_hol γ ⟨f, f.holo'⟩ * delta_hol ^ r =
      ⟨SlashInvariantForm.quotientFunc f (⟦g⟧ : _), quotientFunc_holo f _⟩ *
        (compSL_hol γ delta_hol) ^ r := by
    apply Subtype.ext; funext τ
    simp only [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply, compSL_hol,
      RingEquiv.coe_mk, Equiv.coe_fn_mk, delta_hol, SlashInvariantForm.quotientFunc_mk]
    have hΔ := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
      (show (γ⁻¹ : GL (Fin 2) ℝ) ∈ 𝒮ℒ from ⟨γ⁻¹, map_inv (mapGL ℝ) γ⟩) τ
    simp only [CuspForm.coe_discriminant] at hΔ
    have hinv_eq : (toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) γ))⁻¹ =
        mapGL ℝ (γ⁻¹) := (map_inv (mapGL ℝ) γ).symm
    have hsmul : (γ⁻¹ : GL (Fin 2) ℝ) • τ = γ⁻¹ • τ := by
      change (toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) γ))⁻¹ • τ = _
      rw [hinv_eq]; rfl
    rw [hsmul] at hΔ
    rw [← hγ, ← map_inv]
    change f (γ⁻¹ • τ) * ModularForm.discriminant τ ^ r =
      (⇑f ∣[12 * (r : ℤ)] (γ⁻¹ : SL(2, ℤ))) τ * ModularForm.discriminant (γ⁻¹ • τ) ^ r
    rw [ModularForm.SL_slash_apply, hΔ, mul_pow]
    have hden_ne : denom (γ⁻¹ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
    have hpow : (denom (γ⁻¹ : GL (Fin 2) ℝ) τ ^ (-12 * (r : ℤ))) *
        (denom (γ⁻¹ : GL (Fin 2) ℝ) τ ^ (12 : ℤ)) ^ r = 1 := by
      rw [← zpow_natCast (denom _ τ ^ (12 : ℤ)) r, ← _root_.zpow_mul, ← zpow_add₀ hden_ne]
      have : -12 * (r : ℤ) + 12 * (r : ℤ) = 0 := by ring
      rw [this, zpow_zero]
    have hden_eq : denom (γ⁻¹ : SL(2, ℤ)) τ = denom (γ⁻¹ : GL (Fin 2) ℝ) τ := by
      change denom (mapGL ℝ γ⁻¹) τ = denom (toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) γ))⁻¹ τ
      rw [hinv_eq]
    rw [hden_eq, ← neg_mul]
    calc f (γ⁻¹ • τ) * ModularForm.discriminant τ ^ r
        = f (γ⁻¹ • τ) * ((denom (γ⁻¹ : GL (Fin 2) ℝ) τ ^ (-12 * (r : ℤ))) *
            (denom (γ⁻¹ : GL (Fin 2) ℝ) τ ^ (12 : ℤ)) ^ r) * ModularForm.discriminant τ ^ r := by
          rw [hpow, mul_one]
      _ = _ := by ring
  have hcompΔ_ne : toMer (compSL_hol γ delta_hol) ^ r ≠ 0 := by
    apply pow_ne_zero r
    intro h0
    have hsub : compSL_hol γ delta_hol = 0 := toMer_injective (h0.trans (map_zero toMer).symm)
    exact ModularForm.discriminant_ne_zero (γ⁻¹ • UpperHalfPlane.I)
      (congrFun (congrArg Subtype.val hsub) UpperHalfPlane.I)
  rw [div_eq_div_iff hcompΔ_ne (pow_ne_zero r toMer_delta_ne_zero),
    ← map_pow, ← map_mul, ← map_pow, ← map_mul, hnum]

private lemma exists_root_of_dvd_prod_X_sub_C {E : Type*} [Field E] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → E) {R : Polynomial E}
    (hdvd : R ∣ ∏ q ∈ s, (Polynomial.X - Polynomial.C (F q)))
    (hdeg : 0 < R.natDegree) :
    ∃ q ∈ s, R.eval (F q) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    have h0 : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hroot : R.eval (F a) = 0
    · exact ⟨a, Finset.mem_insert_self a s, hroot⟩
    · have hndvd : ¬ (Polynomial.X - Polynomial.C (F a)) ∣ R := by
        intro h
        exact hroot (Polynomial.dvd_iff_isRoot.mp h)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (F a)) R :=
        (Polynomial.irreducible_X_sub_C (F a)).coprime_iff_not_dvd.mpr hndvd
      obtain ⟨q, hqs, hq⟩ := ih (hcop.symm.dvd_of_dvd_mul_left hdvd)
      exact ⟨q, Finset.mem_insert_of_mem hqs, hq⟩

private lemma natDegree_pos_of_irreducible_field {K : Type*} [Field K] {p : Polynomial K}
    (hp : Irreducible p) : 0 < p.natDegree := by
  by_contra h0
  have hdeg0 : p.natDegree = 0 := by omega
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp.ne_zero (by rw [hpC, hc, map_zero])
  exact hp.not_isUnit (by rw [hpC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))

private lemma eq_pow_of_monic_dvd_prod_roots {K E : Type*} [Field K] [Field E]
    (ι : K →+* E) {P : Polynomial K} (hP_monic : P.Monic) (hP_irr : Irreducible P)
    {ι_fin : Type*} [DecidableEq ι_fin] (s : Finset ι_fin) (F : ι_fin → E)
    (hF : ∀ q ∈ s, P.eval₂ ι (F q) = 0)
    (C : Polynomial K) (hC_monic : C.Monic)
    (hdvd : C.map ι ∣ ∏ q ∈ s, (Polynomial.X - Polynomial.C (F q))) :
    ∃ t : ℕ, C = P ^ t := by
  generalize hn : C.natDegree = n
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases hn0 : n = 0
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      exact Polynomial.eq_one_of_monic_natDegree_zero hC_monic (hn.trans hn0)
    · have hC_not_unit : ¬ IsUnit C := fun hu ↦
        hn0 (hn ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
      have hC_ne : C ≠ 0 := hC_monic.ne_zero
      obtain ⟨R, hR_irr, hRdvdC⟩ := WfDvdMonoid.exists_irreducible_factor hC_not_unit hC_ne
      have hR_deg : 0 < (R.map ι).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective ι.injective]
        exact natDegree_pos_of_irreducible_field hR_irr
      have hRdvd_prod : R.map ι ∣ ∏ q ∈ s, (Polynomial.X - Polynomial.C (F q)) :=
        (Polynomial.map_dvd ι hRdvdC).trans hdvd
      obtain ⟨q₀, hq₀s, hq₀root⟩ := exists_root_of_dvd_prod_X_sub_C s F hRdvd_prod hR_deg
      have hR_eval : R.eval₂ ι (F q₀) = 0 := by
        rwa [← Polynomial.eval_map]
      have hPdvdR : P ∣ R := by
        by_contra hndvd
        obtain ⟨u, v, huv⟩ := hP_irr.coprime_iff_not_dvd.mpr hndvd
        have heval := congrArg (Polynomial.eval₂ ι (F q₀)) huv
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
          hF q₀ hq₀s, hR_eval, mul_zero, add_zero] at heval
        exact zero_ne_one heval
      obtain ⟨C', hC'⟩ := hPdvdR.trans hRdvdC
      have hC'_monic : C'.Monic := by
        have hlc : (P * C').leadingCoeff = 1 := hC' ▸ hC_monic.leadingCoeff
        rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
        exact hlc
      have hP_deg_pos : 0 < P.natDegree := natDegree_pos_of_irreducible_field hP_irr
      have hC'_deg_lt : C'.natDegree < n := by
        have hdeg : C.natDegree = P.natDegree + C'.natDegree := by
          rw [hC', Polynomial.natDegree_mul hP_monic.ne_zero hC'_monic.ne_zero]
        omega
      have hC'_dvd : C'.map ι ∣ ∏ q ∈ s, (Polynomial.X - Polynomial.C (F q)) := by
        have h1 : C'.map ι ∣ C.map ι := by
          rw [hC', Polynomial.map_mul]
          exact dvd_mul_left _ _
        exact h1.trans hdvd
      obtain ⟨t, ht⟩ := ih C'.natDegree hC'_deg_lt C' hC'_monic hC'_dvd rfl
      exact ⟨t + 1, by rw [hC', ht, pow_succ']⟩

/-! ### Subfield transport between `MerFun` and `FracPS` via `FracPerBdd` -/

private noncomputable def toFP : PerBdd →+* FracPerBdd := algebraMap PerBdd FracPerBdd

private noncomputable def e4_3_mf : ModularForm 𝒮ℒ 12 :=
  (ModularForm.E₄.pow 3).mcast (by decide)

private noncomputable def delta_per : PerBdd :=
  levelOneToPerBdd (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

private noncomputable def j_fp : FracPerBdd :=
  toFP (levelOneToPerBdd e4_3_mf) / toFP delta_per

private noncomputable def jN_fp (N : ℕ) [NeZero N] : FracPerBdd :=
  toFP (modularFormToPerBdd (E₄CubedN N)) / toFP (modularFormToPerBdd (DeltaN N))

private lemma ι_mer_toFP_C (c : ℂ) : ι_mer (toFP (C_perBdd c)) = C_mer c := by
  simp only [ι_mer, toFP, IsFractionRing.lift_algebraMap, RingHom.comp_apply, C_mer]
  exact congrArg toMer rfl

private lemma ι_mer_j_fp : ι_mer j_fp = j_mer := by
  simp only [j_fp, map_div₀, ι_mer, toFP, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  change toMer ⟨e4_3_mf, e4_3_mf.holo'⟩ / toMer delta_hol = toMer j_hol
  rw [div_eq_iff toMer_delta_ne_zero, ← map_mul]
  refine congrArg toMer ?_
  apply Subtype.ext; funext τ
  simp only [Subring.coe_mul, Pi.mul_apply, j_hol, delta_hol, jFun, e4_3_mf, ModularForm.coe_mcast,
    ModularForm.coe_pow, Pi.pow_apply]
  exact (div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero τ)).symm

private lemma ι_mer_jN_fp (N : ℕ) [NeZero N] : ι_mer (jN_fp N) = jN_mer N := by
  simp only [jN_fp, map_div₀, ι_mer, toFP, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  change toMer ⟨E₄CubedN N, _⟩ / toMer ⟨DeltaN N, _⟩ = toMer (jN_hol N)
  have hden_ne : toMer ⟨DeltaN N, (DeltaN N).holo'⟩ ≠ 0 := by
    intro h0
    exact DeltaN_ne_zero N UpperHalfPlane.I
      (congrFun (congrArg Subtype.val (toMer_injective (h0.trans (map_zero toMer).symm)))
        UpperHalfPlane.I)
  rw [div_eq_iff hden_ne, ← map_mul]
  refine congrArg toMer ?_
  apply Subtype.ext; funext τ
  simp only [Subring.coe_mul, Pi.mul_apply, jN_hol, jFunN]
  exact (div_mul_cancel₀ _ (DeltaN_ne_zero N τ)).symm

private lemma Φ_laur_toFP_C (c : ℂ) : Φ_laur (toFP (C_perBdd c)) = C_fracPS c := by
  simp only [Φ_laur, toFP, IsFractionRing.lift_algebraMap, toFracPSPerBdd_C]

private lemma Φ_laur_delta_mem_rat : Φ_laur (toFP delta_per) ∈ ratFracPS := by
  simp only [Φ_laur, toFP, IsFractionRing.lift_algebraMap, toFracPSPerBdd, RingHom.comp_apply,
    algebraMap_mem_ratFracPS_iff]
  exact isRatSeries_qExpansion_discriminant

private lemma Φ_laur_j_fp_mem_rat : Φ_laur j_fp ∈ ratFracPS := by
  simp only [j_fp, map_div₀]
  refine ratFracPS.div_mem ?_ Φ_laur_delta_mem_rat
  simp only [Φ_laur, toFP, IsFractionRing.lift_algebraMap, toFracPSPerBdd, RingHom.comp_apply,
    algebraMap_mem_ratFracPS_iff]
  change IsRatSeries (qExpansion 1 e4_3_mf)
  simpa [e4_3_mf, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] using
    isRatSeries_pow isRatSeries_qExpansion_E₄ 3

private lemma Φ_laur_jN_fp_mem_rat (N : ℕ) [NeZero N] : Φ_laur (jN_fp N) ∈ ratFracPS := by
  simp only [jN_fp, map_div₀]
  refine ratFracPS.div_mem ?_ ?_
  · simp only [Φ_laur, toFP, IsFractionRing.lift_algebraMap, toFracPSPerBdd, RingHom.comp_apply,
      algebraMap_mem_ratFracPS_iff]
    exact isRatSeries_qExpansion_E₄CubedN N
  · simp only [Φ_laur, toFP, IsFractionRing.lift_algebraMap, toFracPSPerBdd, RingHom.comp_apply,
      algebraMap_mem_ratFracPS_iff]
    exact isRatSeries_qExpansion_DeltaN N

private noncomputable def K_fp (N : ℕ) [NeZero N] : Subfield FracPerBdd :=
  Subfield.closure (Set.range (toFP.comp C_perBdd) ∪ {j_fp, jN_fp N})

private noncomputable def K_fp_rat (N : ℕ) [NeZero N] : Subfield FracPerBdd :=
  Subfield.closure {j_fp, jN_fp N}

private noncomputable def S_laur (N : ℕ) [NeZero N] : Set FracPS :=
  {Φ_laur j_fp, Φ_laur (jN_fp N)}

private noncomputable def K_laur (N : ℕ) [NeZero N] : Subfield FracPS :=
  Subfield.closure (Set.range C_fracPS ∪ S_laur N)

private noncomputable def K_laur_rat (N : ℕ) [NeZero N] : Subfield FracPS :=
  Subfield.closure (S_laur N)

private lemma K_fp_map_ι_mer (N : ℕ) [NeZero N] : (K_fp N).map ι_mer = KN N := by
  rw [K_fp, subfield_map_closure]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    RingHom.comp_apply]
  constructor
  · rintro ⟨y, (⟨c, rfl⟩ | rfl | rfl), rfl⟩
    · exact Or.inl ⟨c, (ι_mer_toFP_C c).symm⟩
    · exact Or.inr (Or.inl ι_mer_j_fp)
    · exact Or.inr (Or.inr (ι_mer_jN_fp N))
  · rintro (⟨c, rfl⟩ | rfl | rfl)
    · exact ⟨toFP (C_perBdd c), Or.inl ⟨c, rfl⟩, ι_mer_toFP_C c⟩
    · exact ⟨j_fp, Or.inr (Or.inl rfl), ι_mer_j_fp⟩
    · exact ⟨jN_fp N, Or.inr (Or.inr rfl), ι_mer_jN_fp N⟩

private lemma K_fp_map_Φ_laur (N : ℕ) [NeZero N] : (K_fp N).map Φ_laur = K_laur N := by
  rw [K_fp, K_laur, subfield_map_closure]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    RingHom.comp_apply, S_laur]
  constructor
  · rintro ⟨y, (⟨c, rfl⟩ | rfl | rfl), rfl⟩
    · exact Or.inl ⟨c, (Φ_laur_toFP_C c).symm⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨c, rfl⟩ | rfl | rfl)
    · exact ⟨toFP (C_perBdd c), Or.inl ⟨c, rfl⟩, Φ_laur_toFP_C c⟩
    · exact ⟨j_fp, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨jN_fp N, Or.inr (Or.inr rfl), rfl⟩

private lemma K_fp_rat_map_ι_mer (N : ℕ) [NeZero N] : (K_fp_rat N).map ι_mer = KN_rat N := by
  rw [K_fp_rat, KN_rat, subfield_map_closure]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact Or.inl ι_mer_j_fp
    · exact Or.inr (ι_mer_jN_fp N)
  · rintro (rfl | rfl)
    · exact ⟨j_fp, Or.inl rfl, ι_mer_j_fp⟩
    · exact ⟨jN_fp N, Or.inr rfl, ι_mer_jN_fp N⟩

private lemma K_fp_rat_map_Φ_laur (N : ℕ) [NeZero N] : (K_fp_rat N).map Φ_laur = K_laur_rat N := by
  rw [K_fp_rat, K_laur_rat, subfield_map_closure]
  congr 1
  ext x
  simp [S_laur, eq_comm]

private noncomputable def e_mer (N : ℕ) [NeZero N] : K_fp N ≃+* KN N :=
  RingEquiv.ofBijective
    (RingHom.restrict ι_mer (K_fp N) (KN N) (fun x hx ↦ by rw [← K_fp_map_ι_mer N]; exact ⟨x, hx, rfl⟩))
    ⟨fun _ _ hab ↦ Subtype.ext (ι_mer_injective (congrArg Subtype.val hab)),
     fun y ↦ by
       have hy : (y : MerFun) ∈ (K_fp N).map ι_mer := by rw [K_fp_map_ι_mer N]; exact y.2
       obtain ⟨x, hx, hxy⟩ := hy
       exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

private noncomputable def e_laur (N : ℕ) [NeZero N] : K_fp N ≃+* K_laur N :=
  RingEquiv.ofBijective
    (RingHom.restrict Φ_laur (K_fp N) (K_laur N) (fun x hx ↦ by rw [← K_fp_map_Φ_laur N]; exact ⟨x, hx, rfl⟩))
    ⟨fun _ _ hab ↦ Subtype.ext (Φ_laur_injective (congrArg Subtype.val hab)),
     fun y ↦ by
       have hy : (y : FracPS) ∈ (K_fp N).map Φ_laur := by rw [K_fp_map_Φ_laur N]; exact y.2
       obtain ⟨x, hx, hxy⟩ := hy
       exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

private lemma minpoly_coeffs_mem_KN_rat (N : ℕ) [NeZero N]
    (x_fp : FracPerBdd)
    (hx_rat : Φ_laur x_fp ∈ ratFracPS)
    (hx_int : IsIntegral (KN N) (ι_mer x_fp)) :
    ∀ k : ℕ, ((minpoly (KN N) (ι_mer x_fp)).coeff k : MerFun) ∈ KN_rat N := by
  let P_KN : Polynomial (KN N) := minpoly (KN N) (ι_mer x_fp)
  have hP_monic : P_KN.Monic := minpoly.monic hx_int
  have hP_irr : Irreducible P_KN := minpoly.irreducible hx_int
  let e_KN_laur : KN N ≃+* K_laur N := (e_mer N).symm.trans (e_laur N)
  let P_laur : Polynomial (K_laur N) := P_KN.map e_KN_laur.toRingHom
  have hP_laur_monic : P_laur.Monic := hP_monic.map _
  have hP_laur_irr : Irreducible P_laur := by
    refine ⟨fun hu ↦ hP_irr.1 ?_, fun a b hab ↦ ?_⟩
    · have h1 := hu.map (Polynomial.mapRingHom e_KN_laur.symm.toRingHom)
      simpa [P_laur, Polynomial.map_map] using h1
    · have h1 : P_KN = a.map e_KN_laur.symm.toRingHom * b.map e_KN_laur.symm.toRingHom := by
        have := congrArg (Polynomial.map e_KN_laur.symm.toRingHom) hab
        simpa [P_laur, Polynomial.map_map] using this
      rcases hP_irr.isUnit_or_isUnit h1 with ha | hb
      · left
        have := ha.map (Polynomial.mapRingHom e_KN_laur.toRingHom)
        simpa [Polynomial.map_map] using this
      · right
        have := hb.map (Polynomial.mapRingHom e_KN_laur.toRingHom)
        simpa [Polynomial.map_map] using this
  have hP_fp_eval : (P_KN.map (e_mer N).symm.toRingHom).eval₂ (K_fp N).subtype x_fp = 0 := by
    apply ι_mer_injective
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : ι_mer.comp (K_fp N).subtype = (KN N).subtype.comp (e_mer N).toRingHom := by
      ext z; rfl
    rw [hcomp, Polynomial.eval₂_map]
    have hcancel : ((KN N).subtype.comp (e_mer N).toRingHom).comp (e_mer N).symm.toRingHom =
        (KN N).subtype := by
      ext z
      change (((e_mer N) ((e_mer N).symm z) : KN N) : MerFun) = (z : MerFun)
      rw [(e_mer N).apply_symm_apply]
    rw [hcancel]
    exact minpoly.aeval (KN N) (ι_mer x_fp)
  have hP_laur_eval : Polynomial.aeval (Φ_laur x_fp) P_laur = 0 := by
    have h0 := congrArg Φ_laur hP_fp_eval
    rw [map_zero, Polynomial.hom_eval₂] at h0
    have hcomp : Φ_laur.comp (K_fp N).subtype = (K_laur N).subtype.comp (e_laur N).toRingHom := by
      ext z; rfl
    rw [hcomp, ← Polynomial.eval₂_map, Polynomial.map_map] at h0
    change Polynomial.eval₂ (K_laur N).subtype (Φ_laur x_fp)
      (P_KN.map ((e_laur N).toRingHom.comp (e_mer N).symm.toRingHom)) = 0
    exact h0
  have hΦ_x_int : IsIntegral (K_laur N) (Φ_laur x_fp) :=
    ⟨P_laur, hP_laur_monic, by simpa [Polynomial.aeval_def] using hP_laur_eval⟩
  have hP_laur_eq_minpoly : P_laur = minpoly (K_laur N) (Φ_laur x_fp) :=
    minpoly.eq_of_irreducible_of_monic hP_laur_irr hP_laur_eval hP_laur_monic
  have hS_laur_rat : S_laur N ⊆ (ratFracPS : Set FracPS) := by
    rintro x (rfl | rfl)
    · exact Φ_laur_j_fp_mem_rat
    · exact Φ_laur_jN_fp_mem_rat N
  intro k
  have hk_laur : (P_laur.coeff k : FracPS) ∈ K_laur_rat N := by
    rw [hP_laur_eq_minpoly]
    exact minpoly_coeffs_mem_closure_of_ratFracPS (S_laur N) hS_laur_rat (Φ_laur x_fp) hx_rat hΦ_x_int k
  have hk_map : (P_laur.coeff k : FracPS) ∈ (K_fp_rat N).map Φ_laur := by
    rw [K_fp_rat_map_Φ_laur N]; exact hk_laur
  obtain ⟨y, hy_rat, hy_eq⟩ := hk_map
  have hy_in_K : y ∈ K_fp N := Subfield.closure_mono (fun x hx ↦ Or.inr hx) hy_rat
  have he_eq : (e_mer N).symm (P_KN.coeff k) = ⟨y, hy_in_K⟩ := by
    apply (e_laur N).injective
    apply Subtype.ext
    change (e_KN_laur.toRingHom (P_KN.coeff k) : FracPS) = Φ_laur y
    rw [← Polynomial.coeff_map]
    exact hy_eq.symm
  have hcoeff_eq : (P_KN.coeff k : MerFun) = ι_mer y := by
    have h1 := congrArg (fun z : K_fp N ↦ ((e_mer N) z : MerFun)) he_eq
    change (((e_mer N) ((e_mer N).symm (P_KN.coeff k)) : KN N) : MerFun) = ι_mer y at h1
    rw [(e_mer N).apply_symm_apply] at h1
    exact h1
  rw [show minpoly (KN N) (ι_mer x_fp) = P_KN from rfl, hcoeff_eq, ← K_fp_rat_map_ι_mer N]
  exact ⟨y, hy_rat, rfl⟩

private lemma Φ_laur_mem_ratFracPS_of_ι_mer_mem_KN_rat (N : ℕ) [NeZero N]
    {y_fp : FracPerBdd} (hy : ι_mer y_fp ∈ KN_rat N) :
    Φ_laur y_fp ∈ ratFracPS := by
  have hy_map : ι_mer y_fp ∈ (K_fp_rat N).map ι_mer := by
    rw [K_fp_rat_map_ι_mer N]; exact hy
  obtain ⟨y, hy_rat, hy_eq⟩ := hy_map
  have hy_eq' : y_fp = y := ι_mer_injective hy_eq.symm
  rw [hy_eq']
  have hmem : Φ_laur y ∈ K_laur_rat N := by
    rw [← K_fp_rat_map_Φ_laur N]; exact ⟨y, hy_rat, rfl⟩
  have hS_rat : S_laur N ⊆ (ratFracPS : Set FracPS) := by
    rintro x (rfl | rfl)
    · exact Φ_laur_j_fp_mem_rat
    · exact Φ_laur_jN_fp_mem_rat N
  exact (Subfield.closure_le.mpr hS_rat) hmem

/-! ### Rationality of the trace for weight `12 * r` -/

private lemma trace_isRatSeries_of_weight_twelve_mul {N M : ℕ} [NeZero N] [NeZero M] (r : ℕ)
    (f : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) (12 * (r : ℤ)))
    (hf : IsRatSeries (qExpansion 1 f)) :
    letI : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsFiniteRelIndex
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
      ⟨((inferInstance : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.trans
        (inferInstance : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.symm).1⟩
    IsRatSeries (qExpansion 1 (ModularForm.trace (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f)) := by
  classical
  let hfin : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsFiniteRelIndex
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨((inferInstance : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.trans
      (inferInstance : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.symm).1⟩
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Gamma0 M : Subgroup (GL (Fin 2) ℝ))
  let ℋ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  let 𝒬 := ℋ ⧸ (𝒢.subgroupOf ℋ)
  let : Fintype 𝒬 := Fintype.ofFinite 𝒬
  let d : ℕ := Fintype.card 𝒬
  let i₀ : 𝒬 := ⟦1⟧
  have hd_pos : 1 ≤ d := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let F : 𝒬 → MerFun := fun q ↦
    toMer ⟨SlashInvariantForm.quotientFunc f q, quotientFunc_holo f q⟩ / toMer delta_hol ^ r
  have hF₀ : F i₀ = toMer ⟨f, f.holo'⟩ / toMer delta_hol ^ r := by
    have h1 : (⟨SlashInvariantForm.quotientFunc f i₀, quotientFunc_holo f i₀⟩ : HolFun) =
        ⟨f, f.holo'⟩ := by
      apply Subtype.ext; simp [i₀]
    simp [F, h1]
  -- Step 1: Coefficients of C_poly = ∏ (X - C (F q)) lie in KN N
  let C_poly : Polynomial MerFun := ∏ q : 𝒬, (Polynomial.X - Polynomial.C (F q))
  have hC_mem : ∀ k : ℕ, C_poly.coeff k ∈ KN N := by
    intro k
    rw [prod_X_sub_C_coeff_eq]
    split_ifs with hk
    · set m := (Finset.univ : Finset 𝒬).card - k
      let : MulAction ℋ {I : Finset 𝒬 // I.card = m} := subsetCardAction ℋ 𝒬 m
      let u : {I : Finset 𝒬 // I.card = m} → ℍ → ℂ := fun I ↦
        ∏ q ∈ I.1, SlashInvariantForm.quotientFunc f q
      have hcard_eq : ∀ I : {I : Finset 𝒬 // I.card = m},
          (12 * (r : ℤ)) * (I.1.card : ℤ) = 12 * ((r * m : ℕ) : ℤ) := by
        intro I; rw [I.2]; push_cast; ring
      let e_m : ModularForm ℋ (12 * ((r * m : ℕ) : ℤ)) :=
        modularFormOfEquivariantSum (ℋ := ℋ) (W := 12 * ((r * m : ℕ) : ℤ)) u
          (fun g hg I ↦ by
            rw [← hcard_eq I, prod_slash_of_hasDetOne hg]
            simp only [SlashInvariantForm.quotientFunc_smul _ hg]
            let e : Equiv.Perm 𝒬 := MulAction.toPerm (⟨g, hg⟩ : ℋ)⁻¹
            change ∏ q ∈ I.1, SlashInvariantForm.quotientFunc f (e q) =
              ∏ q ∈ I.1.map e.toEmbedding, SlashInvariantForm.quotientFunc f q
            exact (Finset.prod_map I.1 e.toEmbedding _).symm)
          (fun I ↦ MDifferentiable.prod fun q _ ↦ quotientFunc_holo f q)
          (fun I c hc ↦ by
            rw [← hcard_eq I]
            exact isBoundedAt_finset_prod fun q _ ↦ quotientFunc_bdd f q hc)
      have hem_eq : ∑ I ∈ Finset.univ.powersetCard m, ∏ q ∈ I, F q =
          toMer ⟨e_m, e_m.holo'⟩ / toMer delta_hol ^ (r * m) := by
        have hhol : (⟨e_m, e_m.holo'⟩ : HolFun) =
            ∑ I : {I : Finset 𝒬 // I.card = m},
              ∏ q ∈ I.1, ⟨SlashInvariantForm.quotientFunc f q, quotientFunc_holo f q⟩ := by
          apply Subtype.ext; funext τ
          change (∑ I : {I : Finset 𝒬 // I.card = m}, u I) τ = _
          simp only [u, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_finsetProd,
            Finset.sum_apply, Finset.prod_apply]
        rw [hhol, map_sum, Finset.sum_div]
        let e_sub : {I : Finset 𝒬 // I.card = m} ≃ {I // I ∈ Finset.univ.powersetCard m} :=
          Equiv.subtypeEquivRight (fun I ↦ by simp [Finset.mem_powersetCard])
        rw [← Finset.sum_attach (Finset.univ.powersetCard m)]
        refine (Fintype.sum_equiv e_sub _ _ fun I ↦ ?_).symm
        rw [map_prod, show (e_sub I).1 = I.1 from rfl]
        simp only [F, Finset.prod_div_distrib, Finset.prod_const, I.2, ← pow_mul]
      rw [hem_eq]
      exact (KN N).mul_mem ((KN N).pow_mem ((KN N).neg_mem (KN N).one_mem) _)
        (gamma0_modularForm_div_delta_pow_mem_KN N (r * m) e_m)
    · exact (KN N).zero_mem
  -- Pull C_poly back to Polynomial (KN N)
  let C_KN : Polynomial (KN N) :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C ⟨C_poly.coeff k, hC_mem k⟩ * Polynomial.X ^ k
  have hC_deg_le : C_poly.natDegree ≤ d := by
    calc C_poly.natDegree ≤ ∑ _q : 𝒬, (Polynomial.X - Polynomial.C (F _q)).natDegree :=
          Polynomial.natDegree_prod_le Finset.univ _
      _ = d := by simp [d]
  have hC_KN_map : C_KN.map (KN N).subtype = C_poly := by
    ext k
    simp only [C_KN, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := Finset.mem_range.not.mp hk; omega)).symm
  have hC_poly_monic : C_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun q _ ↦
    Polynomial.monic_X_sub_C (F q)
  have hC_KN_monic : C_KN.Monic := by
    have h1 : (C_KN.map (KN N).subtype).Monic := hC_KN_map ▸ hC_poly_monic
    exact Polynomial.monic_map_iff.mp h1
  -- Step 2: F i₀ is integral over KN N
  have hF₀_int : IsIntegral (KN N) (F i₀) := by
    refine ⟨C_KN, hC_KN_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval (F i₀) (C_KN.map (KN N).subtype) = 0
    rw [hC_KN_map]
    simp only [C_poly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  let P_KN : Polynomial (KN N) := minpoly (KN N) (F i₀)
  have hP_monic : P_KN.Monic := minpoly.monic hF₀_int
  have hP_irr : Irreducible P_KN := minpoly.irreducible hF₀_int
  -- Step 3: Transport to FracPS via FracPerBdd to prove coeffs of P_KN lie in KN_rat N
  let f_per : PerBdd := modularFormToPerBdd f
  let tr_f := ModularForm.trace ℋ f
  let tr_per : PerBdd := modularFormToPerBdd tr_f
  let F₀_fp : FracPerBdd := toFP f_per / toFP delta_per ^ r
  let tr_fp : FracPerBdd := toFP tr_per / toFP delta_per ^ r
  have hι_F₀ : ι_mer F₀_fp = F i₀ := by
    rw [hF₀]
    simp only [F₀_fp, map_div₀, map_pow, ι_mer, toFP, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    have h1 : PerBdd.subtype f_per = ⟨f, f.holo'⟩ := rfl
    have h2 : PerBdd.subtype delta_per = delta_hol := rfl
    rw [h1, h2]
  have hι_tr : ι_mer tr_fp = toMer ⟨tr_f, tr_f.holo'⟩ / toMer delta_hol ^ r := by
    simp only [tr_fp, map_div₀, map_pow, ι_mer, toFP, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    have h1 : PerBdd.subtype tr_per = ⟨tr_f, tr_f.holo'⟩ := rfl
    have h2 : PerBdd.subtype delta_per = delta_hol := rfl
    rw [h1, h2]
  have hΦ_F₀_rat : Φ_laur F₀_fp ∈ ratFracPS := by
    simp only [F₀_fp, map_div₀, map_pow]
    refine ratFracPS.div_mem ?_ (ratFracPS.pow_mem Φ_laur_delta_mem_rat r)
    simp only [Φ_laur, toFP, IsFractionRing.lift_algebraMap, toFracPSPerBdd, RingHom.comp_apply,
      algebraMap_mem_ratFracPS_iff]
    exact hf
  have hP_KN_rat : ∀ k : ℕ, (P_KN.coeff k : MerFun) ∈ KN_rat N := by
    have hF₀_fp_int : IsIntegral (KN N) (ι_mer F₀_fp) := hι_F₀.symm ▸ hF₀_int
    intro k
    have h1 := minpoly_coeffs_mem_KN_rat N F₀_fp hΦ_F₀_rat hF₀_fp_int k
    rwa [hι_F₀] at h1
  -- Step 4: Every conjugate F q is a root of P_KN via autSL
  have hF_roots : ∀ q ∈ (Finset.univ : Finset 𝒬), P_KN.eval₂ (KN N).subtype (F q) = 0 := by
    intro q _
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨γ, hγ_mem, hγ_eq⟩ := g.2
      have h0 : (autSL γ).toRingHom (P_KN.eval₂ (KN N).subtype (F i₀)) = 0 := by
        rw [show P_KN.eval₂ (KN N).subtype (F i₀) = 0 from minpoly.aeval (KN N) (F i₀), map_zero]
      rw [Polynomial.hom_eval₂] at h0
      have hfix : (autSL γ).toRingHom.comp (KN N).subtype = (KN N).subtype := by
        ext z
        exact autSL_fixes_KN N hγ_mem z.2
      rw [hfix, hF₀] at h0
      change P_KN.eval₂ (KN N).subtype (autSL γ (toMer ⟨f, f.holo'⟩ / toMer delta_hol ^ r)) = 0 at h0
      rw [autSL_modularForm_div_delta_pow f g hγ_eq] at h0
      exact h0
  -- Step 5: UFD gives C_KN = P_KN ^ t, so all coeffs of C_KN lie in KN_rat N
  obtain ⟨t, ht⟩ := eq_pow_of_monic_dvd_prod_roots (KN N).subtype hP_monic hP_irr
    Finset.univ F hF_roots C_KN hC_KN_monic (by rw [hC_KN_map])
  have hpow_rat : ∀ (n : ℕ) (p : Polynomial (KN N)),
      (∀ k, (p.coeff k : MerFun) ∈ KN_rat N) → ∀ k, ((p ^ n).coeff k : MerFun) ∈ KN_rat N := by
    intro n p hp
    induction n with
    | zero =>
      intro k
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact (KN_rat N).one_mem
      · exact (KN_rat N).zero_mem
    | succ n ih =>
      intro k
      rw [pow_succ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ (p ^ n).coeff a * p.coeff b)]
      simp only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul]
      exact (KN_rat N).sum_mem fun i _ ↦ (KN_rat N).mul_mem (ih i) (hp (k - i))
  have hC_rat : ∀ k : ℕ, (C_KN.coeff k : MerFun) ∈ KN_rat N := by
    rw [ht]
    exact hpow_rat t P_KN hP_KN_rat
  -- Step 6: Extract the (d - 1)-th coefficient = - trace(f) / Δ^r
  have htr_mem_KN_rat : toMer ⟨tr_f, tr_f.holo'⟩ / toMer delta_hol ^ r ∈ KN_rat N := by
    have hcoeff_d1 : (C_KN.coeff (d - 1) : MerFun) = -(∑ q : 𝒬, F q) := by
      have hmap_c : (C_KN.coeff (d - 1) : MerFun) = C_poly.coeff (d - 1) := by
        rw [← hC_KN_map, Polynomial.coeff_map]; rfl
      rw [hmap_c, prod_X_sub_C_coeff_eq]
      have hcard_univ : (Finset.univ : Finset 𝒬).card = d := rfl
      rw [hcard_univ, if_pos (Nat.sub_le d 1), show d - (d - 1) = 1 by omega, pow_one]
      simp only [neg_one_mul, Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
        Finset.prod_singleton]
    have hsum_F : ∑ q : 𝒬, F q = toMer ⟨tr_f, tr_f.holo'⟩ / toMer delta_hol ^ r := by
      simp only [F, ← Finset.sum_div, ← map_sum]
      refine congrArg (fun x ↦ toMer x / toMer delta_hol ^ r) ?_
      apply Subtype.ext; funext τ
      simp only [tr_f, ModularForm.coe_trace, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
    have hneg_mem : -(toMer ⟨tr_f, tr_f.holo'⟩ / toMer delta_hol ^ r) ∈ KN_rat N := by
      rw [← hsum_F, ← hcoeff_d1]
      exact hC_rat (d - 1)
    simpa using (KN_rat N).neg_mem hneg_mem
  -- Step 7: Transfer tr_fp ∈ K_fp_rat to FracPS and conclude IsRatSeries
  have hΦ_tr_rat : Φ_laur tr_fp ∈ ratFracPS :=
    Φ_laur_mem_ratFracPS_of_ι_mer_mem_KN_rat N (hι_tr ▸ htr_mem_KN_rat)
  have hΦ_trf_rat : Φ_laur (toFP tr_per) ∈ ratFracPS := by
    have hdelta_ne : Φ_laur (toFP delta_per) ^ r ≠ 0 := by
      apply pow_ne_zero r
      intro h0
      have h1 : toFP delta_per = 0 := Φ_laur_injective (h0.trans (map_zero Φ_laur).symm)
      have h2 : delta_per = 0 :=
        IsFractionRing.injective PerBdd FracPerBdd (h1.trans (map_zero toFP).symm)
      exact ModularForm.discriminant_ne_zero UpperHalfPlane.I
        (congrFun (congrArg (fun z : PerBdd ↦ z.1.1) h2) UpperHalfPlane.I)
    have hmul : Φ_laur (toFP tr_per) = Φ_laur tr_fp * Φ_laur (toFP delta_per) ^ r := by
      simp only [tr_fp, map_div₀, map_pow]
      exact (div_mul_cancel₀ _ hdelta_ne).symm
    rw [hmul]
    exact ratFracPS.mul_mem hΦ_tr_rat (ratFracPS.pow_mem Φ_laur_delta_mem_rat r)
  simp only [Φ_laur, toFP, IsFractionRing.lift_algebraMap, toFracPSPerBdd, RingHom.comp_apply,
    algebraMap_mem_ratFracPS_iff] at hΦ_trf_rat
  exact hΦ_trf_rat

/-! ### Weight bumping from any even `k ≥ 2` to a multiple of `12` -/

private lemma exists_levelOne_weight_bump (k : ℕ) (hk2 : Even k) :
    ∃ (w₀ r : ℕ) (h₀ : ModularForm 𝒮ℒ (w₀ : ℤ)),
      (k : ℤ) + (w₀ : ℤ) = 12 * (r : ℤ) ∧
      IsRatSeries (qExpansion 1 h₀) ∧
      (qExpansion 1 h₀).coeff 0 = 1 := by
  have hE4_0 : (qExpansion 1 ModularForm.E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩
  have hE6_0 : (qExpansion 1 ModularForm.E₆).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨3, rfl⟩
  have hrem : k % 12 = 0 ∨ k % 12 = 2 ∨ k % 12 = 4 ∨ k % 12 = 6 ∨ k % 12 = 8 ∨ k % 12 = 10 := by
    obtain ⟨m, rfl⟩ := hk2
    omega
  rcases hrem with h0 | h2 | h4 | h6 | h8 | h10
  · refine ⟨0, k / 12, (1 : ModularForm 𝒮ℒ 0).mcast (by decide), by omega, ?_, ?_⟩
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_one]; exact isRatSeries_one
    · rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_one]; simp
  · refine ⟨10, (k + 10) / 12, (ModularForm.E₄.mul ModularForm.E₆).mcast (by decide), by omega, ?_, ?_⟩
    · simp only [ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
      exact isRatSeries_mul isRatSeries_qExpansion_E₄ isRatSeries_qExpansion_E₆
    · rw [ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hE4_0, hE6_0, mul_one]
  · refine ⟨8, (k + 8) / 12, (ModularForm.E₄.pow 2).mcast (by decide), by omega, ?_, ?_⟩
    · simp only [ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
      exact isRatSeries_pow isRatSeries_qExpansion_E₄ 2
    · rw [ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hE4_0, one_pow]
  · refine ⟨6, (k + 6) / 12, ModularForm.E₆, by omega, isRatSeries_qExpansion_E₆, hE6_0⟩
  · refine ⟨4, (k + 4) / 12, ModularForm.E₄, by omega, isRatSeries_qExpansion_E₄, hE4_0⟩
  · refine ⟨14, (k + 14) / 12, ((ModularForm.E₄.pow 2).mul ModularForm.E₆).mcast (by decide),
      by omega, ?_, ?_⟩
    · simp only [ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
      exact isRatSeries_mul (isRatSeries_pow isRatSeries_qExpansion_E₄ 2) isRatSeries_qExpansion_E₆
    · rw [ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hE4_0, hE6_0, one_pow, mul_one]

private lemma traceGamma0_mul_levelOne {N M : ℕ} [NeZero N] [NeZero M] {k w₀ : ℤ}
    (f : CuspForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k)
    (h₀ : ModularForm 𝒮ℒ w₀)
    {W : ℤ} (hW : k + w₀ = W) :
    letI : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsFiniteRelIndex
        (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
      ⟨((inferInstance : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.trans
        (inferInstance : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.symm).1⟩
    let f' : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) W :=
      ((f : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k).mul
        (restrictModularForm (Gamma0_coe_le_SL M) h₀)).mcast hW
    (ModularForm.trace (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f' : ℍ → ℂ) =
      (OMA.S_mo_352602.traceGamma0 N M f : ℍ → ℂ) * (h₀ : ℍ → ℂ) := by
  let : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsFiniteRelIndex
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
    ⟨((inferInstance : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.trans
      (inferInstance : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.symm).1⟩
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := (Gamma0 M : Subgroup (GL (Fin 2) ℝ))
  let ℋ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  let f' : ModularForm 𝒢 W :=
    ((f : ModularForm 𝒢 k).mul (restrictModularForm (Gamma0_coe_le_SL M) h₀)).mcast hW
  funext τ
  simp only [OMA.S_mo_352602.traceGamma0, CuspForm.coe_trace, ModularForm.coe_trace,
    Pi.mul_apply, Finset.sum_apply, Finset.sum_mul]
  let : Fintype (ℋ ⧸ 𝒢.subgroupOf ℋ) := Fintype.ofFinite _
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun q _ ↦ ?_
  induction q using Quotient.inductionOn with
  | h g =>
    simp only [SlashInvariantForm.quotientFunc_mk]
    have hg_sl : g.val⁻¹ ∈ 𝒮ℒ := Gamma0_coe_le_SL N (inv_mem g.2)
    have hslash : (⇑f' ∣[W] g.val⁻¹) = (⇑f ∣[k] g.val⁻¹) * ⇑h₀ := by
      subst hW
      change ((⇑f * ⇑h₀) ∣[k + w₀] g.val⁻¹) = _
      rw [mul_slash_of_hasDetOne hg_sl]
      congr 1
      exact h₀.slash_action_eq' g.val⁻¹ hg_sl
    exact congrFun hslash τ

private lemma main_proof :
    ∀ (N M : ℕ) [NeZero N] [NeZero M], N ∣ M →
    ∀ (k : ℤ) (f : CuspForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k),
      (∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 f).coeff n = (r : ℂ)) →
      ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 (OMA.S_mo_352602.traceGamma0 N M f)).coeff n = (r : ℂ) := by
  intro N M _ _ _ k f hf
  rcases lt_or_ge k 0 with hk_neg | hk_nonneg
  · have hf0 : (f : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k) = 0 :=
      ModularForm.isZero_of_neg_weight hk_neg _
    have htr0 : (OMA.S_mo_352602.traceGamma0 N M f : ℍ → ℂ) = 0 := by
      have hf_fun : (f : ℍ → ℂ) = 0 := congrArg DFunLike.coe hf0
      ext τ
      simp only [OMA.S_mo_352602.traceGamma0, CuspForm.coe_trace, Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h g => simp [hf_fun]
    rw [htr0, UpperHalfPlane.qExpansion_zero]
    exact isRatSeries_zero
  · rcases Int.even_or_odd k with hk_even | hk_odd
    · lift k to ℕ using hk_nonneg
      obtain ⟨w₀, r, h₀, hW, hh₀_rat, hh₀_0⟩ :=
        exists_levelOne_weight_bump k (by exact_mod_cast hk_even)
      let : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsFiniteRelIndex
          (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) :=
        ⟨((inferInstance : (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.trans
          (inferInstance : (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).IsArithmetic).is_commensurable.symm).1⟩
      let f' : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) (12 * (r : ℤ)) :=
        ((f : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k).mul
          (restrictModularForm (Gamma0_coe_le_SL M) h₀)).mcast hW
      have hf'_rat : IsRatSeries (qExpansion 1 f') := by
        have hq : qExpansion 1 f' = qExpansion 1 f * qExpansion 1 h₀ := by
          change qExpansion 1 (⇑f * ⇑h₀) = _
          exact ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods_Gamma0 M)
            f (restrictModularForm (Gamma0_coe_le_SL M) h₀)
        rw [hq]
        exact isRatSeries_mul hf hh₀_rat
      have htr'_rat : IsRatSeries (qExpansion 1 (ModularForm.trace (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f')) :=
        trace_isRatSeries_of_weight_twelve_mul r f' hf'_rat
      have htr_mul := traceGamma0_mul_levelOne (N := N) f h₀ hW
      have hq_mul : qExpansion 1 (ModularForm.trace (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f') =
          qExpansion 1 (OMA.S_mo_352602.traceGamma0 N M f) * qExpansion 1 h₀ := by
        rw [htr_mul]
        exact ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods_Gamma0 N)
          (OMA.S_mo_352602.traceGamma0 N M f) (restrictModularForm (Gamma0_coe_le_SL N) h₀)
      rw [hq_mul] at htr'_rat
      exact isRatSeries_of_mul_right htr'_rat hh₀_rat hh₀_0
    · have hf0 : (f : ModularForm (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) k) = 0 :=
        ModularForm.eq_zero_of_neg_one_mem (neg_one_mem_Gamma0_coe M) hk_odd _
      have htr0 : (OMA.S_mo_352602.traceGamma0 N M f : ℍ → ℂ) = 0 := by
        have hf_fun : (f : ℍ → ℂ) = 0 := congrArg DFunLike.coe hf0
        ext τ
        simp only [OMA.S_mo_352602.traceGamma0, CuspForm.coe_trace, Finset.sum_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        induction q using Quotient.inductionOn with
        | h g => simp [hf_fun]
      rw [htr0, UpperHalfPlane.qExpansion_zero]
      exact isRatSeries_zero

end Mo352602Proof

theorem OMA.solution : type_of% @OMA.S_mo_352602.main :=
  Mo352602Proof.main_proof
