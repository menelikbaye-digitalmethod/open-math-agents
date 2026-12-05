import OMAStatements.S_mo_402547

open scoped Matrix Topology

namespace OMA.P_mo_402547

open Filter OMA.S_mo_402547
open scoped Matrix.Norms.Operator

variable {n : ℕ}

theorem hurwitz_of_norm_le {M : Matrix (Fin n) (Fin n) ℝ} {T c : ℝ} (hT : 0 < T) (hc0 : 0 ≤ c)
    (hc : c < 1) (h : ‖NormedSpace.exp (T • M)‖ ≤ c) : IsHurwitz M := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ s ∈ Set.Icc (0 : ℝ) T, ‖NormedSpace.exp (s • M)‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).continuousOn)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT.le⟩)
  have key : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖NormedSpace.exp ((s + k * T) • M)‖ ≤ K * c ^ k := by
    intro k
    induction k with
    | zero => intro s hs; simpa using hK s hs
    | succ k ih =>
      intro s hs
      have e : (s + ((k + 1 : ℕ) : ℝ) * T) • M = (s + k * T) • M + T • M := by
        rw [← add_smul]; push_cast; ring_nf
      rw [e, Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left _).smul_right _)]
      calc _ ≤ ‖NormedSpace.exp ((s + k * T) • M)‖ * ‖NormedSpace.exp (T • M)‖ := norm_mul_le _ _
        _ ≤ (K * c ^ k) * c :=
          mul_le_mul (ih s hs) h (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg hc0 _))
        _ = K * c ^ (k + 1) := by ring
  unfold IsHurwitz
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hlim : Tendsto (fun t : ℝ => K * c ^ ⌊t / T⌋₊) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))).const_mul K
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hq : 0 ≤ t / T := div_nonneg ht hT.le
  set k := ⌊t / T⌋₊
  have h1 : (k : ℝ) ≤ t / T := Nat.floor_le hq
  have h2 : t / T < k + 1 := Nat.lt_floor_add_one _
  have h1' : (k : ℝ) * T ≤ t := by rwa [le_div_iff₀ hT] at h1
  have h2' : t < (k + 1) * T := by rwa [div_lt_iff₀ hT] at h2
  have := key k (t - k * T) ⟨by linarith, by nlinarith⟩
  simpa using this

theorem hurwitz_eventually {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsHurwitz M) :
    ∀ᶠ M' in 𝓝 M, IsHurwitz M' := by
  have h1 : ∀ᶠ t in atTop, ‖NormedSpace.exp (t • M)‖ < 1 / 2 :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hM).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨T, hT, hT0⟩ := (h1.and (eventually_gt_atTop 0)).exists
  have hc : ContinuousAt (fun M' : Matrix (Fin n) (Fin n) ℝ => ‖NormedSpace.exp (T • M')‖) M :=
    ((NormedSpace.exp_continuous.comp (continuous_const_smul T)).norm).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hT)] with M' hM'
  exact hurwitz_of_norm_le hT0 (by norm_num) (by norm_num) hM'.le

theorem hurwitz_transpose {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsHurwitz M) : IsHurwitz Mᵀ := by
  unfold IsHurwitz at *
  have e : (fun t : ℝ => NormedSpace.exp (t • Mᵀ)) = fun t => (NormedSpace.exp (t • M))ᵀ := by
    funext t; rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  rw [e]
  simpa [Function.comp_def] using
    ((continuous_id.matrix_transpose).tendsto (0 : Matrix (Fin n) (Fin n) ℝ)).comp hM

theorem sylvester_zero {N M X : Matrix (Fin n) (Fin n) ℝ} (hN : IsHurwitz N) (hM : IsHurwitz M)
    (h : N * X + X * M = 0) : X = 0 := by
  set φ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => NormedSpace.exp (s • N) * X * NormedSpace.exp (s • M) with hφ
  have hd : ∀ t, HasDerivAt φ 0 t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) N t
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t
    have h3 := (h1.mul_const X).fun_mul h2
    have key : NormedSpace.exp (t • N) * N * X * NormedSpace.exp (t • M) +
        NormedSpace.exp (t • N) * X * (M * NormedSpace.exp (t • M)) = 0 := by
      rw [show NormedSpace.exp (t • N) * N * X * NormedSpace.exp (t • M) +
          NormedSpace.exp (t • N) * X * (M * NormedSpace.exp (t • M)) =
          NormedSpace.exp (t • N) * (N * X + X * M) * NormedSpace.exp (t • M) by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc], h]
      simp
    exact h3.congr_deriv key
  have hconst : ∀ t, φ t = X := by
    intro t
    rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0]
    simp [φ]
  have hlim : Tendsto φ atTop (𝓝 0) := by
    have := (hN.mul_const X).mul hM
    simpa using this
  have hX : Tendsto φ atTop (𝓝 X) := by
    have : φ = fun _ => X := funext hconst
    rw [this]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hX hlim

theorem isInvertible_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (hL : Function.Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (L : E →ₗ[ℝ] E) hL).toContinuousLinearEquiv, by ext x; rfl⟩

end OMA.P_mo_402547

open Filter OMA.S_mo_402547 OMA.P_mo_402547
open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_402547.main := by
  intro n q A B Q₀ R₀ P₀ _ hR₀ hP₀
  obtain ⟨hPs, hPe, hPh⟩ := hP₀
  have hRs : R₀ᵀ = R₀ := by
    have := hR₀.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨U, rfl⟩ := hR₀.isUnit
  have hUis : ((U : Matrix (Fin q) (Fin q) ℝ)⁻¹)ᵀ = (U : Matrix (Fin q) (Fin q) ℝ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hRs]
  let Lb : Matrix (Fin q) (Fin q) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun R => B * R * Bᵀ
        map_add' := fun R S => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c R => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hLb : ∀ R, Lb R = B * R * Bᵀ := fun R => rfl
  let f : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ) × Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ :=
    fun v => Aᵀ * v.2 + v.2 * A - v.2 * Lb (Ring.inverse v.1.2) * v.2 + v.1.1
  have hfeq : ∀ x P, f (x, P) = Aᵀ * P + P * A - P * B * x.2⁻¹ * Bᵀ * P + x.1 := by
    intro x P
    simp only [f, hLb, Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_assoc]
  have hbr : ∀ (R : Matrix (Fin q) (Fin q) ℝ) P, B * (R⁻¹ * Bᵀ * P) = Lb (Ring.inverse R) * P := by
    intro R P
    simp only [hLb, Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_assoc]
  have hGs : ∀ R : Matrix (Fin q) (Fin q) ℝ, Rᵀ = R →
      (Lb (Ring.inverse R))ᵀ = Lb (Ring.inverse R) := by
    intro R hR
    simp only [hLb, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.nonsing_inv_eq_ringInverse, Matrix.transpose_nonsing_inv, hR, Matrix.mul_assoc]
  have hfT : ∀ (x : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ) P,
      x.1ᵀ = x.1 → x.2ᵀ = x.2 → f (x, Pᵀ) = (f (x, P))ᵀ := by
    intro x P h1 h2
    have hG := hGs x.2 h2
    simp only [f, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, hG, h1, Matrix.mul_assoc]
    abel
  set G₀ := Lb (Ring.inverse (U : Matrix (Fin q) (Fin q) ℝ)) with hG₀
  have hG0s : G₀ᵀ = G₀ := hGs _ hRs
  have hcl : IsHurwitz (A - G₀ * P₀) := by rw [← hbr]; exact hPh
  set u : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ) × Matrix (Fin n) (Fin n) ℝ :=
    ((Q₀, (U : Matrix (Fin q) (Fin q) ℝ)), P₀) with hu
  have hfu : f u = 0 := by
    rw [hu, hfeq, hPe, neg_add_cancel]
  have hP : HasStrictFDerivAt (fun v : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ) ×
      Matrix (Fin n) (Fin n) ℝ => v.2) (ContinuousLinearMap.snd ℝ _ _) u := hasStrictFDerivAt_snd
  have hQ := (hasStrictFDerivAt_fst (p := u) (𝕜 := ℝ)).fst
  have hR := (hasStrictFDerivAt_fst (p := u) (𝕜 := ℝ)).snd
  have hI := (hasStrictFDerivAt_ringInverse (𝕜 := ℝ) U).comp u hR
  have hG := Lb.hasStrictFDerivAt.comp u hI
  obtain ⟨f', hf, e1, e2⟩ : ∃ f' : ((Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ) ×
      Matrix (Fin n) (Fin n) ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ, HasStrictFDerivAt f f' u ∧
      (∀ X, f' (0, X) = Aᵀ * X + X * A - (P₀ * G₀ * X + X * G₀ * P₀)) ∧
      (∀ dQ dR, f' ((dQ, dR), 0) = dQ + P₀ * (B * ((U : Matrix (Fin q) (Fin q) ℝ)⁻¹ * dR *
        (U : Matrix (Fin q) (Fin q) ℝ)⁻¹) * Bᵀ) * P₀) := by
    refine ⟨_, (((hP.const_mul Aᵀ).add (hP.mul_const' A)).sub ((hP.fun_mul' hG).fun_mul' hP)).add hQ,
      ?_, ?_⟩
    · intro X
      calc _ = Aᵀ * X + X * A - (P₀ * G₀ * X + (P₀ * Lb (-(((U⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) :
            Matrix (Fin q) (Fin q) ℝ) * 0 * ((U⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) :
            Matrix (Fin q) (Fin q) ℝ))) + X * G₀) * P₀) + 0 := rfl
        _ = _ := by simp
    · intro dQ dR
      calc _ = Aᵀ * 0 + 0 * A - (P₀ * G₀ * 0 + (P₀ * Lb (-(((U⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) :
            Matrix (Fin q) (Fin q) ℝ) * dR * ((U⁻¹ : (Matrix (Fin q) (Fin q) ℝ)ˣ) :
            Matrix (Fin q) (Fin q) ℝ))) + 0 * G₀) * P₀) + dQ := rfl
        _ = _ := by
          simp only [hLb, Matrix.coe_units_inv, Matrix.mul_zero, Matrix.zero_mul,
            add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
          abel
  have hinj : Function.Injective (f' ∘L ContinuousLinearMap.inr ℝ
      (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ) (Matrix (Fin n) (Fin n) ℝ)) := by
    intro X Y hXY
    change f' (0, X) = f' (0, Y) at hXY
    rw [e1, e1] at hXY
    rw [← sub_eq_zero]
    apply sylvester_zero (hurwitz_transpose hcl) hcl
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hPs, hG0s]
    calc _ = (Aᵀ * X + X * A - (P₀ * G₀ * X + X * G₀ * P₀)) -
        (Aᵀ * Y + Y * A - (P₀ * G₀ * Y + Y * G₀ * P₀)) := by noncomm_ring
      _ = 0 := by rw [hXY, sub_self]
  have hinv := isInvertible_of_injective _ hinj
  set ψ := hf.implicitFunctionOfProdDomain hinv with hψ
  have h1 := hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have h2 := hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have h3 := hf.eventually_apply_implicitFunctionOfProdDomain hinv
  have hψ0 : ψ (Q₀, (U : Matrix (Fin q) (Fin q) ℝ)) = P₀ := (h1.self_of_nhds).1 rfl
  have h2' : HasFDerivAt ψ (-(f' ∘L ContinuousLinearMap.inr ℝ
      (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ) (Matrix (Fin n) (Fin n) ℝ)).inverse ∘L
      (f' ∘L ContinuousLinearMap.inl ℝ (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ)
        (Matrix (Fin n) (Fin n) ℝ))) (Q₀, (U : Matrix (Fin q) (Fin q) ℝ)) := h2.hasFDerivAt
  have hψt : Tendsto ψ (𝓝 (Q₀, (U : Matrix (Fin q) (Fin q) ℝ))) (𝓝 P₀) := by
    have := h2'.continuousAt.tendsto
    rwa [hψ0] at this
  have hbr' : ∀ P, B * ((U : Matrix (Fin q) (Fin q) ℝ)⁻¹ * Bᵀ * P) = G₀ * P := fun P => hbr _ P
  refine ⟨ψ, hψ0, h2'.differentiableAt, ?_, ?_⟩
  · intro dQ dR
    have hD : fderiv ℝ ψ (Q₀, (U : Matrix (Fin q) (Fin q) ℝ)) (dQ, dR) =
        -((f' ∘L ContinuousLinearMap.inr ℝ (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ)
          (Matrix (Fin n) (Fin n) ℝ)).inverse (f' ((dQ, dR), 0))) := by
      rw [h2'.fderiv]; rfl
    obtain ⟨w, hw⟩ : ∃ w, w = (f' ∘L ContinuousLinearMap.inr ℝ
        (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ)
        (Matrix (Fin n) (Fin n) ℝ)).inverse (f' ((dQ, dR), 0)) := ⟨_, rfl⟩
    have hyw : f' ((dQ, dR), 0) = f' (0, w) := (hinv.inverse_apply_eq).1 hw.symm
    have hK : ((U : Matrix (Fin q) (Fin q) ℝ)⁻¹ * Bᵀ * P₀)ᵀ * dR *
        ((U : Matrix (Fin q) (Fin q) ℝ)⁻¹ * Bᵀ * P₀) =
        P₀ * (B * ((U : Matrix (Fin q) (Fin q) ℝ)⁻¹ * dR * (U : Matrix (Fin q) (Fin q) ℝ)⁻¹) * Bᵀ) *
          P₀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPs, hUis, Matrix.mul_assoc]
    rw [hD, ← hw, hbr', hK, Matrix.transpose_sub, Matrix.transpose_mul, hPs, hG0s]
    rw [e2, e1] at hyw
    generalize B * ((U : Matrix (Fin q) (Fin q) ℝ)⁻¹ * dR * (U : Matrix (Fin q) (Fin q) ℝ)⁻¹) *
      Bᵀ = KK at hyw ⊢
    calc _ = (dQ + P₀ * KK * P₀) - (Aᵀ * w + w * A - (P₀ * G₀ * w + w * G₀ * P₀)) := by
          noncomm_ring
      _ = 0 := by rw [hyw, sub_self]
  · have hTt : Tendsto (fun x => (x, (ψ x)ᵀ)) (𝓝 (Q₀, (U : Matrix (Fin q) (Fin q) ℝ))) (𝓝 u) := by
      have ht : Tendsto (fun x => (ψ x)ᵀ) (𝓝 (Q₀, (U : Matrix (Fin q) (Fin q) ℝ))) (𝓝 P₀) := by
        have := ((continuous_id.matrix_transpose).tendsto P₀).comp hψt
        simpa [hPs, Function.comp_def] using this
      exact tendsto_id.prodMk_nhds ht
    have E2 := hTt.eventually h1
    have hcl' : Tendsto (fun x : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ =>
        A - Lb (Ring.inverse x.2) * ψ x) (𝓝 (Q₀, (U : Matrix (Fin q) (Fin q) ℝ)))
        (𝓝 (A - G₀ * P₀)) := by
      have hi : Tendsto (fun x : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin q) (Fin q) ℝ =>
          Ring.inverse x.2) (𝓝 (Q₀, (U : Matrix (Fin q) (Fin q) ℝ)))
          (𝓝 (Ring.inverse (U : Matrix (Fin q) (Fin q) ℝ))) :=
        (NormedRing.inverse_continuousAt U).tendsto.comp (continuous_snd.tendsto _)
      exact tendsto_const_nhds.sub (((Lb.continuous.tendsto _).comp hi).mul hψt)
    have E4 := hcl'.eventually (hurwitz_eventually hcl)
    filter_upwards [h3, E2, E4] with x hx1 hx2 hx4 hQs hRs'
    have hx1' : f (x, ψ x) = 0 := hx1.trans hfu
    have hGx := hGs x.2 hRs'
    have hsym : (ψ x)ᵀ = ψ x := by
      have : f (x, (ψ x)ᵀ) = f u := by
        rw [hfT x (ψ x) hQs hRs', hx1', hfu, Matrix.transpose_zero]
      exact (hx2.1 this).symm
    intro P
    constructor
    · rintro ⟨hPs', hPe', hPh'⟩
      have eP : f (x, P) = 0 := by rw [hfeq, hPe', neg_add_cancel]
      have hPh2 : IsHurwitz (A - Lb (Ring.inverse x.2) * P) := by rw [← hbr]; exact hPh'
      rw [← sub_eq_zero]
      apply sylvester_zero (hurwitz_transpose hPh2) hx4
      rw [Matrix.transpose_sub, Matrix.transpose_mul, hPs', hGx]
      calc _ = f (x, P) - f (x, ψ x) := by simp only [f]; noncomm_ring
        _ = 0 := by rw [eP, hx1', sub_zero]
    · rintro rfl
      refine ⟨hsym, ?_, ?_⟩
      · have := hx1'
        rw [hfeq] at this
        exact eq_neg_of_add_eq_zero_left this
      · rw [hbr]; exact hx4

