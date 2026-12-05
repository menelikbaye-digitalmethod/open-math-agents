import OMAStatements.S_mo_264804

namespace OMA.P_mo_264804

open scoped TensorProduct
open OMA.S_mo_264804

private noncomputable def vec2 (a b : ℂ) : H :=
  WithLp.toLp 2 ![a, b]

private lemma vec2_eq_smul (a b : ℂ) :
    vec2 a b = a • vec2 1 0 + b • vec2 0 1 := by
  ext i
  fin_cases i <;> simp [vec2]

private lemma norm_vec2_sq (a b : ℂ) : ‖vec2 a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2]
  have hnn : 0 ≤ ∑ i : Fin 2, ‖vec2 a b i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hnn, Fin.sum_univ_two]
  simp [vec2]

private lemma norm_le_one_coords (u : H) (hu : ‖u‖ ≤ 1) : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 ≤ 1 := by
  have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  rw [PiLp.norm_eq_of_L2] at h1
  have hnn : 0 ≤ ∑ i : Fin 2, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hnn, Fin.sum_univ_two] at h1
  exact h1

private noncomputable def wState : (H ⊗[ℂ] H) ⊗[ℂ] H :=
  ((vec2 1 0 ⊗ₜ[ℂ] vec2 1 0) ⊗ₜ[ℂ] vec2 0 1) +
  ((vec2 1 0 ⊗ₜ[ℂ] vec2 0 1) ⊗ₜ[ℂ] vec2 1 0) +
  ((vec2 0 1 ⊗ₜ[ℂ] vec2 1 0) ⊗ₜ[ℂ] vec2 1 0)

private lemma toCoord3_tmul (x y z : H) (i j k : Fin 2) :
    toCoord3 ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) i j k = x i * y j * z k := by
  simp [toCoord3, toCoord2]

private lemma toCoord3_wState (i j k : Fin 2) :
    toCoord3 wState i j k =
      (if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0) +
      (if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0) +
      (if i = 1 ∧ j = 0 ∧ k = 0 then 1 else 0) := by
  simp only [wState, map_add, Pi.add_apply]
  rw [toCoord3_tmul, toCoord3_tmul, toCoord3_tmul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [vec2]

private lemma hilbNorm_wState : hilbNorm wState = Real.sqrt 3 := by
  unfold hilbNorm
  congr 1
  simp only [Fin.sum_univ_two, toCoord3_wState]
  norm_num

private noncomputable def omega : ℂ :=
  (-1 / 2 : ℝ) + Complex.I * (Real.sqrt 3 / 2 : ℝ)

private lemma omega_sq : omega ^ 2 + omega + 1 = 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega, pow_two]
    nlinarith
  · simp [omega, pow_two]
    ring

private lemma omega_cube : omega ^ 3 = 1 := by
  have h1 : omega ^ 3 - 1 = (omega - 1) * (omega ^ 2 + omega + 1) := by ring
  rw [omega_sq, mul_zero] at h1
  exact sub_eq_zero.mp h1

private lemma norm_omega : ‖omega‖ = 1 := by
  have hsq : ‖omega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : omega.re = -1 / 2 := by simp [omega]
    have him : omega.im = Real.sqrt 3 / 2 := by simp [omega]
    rw [Complex.normSq_apply, hre, him]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg omega]

private lemma projNorm_wState_le : projNorm wState ≤ 3 * Real.sqrt 3 / 2 := by
  set α : ℂ := ((Real.sqrt (2 / 3) : ℝ) : ℂ)
  set β : ℂ := ((Real.sqrt (1 / 3) : ℝ) : ℂ)
  set c0 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let x : Fin 3 → H := fun k => vec2 α (omega ^ (k : ℕ) * β)
  let c : Fin 3 → ℂ := fun k => c0 * omega ^ (3 - (k : ℕ))
  have hx_norm : ∀ k : Fin 3, ‖x k‖ ≤ 1 := by
    intro k
    have hsq : ‖x k‖ ^ 2 = 1 := by
      rw [norm_vec2_sq]
      have hα : ‖α‖ ^ 2 = 2 / 3 := by
        simp only [α, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by norm_num)
      have hβ : ‖β‖ ^ 2 = 1 / 3 := by
        simp only [β, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by norm_num)
      have hωk : ‖omega ^ (k : ℕ) * β‖ ^ 2 = 1 / 3 := by
        rw [norm_mul, norm_pow, norm_omega, one_pow, one_mul, hβ]
      linarith
    nlinarith [norm_nonneg (x k)]
  have hc_sum : ∑ k : Fin 3, ‖c k‖ = 3 * Real.sqrt 3 / 2 := by
    have hc_norm : ∀ k : Fin 3, ‖c k‖ = Real.sqrt 3 / 2 := by
      intro k
      simp only [c, norm_mul, norm_pow, norm_omega, one_pow, mul_one]
      simp only [c0, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    simp [hc_norm]
    ring
  have hw_eq : wState = ∑ k : Fin 3, c k • ((x k ⊗ₜ[ℂ] x k) ⊗ₜ[ℂ] x k) := by
    let e0 := vec2 1 0
    let e1 := vec2 0 1
    have hx_split : ∀ k : Fin 3, x k = α • e0 + (omega ^ (k : ℕ) * β) • e1 :=
      fun k => vec2_eq_smul α (omega ^ (k : ℕ) * β)
    have hterm : ∀ k : Fin 3,
        c k • ((x k ⊗ₜ[ℂ] x k) ⊗ₜ[ℂ] x k) =
          (c k * α ^ 3) • ((e0 ⊗ₜ[ℂ] e0) ⊗ₜ[ℂ] e0) +
          (c k * (α ^ 2 * (omega ^ (k : ℕ) * β))) • ((e0 ⊗ₜ[ℂ] e0) ⊗ₜ[ℂ] e1) +
          (c k * (α ^ 2 * (omega ^ (k : ℕ) * β))) • ((e0 ⊗ₜ[ℂ] e1) ⊗ₜ[ℂ] e0) +
          (c k * (α * (omega ^ (k : ℕ) * β) ^ 2)) • ((e0 ⊗ₜ[ℂ] e1) ⊗ₜ[ℂ] e1) +
          (c k * (α ^ 2 * (omega ^ (k : ℕ) * β))) • ((e1 ⊗ₜ[ℂ] e0) ⊗ₜ[ℂ] e0) +
          (c k * (α * (omega ^ (k : ℕ) * β) ^ 2)) • ((e1 ⊗ₜ[ℂ] e0) ⊗ₜ[ℂ] e1) +
          (c k * (α * (omega ^ (k : ℕ) * β) ^ 2)) • ((e1 ⊗ₜ[ℂ] e1) ⊗ₜ[ℂ] e0) +
          (c k * (omega ^ (k : ℕ) * β) ^ 3) • ((e1 ⊗ₜ[ℂ] e1) ⊗ₜ[ℂ] e1) := by
      intro k
      rw [hx_split k]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, smul_add, smul_smul]
      ring_nf
      module
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
    have hsum_0 : ∑ k : Fin 3, c k = 0 := by
      rw [Fin.sum_univ_three]
      simp only [c]
      have h1 : omega ^ 3 = 1 := omega_cube
      have h2 : omega ^ 2 + omega + 1 = 0 := omega_sq
      change c0 * omega ^ 3 + c0 * omega ^ 2 + c0 * omega ^ 1 = 0
      rw [h1, pow_one]
      linear_combination c0 * h2
    have hsum_1 : ∑ k : Fin 3, c k * omega ^ (k : ℕ) = 3 * c0 := by
      rw [Fin.sum_univ_three]
      simp only [c]
      have h1 : omega ^ 3 = 1 := omega_cube
      change c0 * omega ^ 3 * omega ^ 0 + c0 * omega ^ 2 * omega ^ 1 + c0 * omega ^ 1 * omega ^ 2 =
        3 * c0
      have h_alg : c0 * omega ^ 3 * omega ^ 0 + c0 * omega ^ 2 * omega ^ 1 +
          c0 * omega ^ 1 * omega ^ 2 = c0 * (omega ^ 3 + omega ^ 3 + omega ^ 3) := by ring
      rw [h_alg, h1]
      ring
    have hsum_2 : ∑ k : Fin 3, c k * omega ^ (2 * (k : ℕ)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [c]
      have h1 : omega ^ 3 = 1 := omega_cube
      have h2 : omega ^ 2 + omega + 1 = 0 := omega_sq
      change c0 * omega ^ 3 * omega ^ 0 + c0 * omega ^ 2 * omega ^ 2 + c0 * omega ^ 1 * omega ^ 4 = 0
      have h_alg : c0 * omega ^ 3 * omega ^ 0 + c0 * omega ^ 2 * omega ^ 2 +
          c0 * omega ^ 1 * omega ^ 4 = c0 * omega ^ 3 * (1 + omega + omega ^ 2) := by ring
      rw [h_alg, h1]
      linear_combination c0 * h2
    have hsum_3 : ∑ k : Fin 3, c k * omega ^ (3 * (k : ℕ)) = 0 := by
      have hpow : ∀ k : Fin 3, omega ^ (3 * (k : ℕ)) = 1 := by
        intro k
        rw [pow_mul, omega_cube, one_pow]
      simp [hpow, hsum_0]
    have hcα3 : ∑ k : Fin 3, c k * α ^ 3 = 0 := by
      rw [← Finset.sum_mul, hsum_0, zero_mul]
    have hc1 : ∑ k : Fin 3, c k * (α ^ 2 * (omega ^ (k : ℕ) * β)) = 1 := by
      have hfactor : ∑ k : Fin 3, c k * (α ^ 2 * (omega ^ (k : ℕ) * β)) =
          (∑ k : Fin 3, c k * omega ^ (k : ℕ)) * (α ^ 2 * β) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hfactor, hsum_1]
      have hα2 : α ^ 2 = ((2 / 3 : ℝ) : ℂ) := by
        dsimp only [α]
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      have h3c : 3 * c0 * (α ^ 2 * β) = (((Real.sqrt 3 * Real.sqrt (1 / 3)) : ℝ) : ℂ) := by
        rw [hα2]
        simp only [c0, β]
        push_cast
        ring
      have hsqrt_prod : Real.sqrt 3 * Real.sqrt (1 / 3) = 1 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      rw [h3c, hsqrt_prod]
      norm_num
    have hc2 : ∑ k : Fin 3, c k * (α * (omega ^ (k : ℕ) * β) ^ 2) = 0 := by
      have hfactor : ∑ k : Fin 3, c k * (α * (omega ^ (k : ℕ) * β) ^ 2) =
          (∑ k : Fin 3, c k * omega ^ (2 * (k : ℕ))) * (α * β ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) 2]
        ring
      rw [hfactor, hsum_2, zero_mul]
    have hc3 : ∑ k : Fin 3, c k * (omega ^ (k : ℕ) * β) ^ 3 = 0 := by
      have hfactor : ∑ k : Fin 3, c k * (omega ^ (k : ℕ) * β) ^ 3 =
          (∑ k : Fin 3, c k * omega ^ (3 * (k : ℕ))) * β ^ 3 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) 3]
        ring
      rw [hfactor, hsum_3, zero_mul]
    rw [hcα3, hc1, hc2, hc3]
    simp only [zero_smul, one_smul, zero_add, add_zero]
    rfl
  apply csInf_le
  · refine ⟨0, fun s hs => ?_⟩
    rcases hs with ⟨m, c', x', y', z', _, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact ⟨3, c, x, x, x, fun j => ⟨hx_norm j, hx_norm j, hx_norm j⟩, hw_eq, hc_sum.symm⟩

private lemma injNorm_wState_le : injNorm wState ≤ 2 / Real.sqrt 3 := by
  have hpt : ∀ u v z : H, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖z‖ ≤ 1 →
      ‖innerT wState ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z)‖ ≤ 2 / Real.sqrt 3 := by
    intro u v z hu hv hz
    have hinner : innerT wState ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z) =
        u 0 * v 0 * z 1 + u 0 * v 1 * z 0 + u 1 * v 0 * z 0 := by
      simp only [innerT, Fin.sum_univ_two, toCoord3_wState, toCoord3_tmul]
      norm_num
    set a := ‖u 0‖
    set b := ‖u 1‖
    set c := ‖v 0‖
    set d := ‖v 1‖
    set e := ‖z 0‖
    set f := ‖z 1‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have hd : 0 ≤ d := norm_nonneg _
    have he : 0 ≤ e := norm_nonneg _
    have hf : 0 ≤ f := norm_nonneg _
    have hab : a ^ 2 + b ^ 2 ≤ 1 := norm_le_one_coords u hu
    have hcd : c ^ 2 + d ^ 2 ≤ 1 := norm_le_one_coords v hv
    have hef : e ^ 2 + f ^ 2 ≤ 1 := norm_le_one_coords z hz
    have hnorm_le : ‖innerT wState ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z)‖ ≤ a * (c * f + d * e) + b * (c * e) := by
      rw [hinner]
      have h1 := norm_add_le (u 0 * v 0 * z 1 + u 0 * v 1 * z 0) (u 1 * v 0 * z 0)
      have h2 := norm_add_le (u 0 * v 0 * z 1) (u 0 * v 1 * z 0)
      simp only [norm_mul] at h1 h2
      linarith
    have hcs : (a * (c * f + d * e) + b * (c * e)) ^ 2 ≤ (c * f + d * e) ^ 2 + (c * e) ^ 2 := by
      have h1 : (a * (c * f + d * e) + b * (c * e)) ^ 2 ≤
          (a ^ 2 + b ^ 2) * ((c * f + d * e) ^ 2 + (c * e) ^ 2) := by
        nlinarith [sq_nonneg (a * (c * e) - b * (c * f + d * e))]
      have h2 : (a ^ 2 + b ^ 2) * ((c * f + d * e) ^ 2 + (c * e) ^ 2) ≤
          1 * ((c * f + d * e) ^ 2 + (c * e) ^ 2) :=
        mul_le_mul_of_nonneg_right hab (by positivity)
      linarith
    have hce : c * e ≤ 1 - d * f := by
      nlinarith [sq_nonneg (c - e), sq_nonneg (d - f)]
    have h_alg : (c * f + d * e) ^ 2 + (c * e) ^ 2 =
        (c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2) + 2 * (c * e) * (d * f) - (d * f) ^ 2 := by ring
    have hprod : (c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2) ≤ 1 := by
      have h1 : (c ^ 2 + d ^ 2) * (e ^ 2 + f ^ 2) ≤ 1 * (e ^ 2 + f ^ 2) :=
        mul_le_mul_of_nonneg_right hcd (by positivity)
      linarith
    have hdf_nn : 0 ≤ d * f := mul_nonneg hd hf
    have h_quad : 2 * (c * e) * (d * f) - (d * f) ^ 2 ≤ 1 / 3 := by
      have h1 : 2 * (c * e) * (d * f) ≤ 2 * (1 - d * f) * (d * f) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hce (by norm_num)) hdf_nn
      nlinarith [sq_nonneg (d * f - 1 / 3)]
    have hsq_43 : ‖innerT wState ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z)‖ ^ 2 ≤ 4 / 3 := by
      have h1 : ‖innerT wState ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z)‖ ^ 2 ≤
          (a * (c * f + d * e) + b * (c * e)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (innerT wState ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z))]) hnorm_le
      linarith
    have h_target_sq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (innerT wState ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z)),
      show (0 : ℝ) ≤ 2 / Real.sqrt 3 from by positivity]
  apply csSup_le
  · refine ⟨‖innerT wState ((0 ⊗ₜ[ℂ] 0) ⊗ₜ[ℂ] 0)‖, 0, 0, 0, by simp, by simp, by simp, rfl⟩
  · rintro s ⟨u, v, z, hu, hv, hz, rfl⟩
    exact hpt u v z hu hv hz

end OMA.P_mo_264804

theorem OMA.solution : type_of% @OMA.S_mo_264804.main := by
  refine ⟨OMA.P_mo_264804.wState, ?_⟩
  rintro ⟨N, hN, lam, e, f, g, _, _, hproj, hhilb, hinj⟩
  set M : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i => ‖lam i‖)
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hM_le : M ≤ 2 / Real.sqrt 3 := by
    rw [← hinj]
    exact OMA.P_mo_264804.injNorm_wState_le
  have hsum_le : ∑ i, ‖lam i‖ ≤ 3 * Real.sqrt 3 / 2 := by
    rw [← hproj]
    exact OMA.P_mo_264804.projNorm_wState_le
  have hsq_sum : ∑ i, ‖lam i‖ ^ 2 = 3 := by
    have h1 : Real.sqrt (∑ i, ‖lam i‖ ^ 2) = Real.sqrt 3 := by
      rw [← hhilb, OMA.P_mo_264804.hilbNorm_wState]
    have hnn : 0 ≤ ∑ i, ‖lam i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := congrArg (fun x => x ^ 2) h1
    rw [Real.sq_sqrt hnn, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hi_le_M : ∀ i : Fin N, ‖lam i‖ ≤ M := fun i =>
    Finset.le_sup' (fun j => ‖lam j‖) (Finset.mem_univ i)
  have h_sum_sq_le : ∑ i, ‖lam i‖ ^ 2 ≤ M * ∑ i, ‖lam i‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ‖lam i‖ ^ 2 = ‖lam i‖ * ‖lam i‖ := sq _
    rw [h1, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hi_le_M i) (norm_nonneg _)
  have h_prod_le : M * ∑ i, ‖lam i‖ ≤ 3 := by
    have h1 : M * ∑ i, ‖lam i‖ ≤ (2 / Real.sqrt 3) * (3 * Real.sqrt 3 / 2) :=
      mul_le_mul hM_le hsum_le (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    have h2 : (2 / Real.sqrt 3) * (3 * Real.sqrt 3 / 2) = 3 := by
      field_simp [hsqrt3_pos.ne']
    linarith
  have h_eq1 : M * ∑ i, ‖lam i‖ = 3 := le_antisymm h_prod_le (hsq_sum ▸ h_sum_sq_le)
  have h_sum_pos : 0 < ∑ i, ‖lam i‖ := by
    by_contra hle
    push Not at hle
    have h0 : ∑ i, ‖lam i‖ = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [h0, mul_zero] at h_eq1
    norm_num at h_eq1
  have hM_eq : M = 2 / Real.sqrt 3 := by
    by_contra hne
    have hlt : M < 2 / Real.sqrt 3 := lt_of_le_of_ne hM_le hne
    have h1 : M * ∑ i, ‖lam i‖ < (2 / Real.sqrt 3) * ∑ i, ‖lam i‖ :=
      mul_lt_mul_of_pos_right hlt h_sum_pos
    have h2 : (2 / Real.sqrt 3) * ∑ i, ‖lam i‖ ≤ (2 / Real.sqrt 3) * (3 * Real.sqrt 3 / 2) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have h3 : (2 / Real.sqrt 3) * (3 * Real.sqrt 3 / 2) = 3 := by
      field_simp [hsqrt3_pos.ne']
    linarith
  have h_diff_zero : ∑ i, ‖lam i‖ * (M - ‖lam i‖) = 0 := by
    have h1 : ∑ i, ‖lam i‖ * (M - ‖lam i‖) = M * ∑ i, ‖lam i‖ - ∑ i, ‖lam i‖ ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
      ring
    linarith
  have h_each : ∀ i : Fin N, ‖lam i‖ = 0 ∨ ‖lam i‖ = 2 / Real.sqrt 3 := by
    intro i
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hi_le_M j))).mp h_diff_zero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hmem with h0 | hsub
    · exact Or.inl h0
    · right
      rw [← hM_eq]
      linarith
  let Snz : Finset (Fin N) := Finset.univ.filter (fun i => ‖lam i‖ ≠ 0)
  have hsq_eq : ∑ i, ‖lam i‖ ^ 2 = (Snz.card : ℝ) * (4 / 3) := by
    have h_split : ∑ i, ‖lam i‖ ^ 2 = ∑ i ∈ Snz, ‖lam i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [h_split]
    have h_term : ∀ i ∈ Snz, ‖lam i‖ ^ 2 = (4 / 3 : ℝ) := by
      intro i hi
      simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases h_each i with h0 | hval
      · exact absurd h0 hi
      · rw [hval, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    rw [Finset.sum_congr rfl h_term, Finset.sum_const, nsmul_eq_mul]
  have hnat_eq : 9 = 4 * Snz.card := by
    have h1 : (9 : ℝ) = 4 * (Snz.card : ℝ) := by linarith
    exact_mod_cast h1
  omega
