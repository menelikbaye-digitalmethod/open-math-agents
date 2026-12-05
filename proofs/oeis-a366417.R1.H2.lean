import OMAReductions.R_oeis_a366417_R1
import Mathlib

-- Step oeis-a366417.R1.H2: hypothesis H2 of reduction oeis-a366417.R1
-- Credit: @illya-naumov

/-! Multiplicativity of A006571 (weight-2 newform on Gamma0 11) via dim S_2(Gamma0 11) = 1 and Hecke operators. -/

section CharacterAndEta

open UpperHalfPlane hiding I
open ModularGroup Complex Function
open scoped ModularForm MatrixGroups Real

private def phi3Raw (a b c d : ZMod 3) : ZMod 3 :=
  if c = 0 then a * b else c * (a + d)

private def phi4Raw (a b c d : ZMod 4) : ZMod 4 :=
  if c = 0 ∨ c = 2 then 1 + 3 * a + c + a * b else c * (1 + a + d)

private lemma phi3Raw_mul_T :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 →
      phi3Raw a (a + b) c (c + d) = phi3Raw a b c d + 1 := by
  decide

private lemma phi3Raw_mul_S :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 →
      phi3Raw b (-a) d (-c) = phi3Raw a b c d := by
  decide

private lemma phi3Raw_conj :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 →
      phi3Raw a (-b) (-c) d + phi3Raw a b c d = 0 := by
  decide

private lemma phi4Raw_mul_T :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      phi4Raw a (a + b) c (c + d) = phi4Raw a b c d + 1 := by
  decide

private lemma phi4Raw_mul_S :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      phi4Raw b (-a) d (-c) = phi4Raw a b c d + 1 := by
  decide

private lemma phi4Raw_conj :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      phi4Raw a (-b) (-c) d + phi4Raw a b c d = 0 := by
  decide

private def phi3 (γ : SL(2, ℤ)) : ZMod 3 :=
  phi3Raw (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

private def phi4 (γ : SL(2, ℤ)) : ZMod 4 :=
  phi4Raw (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

private lemma sl2_det_zmod3 (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod 3) * (γ 1 1 : ZMod 3) - (γ 0 1 : ZMod 3) * (γ 1 0 : ZMod 3) = 1 := by
  have h : γ.1.det = 1 := γ.prop
  rw [Matrix.det_fin_two] at h
  have hc := congr_arg (Int.cast : ℤ → ZMod 3) h
  simpa using hc

private lemma sl2_det_zmod4 (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod 4) * (γ 1 1 : ZMod 4) - (γ 0 1 : ZMod 4) * (γ 1 0 : ZMod 4) = 1 := by
  have h : γ.1.det = 1 := γ.prop
  rw [Matrix.det_fin_two] at h
  have hc := congr_arg (Int.cast : ℤ → ZMod 4) h
  simpa using hc

private lemma phi3_one : phi3 1 = 0 := by
  simp [phi3, phi3Raw]

private lemma phi3_T : phi3 T = 1 := by
  simp [phi3, phi3Raw, T]

private lemma phi3_S : phi3 S = 0 := by
  simp [phi3, phi3Raw, S]

private lemma phi4_one : phi4 1 = 0 := by
  simp [phi4, phi4Raw]
  decide

private lemma phi4_T : phi4 T = 1 := by
  simp [phi4, phi4Raw, T]
  decide

private lemma phi4_S : phi4 S = 1 := by
  simp [phi4, phi4Raw, S]
  decide

private lemma mul_T_entries (A : SL(2, ℤ)) :
    (A * T) 0 0 = A 0 0 ∧ (A * T) 0 1 = A 0 0 + A 0 1 ∧
      (A * T) 1 0 = A 1 0 ∧ (A * T) 1 1 = A 1 0 + A 1 1 := by
  change (A.1 * T.1) 0 0 = A 0 0 ∧ (A.1 * T.1) 0 1 = A 0 0 + A 0 1 ∧
      (A.1 * T.1) 1 0 = A 1 0 ∧ (A.1 * T.1) 1 1 = A 1 0 + A 1 1
  simp only [T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma mul_S_entries (A : SL(2, ℤ)) :
    (A * S) 0 0 = A 0 1 ∧ (A * S) 0 1 = -A 0 0 ∧
      (A * S) 1 0 = A 1 1 ∧ (A * S) 1 1 = -A 1 0 := by
  change (A.1 * S.1) 0 0 = A 0 1 ∧ (A.1 * S.1) 0 1 = -A 0 0 ∧
      (A.1 * S.1) 1 0 = A 1 1 ∧ (A.1 * S.1) 1 1 = -A 1 0
  simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma phi3_mul (A B : SL(2, ℤ)) : phi3 (A * B) = phi3 A + phi3 B := by
  revert A
  have hB : B ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hB using Subgroup.closure_induction with
  | mem x hx =>
    intro A
    rcases hx with rfl | rfl
    · obtain ⟨h00, h01, h10, h11⟩ := mul_S_entries A
      have heq : phi3 (A * S) = phi3Raw (A 0 1 : ZMod 3) (-(A 0 0 : ZMod 3))
          (A 1 1 : ZMod 3) (-(A 1 0 : ZMod 3)) := by
        simp [phi3, h00, h01, h10, h11]
      rw [heq, phi3Raw_mul_S _ _ _ _ (sl2_det_zmod3 A), phi3_S, add_zero]
      rfl
    · obtain ⟨h00, h01, h10, h11⟩ := mul_T_entries A
      have heq : phi3 (A * T) = phi3Raw (A 0 0 : ZMod 3) ((A 0 0 : ZMod 3) + (A 0 1 : ZMod 3))
          (A 1 0 : ZMod 3) ((A 1 0 : ZMod 3) + (A 1 1 : ZMod 3)) := by
        simp [phi3, h00, h01, h10, h11]
      rw [heq, phi3Raw_mul_T _ _ _ _ (sl2_det_zmod3 A), phi3_T]
      rfl
  | one =>
    intro A
    rw [mul_one, phi3_one, add_zero]
  | mul x y _ _ ihx ihy =>
    intro A
    rw [← mul_assoc, ihy (A * x), ihx A, add_assoc]
    have hxy := ihy x
    rw [hxy]
  | inv x _ ihx =>
    intro A
    have h1 := ihx (A * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx x⁻¹
    rw [inv_mul_cancel, phi3_one] at h2
    have hinv : phi3 x⁻¹ = -phi3 x := eq_neg_of_add_eq_zero_left h2.symm
    rw [hinv, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h1.symm

private lemma phi4_mul (A B : SL(2, ℤ)) : phi4 (A * B) = phi4 A + phi4 B := by
  revert A
  have hB : B ∈ Subgroup.closure ({S, T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hB using Subgroup.closure_induction with
  | mem x hx =>
    intro A
    rcases hx with rfl | rfl
    · obtain ⟨h00, h01, h10, h11⟩ := mul_S_entries A
      have heq : phi4 (A * S) = phi4Raw (A 0 1 : ZMod 4) (-(A 0 0 : ZMod 4))
          (A 1 1 : ZMod 4) (-(A 1 0 : ZMod 4)) := by
        simp [phi4, h00, h01, h10, h11]
      rw [heq, phi4Raw_mul_S _ _ _ _ (sl2_det_zmod4 A), phi4_S]
      rfl
    · obtain ⟨h00, h01, h10, h11⟩ := mul_T_entries A
      have heq : phi4 (A * T) = phi4Raw (A 0 0 : ZMod 4) ((A 0 0 : ZMod 4) + (A 0 1 : ZMod 4))
          (A 1 0 : ZMod 4) ((A 1 0 : ZMod 4) + (A 1 1 : ZMod 4)) := by
        simp [phi4, h00, h01, h10, h11]
      rw [heq, phi4Raw_mul_T _ _ _ _ (sl2_det_zmod4 A), phi4_T]
      rfl
  | one =>
    intro A
    rw [mul_one, phi4_one, add_zero]
  | mul x y _ _ ihx ihy =>
    intro A
    rw [← mul_assoc, ihy (A * x), ihx A, add_assoc]
    have hxy := ihy x
    rw [hxy]
  | inv x _ ihx =>
    intro A
    have h1 := ihx (A * x⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := ihx x⁻¹
    rw [inv_mul_cancel, phi4_one] at h2
    have hinv : phi4 x⁻¹ = -phi4 x := eq_neg_of_add_eq_zero_left h2.symm
    rw [hinv, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h1.symm

private def phi12 (γ : SL(2, ℤ)) : ZMod 12 :=
  9 * ((phi4 γ).val : ZMod 12) + 4 * ((phi3 γ).val : ZMod 12)

private lemma zmod4_crt_add :
    ∀ x y : ZMod 4, 9 * (((x + y).val : ZMod 12)) =
      9 * (x.val : ZMod 12) + 9 * (y.val : ZMod 12) := by
  decide

private lemma zmod3_crt_add :
    ∀ x y : ZMod 3, 4 * (((x + y).val : ZMod 12)) =
      4 * (x.val : ZMod 12) + 4 * (y.val : ZMod 12) := by
  decide

private lemma zmod4_crt_conj :
    ∀ x y : ZMod 4, x + y = 0 →
      9 * (x.val : ZMod 12) + 9 * (y.val : ZMod 12) = 0 := by
  decide

private lemma zmod3_crt_conj :
    ∀ x y : ZMod 3, x + y = 0 →
      4 * (x.val : ZMod 12) + 4 * (y.val : ZMod 12) = 0 := by
  decide

private lemma phi12_mul (A B : SL(2, ℤ)) : phi12 (A * B) = phi12 A + phi12 B := by
  simp only [phi12, phi4_mul, phi3_mul, zmod4_crt_add, zmod3_crt_add]
  ring

private lemma phi12_one : phi12 1 = 0 := by
  simp [phi12, phi4_one, phi3_one]

private lemma phi12_T : phi12 T = 1 := by
  simp [phi12, phi4_T, phi3_T]
  decide

private lemma phi12_S : phi12 S = 9 := by
  simp [phi12, phi4_S, phi3_S]
  decide

private noncomputable def zeta12 : ℂ :=
  Complex.exp (Real.pi * Complex.I / 6)

private lemma zeta12_pow_12 : zeta12 ^ 12 = 1 := by
  rw [zeta12, ← Complex.exp_nat_mul]
  have heq : ((12 : ℕ) : ℂ) * (Real.pi * Complex.I / 6) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_two_pi_mul_I]

private lemma zeta12_pow_9 : zeta12 ^ 9 = -Complex.I := by
  rw [zeta12, ← Complex.exp_nat_mul]
  have heq : ((9 : ℕ) : ℂ) * (Real.pi * Complex.I / 6) =
      Real.pi * Complex.I + Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private lemma zeta12_pow_zmod12_add (a b : ZMod 12) :
    zeta12 ^ (a + b).val = zeta12 ^ a.val * zeta12 ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have hd : a.val + b.val = 12 * ((a.val + b.val) / 12) + (a.val + b.val) % 12 :=
    (Nat.div_add_mod (a.val + b.val) 12).symm
  conv_rhs => rw [hd, pow_add, pow_mul, zeta12_pow_12, one_pow, one_mul]

private noncomputable def etaChar (γ : SL(2, ℤ)) : ℂ :=
  zeta12 ^ (phi12 γ).val

private lemma etaChar_mul (A B : SL(2, ℤ)) : etaChar (A * B) = etaChar A * etaChar B := by
  simp only [etaChar, phi12_mul, zeta12_pow_zmod12_add]

private lemma etaChar_one : etaChar 1 = 1 := by
  simp [etaChar, phi12_one]

private lemma etaChar_T : etaChar T = zeta12 := by
  rw [etaChar, phi12_T, show (1 : ZMod 12).val = 1 from rfl, pow_one]

private lemma etaChar_S : etaChar S = -Complex.I := by
  rw [etaChar, phi12_S, show (9 : ZMod 12).val = 9 from rfl, zeta12_pow_9]

private lemma etaChar_ne_zero (γ : SL(2, ℤ)) : etaChar γ ≠ 0 := by
  simp [etaChar, zeta12, Complex.exp_ne_zero]

private noncomputable def etaSq (τ : ℍ) : ℂ :=
  ModularForm.eta τ ^ 2

private lemma csqrt_sq {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ^ 2 = z := by
  rw [_root_.sqrt_eq_exp hz, ← Complex.exp_nat_mul]
  have heq : ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
  rw [heq, Complex.exp_log hz]

private lemma etaSq_slash_T :
    etaSq ∣[(1 : ℤ)] T = etaChar T • etaSq := by
  ext τ
  rw [ModularForm.SL_slash_def, Pi.smul_apply, smul_eq_mul, etaChar_T]
  have hsm : (T : SL(2, ℤ)) • τ = (1 : ℝ) +ᵥ τ := modular_T_smul τ
  have hd : denom (T : SL(2, ℤ)) τ = 1 := by
    rw [ModularGroup.denom_apply]
    simp [T]
  change etaSq ((T : SL(2, ℤ)) • τ) * denom (T : SL(2, ℤ)) τ ^ (-1 : ℤ) =
    zeta12 * etaSq τ
  rw [hsm, hd, one_zpow, mul_one]
  change ModularForm.eta (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ 2 = zeta12 * ModularForm.eta τ ^ 2
  have hcoe : (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    simp [UpperHalfPlane.coe_vadd]
    ring
  rw [hcoe, ModularForm.eta, ModularForm.eta, mul_pow, mul_pow]
  have hq24 : Function.Periodic.qParam 24 ((τ : ℂ) + 1) ^ 2 =
      zeta12 * Function.Periodic.qParam 24 τ ^ 2 := by
    simp only [Function.Periodic.qParam, zeta12, ← Complex.exp_nat_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hprod : (∏' n : ℕ, (1 - ModularForm.eta_q n ((τ : ℂ) + 1))) =
      ∏' n : ℕ, (1 - ModularForm.eta_q n τ) := by
    refine tprod_congr fun n => ?_
    simp only [ModularForm.eta_q, Function.Periodic.qParam]
    have hexp : cexp (2 * π * I * ((τ : ℂ) + 1) / ↑(1 : ℝ)) =
        cexp (2 * π * I * (τ : ℂ) / ↑(1 : ℝ)) := by
      have he : 2 * π * I * ((τ : ℂ) + 1) / ↑(1 : ℝ) =
          2 * π * I * (τ : ℂ) / ↑(1 : ℝ) + 2 * π * I := by simp; ring
      rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  rw [hq24, hprod]
  ring

private lemma etaSq_slash_S :
    etaSq ∣[(1 : ℤ)] S = etaChar S • etaSq := by
  ext τ
  rw [ModularForm.SL_slash_def, Pi.smul_apply, smul_eq_mul, etaChar_S]
  change etaSq ((S : SL(2, ℤ)) • τ) * denom (S : SL(2, ℤ)) τ ^ (-1 : ℤ) =
    (-I) * etaSq τ
  rw [UpperHalfPlane.modular_S_smul, ModularGroup.denom_S]
  simp only [etaSq, inv_neg]
  have he : ModularForm.eta (-(τ : ℂ)⁻¹) =
      (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by
    simpa [neg_div] using ModularForm.eta_comp_eq_csqrt_I_inv τ.2
  rw [he, mul_pow, mul_pow, inv_pow, csqrt_sq Complex.I_ne_zero, csqrt_sq (UpperHalfPlane.ne_zero τ)]
  rw [zpow_neg_one, inv_I]
  field_simp [UpperHalfPlane.ne_zero τ]

private lemma smul_slash_SL (k : ℤ) (g : SL(2, ℤ)) (f : ℍ → ℂ) (c : ℂ) :
    (c • f) ∣[k] g = c • (f ∣[k] g) := by
  change (c • f) ∣[k] (g : GL (Fin 2) ℝ) = c • (f ∣[k] (g : GL (Fin 2) ℝ))
  rw [ModularForm.smul_slash]
  have hpos : (0 : ℝ) < (g : GL (Fin 2) ℝ).det.val := by simp
  rw [UpperHalfPlane.σ, if_pos hpos]
  rfl

private lemma etaChar_inv (γ : SL(2, ℤ)) : etaChar γ⁻¹ = (etaChar γ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← etaChar_mul, inv_mul_cancel, etaChar_one]

private lemma etaSq_slash_SL2Z (γ : SL(2, ℤ)) :
    etaSq ∣[(1 : ℤ)] γ = etaChar γ • etaSq := by
  let H : Subgroup SL(2, ℤ) := {
    carrier := { g | etaSq ∣[(1 : ℤ)] g = etaChar g • etaSq }
    one_mem' := by simp [etaChar_one]
    mul_mem' := by
      intro a b ha hb
      change etaSq ∣[(1 : ℤ)] (a * b) = etaChar (a * b) • etaSq
      rw [SlashAction.slash_mul, ha, smul_slash_SL, hb, smul_smul, etaChar_mul]
    inv_mem' := by
      intro a ha
      change etaSq ∣[(1 : ℤ)] a⁻¹ = etaChar a⁻¹ • etaSq
      have h1 : etaSq = (etaChar a • etaSq) ∣[(1 : ℤ)] a⁻¹ := by
        rw [← ha, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
      rw [smul_slash_SL] at h1
      have h2 := congr_arg (fun f : ℍ → ℂ => (etaChar a)⁻¹ • f) h1
      rw [smul_smul, inv_mul_cancel₀ (etaChar_ne_zero a), one_smul, ← etaChar_inv] at h2
      exact h2.symm
  }
  have hgen : H = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact etaSq_slash_S
    · exact etaSq_slash_T
  have hmem : γ ∈ H := by rw [hgen]; trivial
  exact hmem

end CharacterAndEta

section Level11CuspForm

open UpperHalfPlane hiding I
open ModularGroup Complex Function CongruenceSubgroup
open scoped ModularForm MatrixGroups Real Topology Manifold Pointwise

private abbrev Γ11 : Subgroup (GL (Fin 2) ℝ) :=
  (Gamma0 11 : Subgroup SL(2, ℤ))

private lemma h1_mem_strictPeriods_Γ11 : (1 : ℝ) ∈ Γ11.strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

private def scale11 (τ : ℍ) : ℍ :=
  ⟨11 * (τ : ℂ), by simp [τ.im_pos]⟩

@[simp]
private lemma coe_scale11 (τ : ℍ) : (scale11 τ : ℂ) = 11 * (τ : ℂ) := rfl

private noncomputable def f11Fun (τ : ℍ) : ℂ :=
  etaSq τ * etaSq (scale11 τ)

private lemma gamma0_11_etaChar_cancel (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 11) :
    ∃ γ' : SL(2, ℤ),
      (∀ τ : ℍ, scale11 (γ • τ) = γ' • scale11 τ) ∧
      (∀ τ : ℍ, denom γ τ = denom γ' (scale11 τ)) ∧
      etaChar γ * etaChar γ' = 1 := by
  have hdvd11 : (11 : ℤ) ∣ γ 1 0 := by
    have hz : ((γ 1 0 : ℤ) : ZMod 11) = 0 := Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 11).mp (by simpa using hz)
  set c : ℤ := γ 1 0 / 11
  have hc : 11 * c = γ 1 0 := Int.mul_ediv_cancel' hdvd11
  let M' : Matrix (Fin 2) (Fin 2) ℤ := !![γ 0 0, 11 * γ 0 1; c, γ 1 1]
  have hdet : M'.det = 1 := by
    have h := γ.prop
    rw [Matrix.det_fin_two] at h ⊢
    dsimp [M']
    calc γ 0 0 * γ 1 1 - 11 * γ 0 1 * c
        = γ 0 0 * γ 1 1 - γ 0 1 * (11 * c) := by ring
      _ = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by rw [hc]
      _ = 1 := h
  let γ' : SL(2, ℤ) := ⟨M', hdet⟩
  have h00 : γ' 0 0 = γ 0 0 := rfl
  have h01 : γ' 0 1 = 11 * γ 0 1 := rfl
  have h10 : γ' 1 0 = c := rfl
  have h11 : γ' 1 1 = γ 1 1 := rfl
  have hpos1 : (0 : ℝ) < (γ : GL (Fin 2) ℝ).det.val := by simp
  have hpos2 : (0 : ℝ) < (γ' : GL (Fin 2) ℝ).det.val := by simp
  refine ⟨γ', ?_, ?_, ?_⟩
  · intro τ
    apply UpperHalfPlane.ext
    rw [coe_scale11, UpperHalfPlane.coe_specialLinearGroup_apply,
      UpperHalfPlane.coe_specialLinearGroup_apply, coe_scale11, h00, h01, h10, h11]
    have halg : ∀ n : ℤ, ((algebraMap ℤ ℝ n : ℝ) : ℂ) = (n : ℂ) := fun n => by simp
    simp_rw [halg]
    have hd : ((11 * c : ℤ) : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
      have h := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) τ
      rw [ModularGroup.denom_apply, ← hc] at h
      exact_mod_cast h
    have hd' : (c : ℂ) * (11 * (τ : ℂ)) + (γ 1 1 : ℂ) ≠ 0 := by
      convert hd using 1; push_cast; ring
    rw [← hc]
    push_cast
    field_simp [hd, hd']
  · intro τ
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_scale11, h10, h11]
    have hcz : (11 : ℂ) * (c : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hc
    linear_combination -(τ : ℂ) * hcz
  · have h3_11 : ((11 : ℤ) : ZMod 3) = -1 := by decide
    have h4_11 : ((11 : ℤ) : ZMod 4) = -1 := by decide
    have h3_01 : (γ' 0 1 : ZMod 3) = -(γ 0 1 : ZMod 3) := by
      rw [h01, Int.cast_mul, h3_11]; ring
    have h3_10 : (γ' 1 0 : ZMod 3) = -(γ 1 0 : ZMod 3) := by
      have h3c := congr_arg (Int.cast : ℤ → ZMod 3) hc
      rw [Int.cast_mul, h3_11] at h3c
      rw [h10, ← h3c]; ring
    have h4_01 : (γ' 0 1 : ZMod 4) = -(γ 0 1 : ZMod 4) := by
      rw [h01, Int.cast_mul, h4_11]; ring
    have h4_10 : (γ' 1 0 : ZMod 4) = -(γ 1 0 : ZMod 4) := by
      have h4c := congr_arg (Int.cast : ℤ → ZMod 4) hc
      rw [Int.cast_mul, h4_11] at h4c
      rw [h10, ← h4c]; ring
    have hp3 : phi3 γ' + phi3 γ = 0 := by
      dsimp [phi3]
      rw [h00, h01, h10, h11, Int.cast_mul, h3_11]
      rw [show (c : ZMod 3) = -(γ 1 0 : ZMod 3) from by simpa [h10] using h3_10]
      rw [neg_one_mul]
      exact phi3Raw_conj _ _ _ _ (sl2_det_zmod3 γ)
    have hp4 : phi4 γ' + phi4 γ = 0 := by
      dsimp [phi4]
      rw [h00, h01, h10, h11, Int.cast_mul, h4_11]
      rw [show (c : ZMod 4) = -(γ 1 0 : ZMod 4) from by simpa [h10] using h4_10]
      rw [neg_one_mul]
      exact phi4Raw_conj _ _ _ _ (sl2_det_zmod4 γ)
    have hp12 : phi12 γ + phi12 γ' = 0 := by
      dsimp [phi12]
      have hz4 := zmod4_crt_conj (phi4 γ') (phi4 γ) hp4
      have hz3 := zmod3_crt_conj (phi3 γ') (phi3 γ) hp3
      linear_combination hz4 + hz3
    rw [etaChar, etaChar, ← zeta12_pow_zmod12_add, hp12, ZMod.val_zero, pow_zero]

private lemma f11Fun_slash_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 11) :
    f11Fun ∣[(2 : ℤ)] γ = f11Fun := by
  obtain ⟨γ', hscale, hden, hchar⟩ := gamma0_11_etaChar_cancel γ hγ
  ext τ
  rw [ModularForm.SL_slash_def]
  change f11Fun (γ • τ) * denom γ τ ^ (-2 : ℤ) = f11Fun τ
  have h1 : etaSq (γ • τ) * denom γ τ ^ (-1 : ℤ) = etaChar γ * etaSq τ := by
    have h := congrFun (etaSq_slash_SL2Z γ) τ
    simpa [ModularForm.SL_slash_def, Pi.smul_apply, smul_eq_mul] using h
  have h2 : etaSq (γ' • scale11 τ) * denom γ' (scale11 τ) ^ (-1 : ℤ) =
      etaChar γ' * etaSq (scale11 τ) := by
    have h := congrFun (etaSq_slash_SL2Z γ') (scale11 τ)
    simpa [ModularForm.SL_slash_def, Pi.smul_apply, smul_eq_mul] using h
  have hd : denom γ τ ^ (-2 : ℤ) = denom γ τ ^ (-1 : ℤ) * denom γ τ ^ (-1 : ℤ) := by
    rw [← zpow_add₀ (UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) τ)]
    norm_num
  calc f11Fun (γ • τ) * denom γ τ ^ (-2 : ℤ)
      = (etaSq (γ • τ) * denom γ τ ^ (-1 : ℤ)) *
          (etaSq (scale11 (γ • τ)) * denom γ τ ^ (-1 : ℤ)) := by
          dsimp [f11Fun]; rw [hd]; ring
    _ = (etaChar γ * etaSq τ) * (etaChar γ' * etaSq (scale11 τ)) := by
          rw [h1, hscale, hden, h2]
    _ = (etaChar γ * etaChar γ') * f11Fun τ := by
          dsimp [f11Fun]; ring
    _ = f11Fun τ := by rw [hchar, one_mul]

private lemma f11Fun_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f11Fun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ (fun z : ℂ => ModularForm.eta z ^ 2) upperHalfPlaneSet :=
    fun z hz => ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 2).differentiableWithinAt
  have h11 : DifferentiableOn ℂ (fun z : ℂ => ModularForm.eta (11 * z) ^ 2) upperHalfPlaneSet := by
    intro z hz
    have hz11 : 11 * z ∈ upperHalfPlaneSet := by
      change 0 < (11 * z).im
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
      exact mul_pos (by norm_num) hz
    have hc : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta (11 * w) ^ 2) z :=
      ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz11).comp z
        (differentiableAt_id.const_mul 11)).pow 2
    exact hc.differentiableWithinAt
  refine (h1.mul h11).congr ?_
  intro z hz
  simp [f11Fun, etaSq, scale11, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private def D11Q : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![11, 0; 0, 1] (by norm_num)

private noncomputable def D11 : GL (Fin 2) ℝ :=
  D11Q.map (Rat.castHom ℝ)

private lemma det_D11 : D11.det.val = 11 := by
  simp [D11, D11Q, Matrix.det_fin_two]

private lemma D11_smul (τ : ℍ) : D11 • τ = scale11 τ := by
  apply UpperHalfPlane.ext
  have hpos : (0 : ℝ) < D11.det.val := by rw [det_D11]; norm_num
  rw [UpperHalfPlane.coe_smul_of_det_pos hpos, coe_scale11, UpperHalfPlane.num, UpperHalfPlane.denom]
  simp [D11, D11Q]

private lemma denom_D11 (τ : ℍ) : denom D11 τ = 1 := by
  simp [UpperHalfPlane.denom, D11, D11Q]

private lemma zero_at_infty_of_pow_12 {F : ℍ → ℂ}
    (h12 : UpperHalfPlane.IsZeroAtImInfty (fun τ => F τ ^ 12)) :
    UpperHalfPlane.IsZeroAtImInfty F := by
  rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero] at h12 ⊢
  rw [Metric.tendsto_nhds] at h12 ⊢
  intro ε hε
  refine (h12 (ε ^ 12) (pow_pos hε 12)).mono fun τ hτ => ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_pow] at hτ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hge
  push Not at hge
  linarith [pow_le_pow_left₀ hε.le hge 12]

private lemma f11Fun_zero_at_cusps (g : SL(2, ℤ)) :
    UpperHalfPlane.IsZeroAtImInfty (f11Fun ∣[(2 : ℤ)] g) := by
  let Δ := CuspForm.discriminant
  let Δ11 := CuspForm.translate Δ D11
  have harith : (ConjAct.toConjAct D11⁻¹ • 𝒮ℒ).IsArithmetic := by
    have hinv : D11⁻¹ = (D11Q⁻¹).map (Rat.castHom ℝ) := (map_inv (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) D11Q).symm
    rw [hinv]
    exact Subgroup.IsArithmetic.conj 𝒮ℒ D11Q⁻¹
  have hΔ : UpperHalfPlane.IsZeroAtImInfty ((Δ : ℍ → ℂ) ∣[(12 : ℤ)] g) :=
    CuspFormClass.zero_at_infty_slash Δ g
  have hΔ11 : UpperHalfPlane.IsZeroAtImInfty ((Δ11 : ℍ → ℂ) ∣[(12 : ℤ)] g) :=
    CuspFormClass.zero_at_infty_slash Δ11 g
  have hmul : UpperHalfPlane.IsZeroAtImInfty
      (fun τ => (11 : ℂ) ^ (-11 : ℤ) * (((Δ : ℍ → ℂ) ∣[(12 : ℤ)] g) τ *
        ((Δ11 : ℍ → ℂ) ∣[(12 : ℤ)] g) τ)) := by
    have h0 : (11 : ℂ) ^ (-11 : ℤ) * (0 * 0) = 0 := by simp
    change Filter.Tendsto _ atImInfty (𝓝 0)
    rw [← h0]
    exact tendsto_const_nhds.mul (hΔ.mul hΔ11)
  refine zero_at_infty_of_pow_12 ?_
  have hpow_eq : (fun τ => ((f11Fun ∣[(2 : ℤ)] g) τ) ^ 12) =
      (fun τ => (11 : ℂ) ^ (-11 : ℤ) * (((Δ : ℍ → ℂ) ∣[(12 : ℤ)] g) τ *
        ((Δ11 : ℍ → ℂ) ∣[(12 : ℤ)] g) τ)) := by
    ext τ
    have h1 : (f11Fun ∣[(2 : ℤ)] g) τ =
        f11Fun (g • τ) * denom (g : GL (Fin 2) ℝ) τ ^ (-2 : ℤ) := by
      rw [ModularForm.SL_slash_def]
    have h2 : ((Δ : ℍ → ℂ) ∣[(12 : ℤ)] g) τ =
        Δ (g • τ) * denom (g : GL (Fin 2) ℝ) τ ^ (-12 : ℤ) := by
      rw [ModularForm.SL_slash_def]
    have h3 : ((Δ11 : ℍ → ℂ) ∣[(12 : ℤ)] g) τ =
        Δ11 (g • τ) * denom (g : GL (Fin 2) ℝ) τ ^ (-12 : ℤ) := by
      rw [ModularForm.SL_slash_def]
    rw [h1, h2, h3]
    have hf11τ : ∀ ξ : ℍ, f11Fun ξ ^ 12 = Δ ξ * Δ (scale11 ξ) := by
      intro ξ
      change (etaSq ξ * etaSq (scale11 ξ)) ^ 12 =
        ModularForm.discriminant ξ * ModularForm.discriminant (scale11 ξ)
      dsimp [etaSq, ModularForm.discriminant]
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have hΔ11_val : ∀ ξ : ℍ, Δ11 ξ = (11 : ℂ) ^ (11 : ℤ) * Δ (scale11 ξ) := by
      intro ξ
      change ((Δ : ℍ → ℂ) ∣[(12 : ℤ)] D11) ξ = _
      rw [ModularForm.slash_apply, D11_smul, denom_D11, one_zpow, mul_one, det_D11]
      have hpos : (0 : ℝ) < D11.det.val := by rw [det_D11]; norm_num
      have hσ : UpperHalfPlane.σ D11 (Δ (scale11 ξ)) = Δ (scale11 ξ) := by
        rw [UpperHalfPlane.σ, if_pos hpos]; rfl
      rw [hσ, abs_of_pos (by norm_num : (0 : ℝ) < 11)]
      norm_num
      ring
    rw [mul_pow, hf11τ (g • τ), hΔ11_val (g • τ)]
    have hpow24 : (denom (g : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)) ^ 12 =
        denom (g : GL (Fin 2) ℝ) τ ^ (-12 : ℤ) * denom (g : GL (Fin 2) ℝ) τ ^ (-12 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ)]
      norm_num
    rw [hpow24]
    have h11 : (11 : ℂ) ^ (-11 : ℤ) * (11 : ℂ) ^ (11 : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num : (11 : ℂ) ≠ 0)]
      norm_num
    rw [← one_mul (Δ (g • τ) * Δ (scale11 (g • τ)) *
          (denom (g : GL (Fin 2) ℝ) τ ^ (-12 : ℤ) * denom (g : GL (Fin 2) ℝ) τ ^ (-12 : ℤ))), ← h11]
    ring
  rw [hpow_eq]
  exact hmul

private noncomputable def f11 : CuspForm Γ11 2 where
  toFun := f11Fun
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact f11Fun_slash_Gamma0 hg
  holo' := f11Fun_holo
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
    obtain ⟨g, rfl⟩ := hc
    rw [OnePoint.IsZeroAt.smul_iff, OnePoint.isZeroAt_infty_iff]
    exact f11Fun_zero_at_cusps g

private lemma qExpansion_coeff_eq_zero_of_isBigO {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    (n : ℕ) (c : ℝ) (hc : 2 * Real.pi * n / h < c)
    (hO : f =O[UpperHalfPlane.atImInfty] fun τ : ℍ => Real.exp (-c * τ.im)) :
    (UpperHalfPlane.qExpansion h f).coeff n = 0 := by
  obtain ⟨C, hC⟩ := hO.bound
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hC
  obtain ⟨T0, hT0⟩ := hC
  have hbound : ∀ t : ℝ, max T0 1 ≤ t →
      ‖(UpperHalfPlane.qExpansion h f).coeff n‖ ≤ C * Real.exp (-(c - 2 * Real.pi * n / h) * t) := by
    intro t ht
    have ht0 : T0 ≤ t := le_trans (le_max_left _ _) ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    rw [UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral hh hfper hfhol hfbdd n htpos]
    rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have hint : ‖∫ u in (0 : ℝ)..h, 1 / Periodic.qParam h (u + t * Complex.I) ^ n *
          f ⟨u + t * Complex.I, by simpa using htpos⟩‖ ≤
        (C * Real.exp (-(c - 2 * Real.pi * n / h) * t)) * |h - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
      let τ : ℍ := ⟨u + t * Complex.I, by simpa using htpos⟩
      have hτim : τ.im = t := by simp [τ]
      have hqnorm : ‖Periodic.qParam h (u + t * Complex.I)‖ = Real.exp (-2 * Real.pi * t / h) := by
        simp only [Periodic.qParam, Complex.norm_exp]
        congr 1
        simp [mul_add, mul_assoc]
      have hfτ : ‖f τ‖ ≤ C * Real.exp (-c * t) := by
        have hτT0 : T0 ≤ τ.im := by rw [hτim]; exact ht0
        have hle := hT0 τ.im hτT0 τ rfl
        simpa [Real.norm_of_nonneg (Real.exp_pos _).le, hτim] using hle
      have hqinv : ‖1 / Periodic.qParam h (u + t * Complex.I) ^ n‖ =
          Real.exp (2 * Real.pi * n * t / h) := by
        rw [norm_div, norm_one, norm_pow, hqnorm, one_div, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1
        ring
      rw [norm_mul, hqinv]
      calc Real.exp (2 * Real.pi * n * t / h) * ‖f τ‖
          ≤ Real.exp (2 * Real.pi * n * t / h) * (C * Real.exp (-c * t)) :=
            mul_le_mul_of_nonneg_left hfτ (Real.exp_pos _).le
        _ = C * Real.exp (-(c - 2 * Real.pi * n / h) * t) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            ring
    have habsh : |h - 0| = h := by rw [sub_zero, abs_of_pos hh]
    calc 1 / h * ‖∫ u in (0 : ℝ)..h, 1 / Periodic.qParam h (u + t * Complex.I) ^ n *
          f ⟨u + t * Complex.I, by simpa using htpos⟩‖
        ≤ 1 / h * (C * Real.exp (-(c - 2 * Real.pi * n / h) * t) * |h - 0|) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C * Real.exp (-(c - 2 * Real.pi * n / h) * t) := by
          rw [habsh]; field_simp [hh.ne']
  have hlim : Filter.Tendsto (fun t : ℝ => C * Real.exp (-(c - 2 * Real.pi * n / h) * t))
      Filter.atTop (𝓝 0) := by
    have hpos : 0 < c - 2 * Real.pi * n / h := sub_pos.mpr hc
    have hneg : Filter.Tendsto (fun t : ℝ => -(c - 2 * Real.pi * n / h) * t)
        Filter.atTop Filter.atBot := by
      have := Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hpos) Filter.tendsto_id
      simpa using this
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(c - 2 * Real.pi * n / h) * t))
        Filter.atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hneg
    simpa using tendsto_const_nhds.mul hexp
  have hle0 : ‖(UpperHalfPlane.qExpansion h f).coeff n‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.eventually_atTop.mpr ⟨max T0 1, hbound⟩)
  exact norm_le_zero_iff.mp hle0

private lemma norm_prod_range_one_add_sub_one_le (a : ℕ → ℂ) (N : ℕ) :
    ‖(∏ k ∈ Finset.range N, (1 + a k)) - 1‖ ≤
      (∏ k ∈ Finset.range N, (1 + ‖a k‖)) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set P : ℂ := ∏ k ∈ Finset.range N, (1 + a k)
    set Q : ℝ := ∏ k ∈ Finset.range N, (1 + ‖a k‖)
    have hQ1 : 1 ≤ Q := by
      clear ih P
      change 1 ≤ ∏ k ∈ Finset.range N, (1 + ‖a k‖)
      induction N with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_range_succ]
        have hk1 : 1 ≤ 1 + ‖a k‖ := by linarith [norm_nonneg (a k)]
        nlinarith [ihk]
    have htri : ‖P * (1 + a N) - 1‖ = ‖(P - 1) * (1 + a N) + a N‖ := by congr 1; ring
    rw [htri]
    have hmul : ‖P - 1‖ * ‖1 + a N‖ ≤ (Q - 1) * (1 + ‖a N‖) := by
      have h1a : ‖1 + a N‖ ≤ 1 + ‖a N‖ := (norm_add_le (1 : ℂ) (a N)).trans (by simp)
      exact mul_le_mul ih h1a (norm_nonneg _) (sub_nonneg.mpr hQ1)
    calc ‖(P - 1) * (1 + a N) + a N‖
        ≤ ‖(P - 1) * (1 + a N)‖ + ‖a N‖ := norm_add_le _ _
      _ = ‖P - 1‖ * ‖1 + a N‖ + ‖a N‖ := by rw [norm_mul]
      _ ≤ (Q - 1) * (1 + ‖a N‖) + ‖a N‖ := add_le_add hmul le_rfl
      _ = Q * (1 + ‖a N‖) - 1 := by ring

private lemma norm_tprod_one_add_sub_one_le {a : ℕ → ℂ} (ha : Summable fun k => ‖a k‖) :
    ‖(∏' k : ℕ, (1 + a k)) - 1‖ ≤ Real.exp (∑' k : ℕ, ‖a k‖) - 1 := by
  have hm : Multipliable fun k : ℕ => 1 + a k := multipliable_one_add_of_summable ha
  have htend : Filter.Tendsto (fun N : ℕ => ‖(∏ k ∈ Finset.range N, (1 + a k)) - 1‖)
      Filter.atTop (𝓝 ‖(∏' k : ℕ, (1 + a k)) - 1‖) :=
    ((hm.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).norm)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
  refine (norm_prod_range_one_add_sub_one_le a N).trans ?_
  have hle1 : ∏ k ∈ Finset.range N, (1 + ‖a k‖) ≤
      ∏ k ∈ Finset.range N, Real.exp ‖a k‖ := by
    refine Finset.prod_le_prod (fun k _ => by positivity) (fun k _ => ?_)
    linarith [Real.add_one_le_exp ‖a k‖]
  have hle2 : ∏ k ∈ Finset.range N, Real.exp ‖a k‖ =
      Real.exp (∑ k ∈ Finset.range N, ‖a k‖) := by rw [Real.exp_sum]
  have hle3 : ∑ k ∈ Finset.range N, ‖a k‖ ≤ ∑' k : ℕ, ‖a k‖ :=
    ha.sum_le_tsum (Finset.range N) (fun k _ => norm_nonneg _)
  linarith [Real.exp_le_exp.mpr hle3]

private lemma real_exp_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    simpa [← Real.exp_add] using this
  have hexp12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexpx : Real.exp x ≤ 2 := (Real.exp_le_exp.mpr hx1).trans hexp12
  have hstep : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  have hmul2 : x * Real.exp x ≤ x * 2 := mul_le_mul_of_nonneg_left hexpx hx0
  linarith

private lemma f11Fun_eq_q_prod (τ : ℍ) :
    f11Fun τ = Periodic.qParam 1 τ *
      ((∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (n + 1)) ^ 2) *
        (∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (11 * (n + 1))) ^ 2)) := by
  have hqnorm : ‖Periodic.qParam 1 τ‖ < 1 := by
    simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hm1 : Multipliable fun n : ℕ => 1 - Periodic.qParam 1 τ ^ (n + 1) :=
    ModularForm.multipliable_one_sub_pow hqnorm
  have hq11norm : ‖Periodic.qParam 1 τ ^ 11‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hqnorm (by norm_num)
  have hm11 : Multipliable fun n : ℕ => 1 - Periodic.qParam 1 τ ^ (11 * (n + 1)) := by
    have h := ModularForm.multipliable_one_sub_pow hq11norm
    refine h.congr fun n => ?_
    rw [← pow_mul]
  have h11q : ∀ n : ℕ,
      ModularForm.eta_q n (11 * (τ : ℂ)) = Periodic.qParam 1 τ ^ (11 * (n + 1)) := by
    intro n
    simp only [ModularForm.eta_q, Periodic.qParam]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1q : ∀ n : ℕ, ModularForm.eta_q n (τ : ℂ) = Periodic.qParam 1 τ ^ (n + 1) := fun n => rfl
  have hfront : Periodic.qParam 24 (τ : ℂ) ^ 2 * Periodic.qParam 24 (11 * (τ : ℂ)) ^ 2 =
      Periodic.qParam 1 τ := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change etaSq τ * etaSq (scale11 τ) = _
  simp only [etaSq, ModularForm.eta, coe_scale11, mul_pow]
  simp_rw [h1q, h11q]
  have hp1 := hm1.tprod_pow 2
  have hp11 := hm11.tprod_pow 2
  calc Periodic.qParam 24 (τ : ℂ) ^ 2 * (∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (n + 1))) ^ 2 *
        (Periodic.qParam 24 (11 * (τ : ℂ)) ^ 2 *
          (∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (11 * (n + 1)))) ^ 2)
      = (Periodic.qParam 24 (τ : ℂ) ^ 2 * Periodic.qParam 24 (11 * (τ : ℂ)) ^ 2) *
          ((∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (n + 1))) ^ 2 *
            (∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (11 * (n + 1)))) ^ 2) := by ring
    _ = Periodic.qParam 1 τ * ((∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (n + 1)) ^ 2) *
          (∏' n : ℕ, (1 - Periodic.qParam 1 τ ^ (11 * (n + 1))) ^ 2)) := by
        rw [hfront, hp1, hp11]

private lemma A006571_zero : OMA.S_oeis_a366417.A006571 0 = 0 := by
  simp [OMA.S_oeis_a366417.A006571]

private lemma A006571_one : OMA.S_oeis_a366417.A006571 1 = 1 := by
  simp [OMA.S_oeis_a366417.A006571]

private lemma periodic_qParam_one (z : ℂ) : Periodic.qParam 1 (z + 1) = Periodic.qParam 1 z := by
  simp only [Periodic.qParam]
  have he : 2 * ↑Real.pi * Complex.I * (z + 1) / ↑(1 : ℝ) =
      2 * ↑Real.pi * Complex.I * z / ↑(1 : ℝ) + 2 * ↑Real.pi * Complex.I := by simp; ring
  rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma norm_qParam_one_eq (τ : ℍ) :
    ‖Periodic.qParam 1 τ‖ = Real.exp (-2 * Real.pi * τ.im) := by
  simp [Periodic.qParam, Complex.norm_exp]

private noncomputable def polyZ (m : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range m, ((1 - Polynomial.X ^ (k + 1)) ^ 2 *
    (1 - Polynomial.X ^ (11 * (k + 1))) ^ 2)

private noncomputable def polyC (m : ℕ) : Polynomial ℂ :=
  Polynomial.X * (polyZ m).map (Int.castRingHom ℂ)

private lemma coe_polyZ (m : ℕ) :
    ((polyZ m : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ k ∈ Finset.range m, ((1 - PowerSeries.X ^ (k + 1)) ^ 2 *
        (1 - PowerSeries.X ^ (11 * (k + 1))) ^ 2) := by
  let φ : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  change φ (polyZ m) = _
  dsimp [polyZ]
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, map_sub, map_one, φ,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private lemma polyC_coeff_eq {m : ℕ} (hm0 : m ≠ 0) :
    (polyC m).coeff m = (OMA.S_oeis_a366417.A006571 m : ℂ) := by
  have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)).symm
  have hcoeff_poly : (polyC m).coeff m = (((polyZ m).coeff (m - 1) : ℤ) : ℂ) := by
    have hstep : (polyC m).coeff ((m - 1) + 1) = (((polyZ m).coeff (m - 1) : ℤ) : ℂ) := by
      rw [polyC, Polynomial.coeff_X_mul, Polynomial.coeff_map]
      rfl
    rwa [← hm1] at hstep
  have hcoeff_ps : (polyZ m).coeff (m - 1) = OMA.S_oeis_a366417.A006571 m := by
    rw [OMA.S_oeis_a366417.A006571, if_neg hm0, ← Polynomial.coeff_coe (polyZ m) (m - 1),
      coe_polyZ m]
  rw [hcoeff_poly, hcoeff_ps]

private lemma finsetSum_periodic_comp_ofComplex (N : ℕ) (a : ℕ → ℂ) :
    Periodic ((fun τ : ℍ => ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 τ ^ j) ∘ ofComplex) 1 := by
  intro w
  dsimp only [Function.comp_apply]
  have heq : (w + (1 : ℂ)).im = w.im := by simp
  change (∑ j ∈ Finset.range N, a j * Periodic.qParam 1 (ofComplex (w + (1 : ℂ))) ^ j) =
    ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 (ofComplex w) ^ j
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℂ)).im := by simpa [heq] using hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw1, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    change ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 (w + 1) ^ j =
      ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 w ^ j
    rw [periodic_qParam_one w]
  · have hle : w.im ≤ 0 := le_of_not_gt hw
    have hle1 : (w + (1 : ℂ)).im ≤ 0 := by simpa [heq] using hle
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos hle1, UpperHalfPlane.ofComplex_apply_of_im_nonpos hle]

private lemma finsetSum_mdiff (N : ℕ) (a : ℕ → ℂ) :
    MDiff (fun τ : ℍ => ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 τ ^ j) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiff : Differentiable ℂ (fun z : ℂ => ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 z ^ j) := by
    fun_prop
  exact (hdiff.differentiableOn).congr fun z hz => by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma finsetSum_bdd_at_infty (N : ℕ) (a : ℕ → ℂ) :
    UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ => ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 τ ^ j) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨∑ j ∈ Finset.range N, ‖a j‖, 1, fun τ _ => ?_⟩
  have hqle : ‖Periodic.qParam 1 τ‖ ≤ 1 := by
    rw [norm_qParam_one_eq]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hqle)

private lemma monomial_qParam_periodic (k : ℕ) :
    Periodic ((fun τ : ℍ => Periodic.qParam 1 τ ^ k) ∘ ofComplex) 1 := by
  intro w
  dsimp only [Function.comp_apply]
  have heq : (w + (1 : ℂ)).im = w.im := by simp
  change Periodic.qParam 1 (ofComplex (w + (1 : ℂ))) ^ k =
    Periodic.qParam 1 (ofComplex w) ^ k
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℂ)).im := by simpa [heq] using hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw1, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    change Periodic.qParam 1 (w + 1) ^ k = Periodic.qParam 1 w ^ k
    rw [periodic_qParam_one w]
  · have hle : w.im ≤ 0 := le_of_not_gt hw
    have hle1 : (w + (1 : ℂ)).im ≤ 0 := by simpa [heq] using hle
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos hle1, UpperHalfPlane.ofComplex_apply_of_im_nonpos hle]

private lemma monomial_qParam_mdiff (k : ℕ) :
    MDiff (fun τ : ℍ => Periodic.qParam 1 τ ^ k) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiff : Differentiable ℂ (fun z : ℂ => Periodic.qParam 1 z ^ k) := by fun_prop
  exact (hdiff.differentiableOn).congr fun z hz => by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma monomial_qParam_bdd (k : ℕ) :
    UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ => Periodic.qParam 1 τ ^ k) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨1, 1, fun τ _ => ?_⟩
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  rw [norm_qParam_one_eq]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])

private lemma monomial_qExpansion_coeff (k m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (fun τ : ℍ => Periodic.qParam 1 τ ^ k)).coeff m =
      if m = k then 1 else 0 := by
  let φ : C(ℍ, ℂ) :=
    ⟨fun τ : ℍ => Periodic.qParam 1 τ ^ k, by
      have hc : Continuous fun τ : ℍ => Periodic.qParam 1 (τ : ℂ) := by
        simp only [Periodic.qParam]
        fun_prop
      exact hc.pow k⟩
  let c : ℕ → ℂ := fun j => if j = k then 1 else 0
  have hsum : ∀ τ : ℍ, HasSum (fun j => c j • Periodic.qParam 1 τ ^ j) (φ τ) := by
    intro τ
    have hpt : (fun j => c j • Periodic.qParam 1 τ ^ j) = fun j => if j = k then φ τ else 0 := by
      ext j
      by_cases hj : j = k
      · subst hj; simp [c, φ]
      · simp [c, hj]
    rw [hpt]
    exact hasSum_ite_eq k (φ τ)
  have hanal : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 φ) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one (monomial_qParam_periodic k)
      (monomial_qParam_mdiff k) (monomial_qParam_bdd k)
  exact (UpperHalfPlane.qExpansion_coeff_unique φ zero_lt_one hanal hsum m).symm

private lemma finsetSum_qExpansion_coeff (N : ℕ) (a : ℕ → ℂ) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (fun τ : ℍ => ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 τ ^ j)).coeff m =
      if m < N then a m else 0 := by
  induction N with
  | zero =>
    have hz : (fun τ : ℍ => ∑ j ∈ Finset.range 0, a j * Periodic.qParam 1 τ ^ j) = 0 := by
      ext τ; simp
    rw [hz, UpperHalfPlane.qExpansion_zero]
    simp
  | succ N ih =>
    have hsplit : (fun τ : ℍ => ∑ j ∈ Finset.range (N + 1), a j * Periodic.qParam 1 τ ^ j) =
        (fun τ : ℍ => ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 τ ^ j) +
          (a N • fun τ : ℍ => Periodic.qParam 1 τ ^ N) := by
      ext τ
      simp [Finset.sum_range_succ, smul_eq_mul]
    rw [hsplit]
    have hanal1 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
        (fun τ : ℍ => ∑ j ∈ Finset.range N, a j * Periodic.qParam 1 τ ^ j)) 0 :=
      UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one (finsetSum_periodic_comp_ofComplex N a)
        (finsetSum_mdiff N a) (finsetSum_bdd_at_infty N a)
    have hanal2 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
        (a N • fun τ : ℍ => Periodic.qParam 1 τ ^ N)) 0 := by
      have hm := UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one
        (monomial_qParam_periodic N) (monomial_qParam_mdiff N) (monomial_qParam_bdd N)
      rw [UpperHalfPlane.cuspFunction_smul hm.continuousAt]
      exact hm.const_smul
    rw [UpperHalfPlane.qExpansion_add hanal1 hanal2, UpperHalfPlane.qExpansion_smul
      (UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one
        (monomial_qParam_periodic N) (monomial_qParam_mdiff N) (monomial_qParam_bdd N))]
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, ih, monomial_qExpansion_coeff]
    by_cases hlt : m < N
    · have hne : m ≠ N := hlt.ne
      have hlt1 : m < N + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hne, hlt1]
    · by_cases heq : m = N
      · subst heq; simp
      · have hlt1 : ¬ m < N + 1 := by omega
        simp [hlt, heq, hlt1]

private lemma tail_term_bound {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ ‖u‖) :
    ‖(1 - u) ^ 2 * (1 - v) ^ 2 - 1‖ ≤ 16 * ‖u‖ := by
  have hv1 : ‖v‖ ≤ 1 := hv.trans hu
  have hid : (1 - u) ^ 2 * (1 - v) ^ 2 - 1 =
      u * (u - 2) * (1 - v) ^ 2 + v * (v - 2) := by ring
  rw [hid]
  have hb1 : ‖1 - v‖ ≤ 2 := (norm_sub_le 1 v).trans (by linarith [(norm_one : ‖(1 : ℂ)‖ = 1)])
  have hb2 : ‖u - 2‖ ≤ 3 := (norm_sub_le u 2).trans (by norm_num; linarith)
  have hb3 : ‖v - 2‖ ≤ 3 := (norm_sub_le v 2).trans (by norm_num; linarith)
  calc ‖u * (u - 2) * (1 - v) ^ 2 + v * (v - 2)‖
      ≤ ‖u‖ * ‖u - 2‖ * ‖1 - v‖ ^ 2 + ‖v‖ * ‖v - 2‖ := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, norm_pow]
        exact le_rfl
    _ ≤ ‖u‖ * 3 * 2 ^ 2 + ‖u‖ * 3 := by gcongr
    _ ≤ 16 * ‖u‖ := by linarith [norm_nonneg u]

private lemma tprod_eq_prod_mul_tprod_nat_add (u : ℕ → ℂ) (m : ℕ) (hu : Multipliable u)
    (hshift : Multipliable fun k => u (m + k)) :
    ∏' n : ℕ, u n = (∏ k ∈ Finset.range m, u k) * ∏' k : ℕ, u (m + k) := by
  have h1 : Filter.Tendsto (fun N : ℕ => ∏ i ∈ Finset.range (m + N), u i)
      Filter.atTop (𝓝 (∏' n : ℕ, u n)) := by
    have hcomp := hu.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat m)
    refine hcomp.congr fun N => ?_
    simp [Nat.add_comm]
  have h2 : Filter.Tendsto (fun N : ℕ => (∏ k ∈ Finset.range m, u k) * ∏ k ∈ Finset.range N, u (m + k))
      Filter.atTop (𝓝 ((∏ k ∈ Finset.range m, u k) * ∏' k : ℕ, u (m + k))) :=
    tendsto_const_nhds.mul hshift.hasProd.tendsto_prod_nat
  have heq : (fun N : ℕ => ∏ i ∈ Finset.range (m + N), u i) =
      fun N : ℕ => (∏ k ∈ Finset.range m, u k) * ∏ k ∈ Finset.range N, u (m + k) := by
    ext N
    exact Finset.prod_range_add u m N
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma q_prod_split (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    (∏' n : ℕ, (1 - q ^ (n + 1)) ^ 2) * (∏' n : ℕ, (1 - q ^ (11 * (n + 1))) ^ 2) =
      (∏ k ∈ Finset.range m, ((1 - q ^ (k + 1)) ^ 2 * (1 - q ^ (11 * (k + 1))) ^ 2)) *
        ∏' k : ℕ, ((1 - q ^ (m + k + 1)) ^ 2 * (1 - q ^ (11 * (m + k + 1))) ^ 2) := by
  have hm1 : Multipliable fun n : ℕ => (1 - q ^ (n + 1)) ^ 2 :=
    (ModularForm.multipliable_one_sub_pow hq).pow 2
  have hq11 : ‖q ^ 11‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hm11 : Multipliable fun n : ℕ => (1 - q ^ (11 * (n + 1))) ^ 2 := by
    have hbase := (ModularForm.multipliable_one_sub_pow hq11).pow 2
    refine hbase.congr fun n => ?_
    rw [← pow_mul]
  let u : ℕ → ℂ := fun n => (1 - q ^ (n + 1)) ^ 2 * (1 - q ^ (11 * (n + 1))) ^ 2
  have hmu : Multipliable u := hm1.mul hm11
  have hshift : Multipliable fun k : ℕ => u (m + k) := by
    have hgeom : Summable fun k : ℕ => (16 * ‖q‖ ^ (m + 1)) * ‖q‖ ^ k :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
    have hnsum : Summable fun k : ℕ => ‖u (m + k) - 1‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
      have hu1 : ‖q ^ (m + k + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
      have hvle : ‖q ^ (11 * (m + k + 1))‖ ≤ ‖q ^ (m + k + 1)‖ := by
        rw [norm_pow, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_left _ (by norm_num))
      calc ‖u (m + k) - 1‖ ≤ 16 * ‖q‖ ^ (m + k + 1) := by
            simpa [u, norm_pow, add_assoc] using tail_term_bound hu1 hvle
        _ = (16 * ‖q‖ ^ (m + 1)) * ‖q‖ ^ k := by rw [pow_add, pow_add]; ring
    have hm := multipliable_one_add_of_summable hnsum
    refine hm.congr fun k => ?_
    ring
  rw [← hm1.tprod_mul hm11]
  exact tprod_eq_prod_mul_tprod_nat_add u m hmu hshift

private lemma f11_qExpansion_coeff (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 f11).coeff m = (OMA.S_oeis_a366417.A006571 m : ℂ) := by
  by_cases hm0 : m = 0
  · subst hm0
    rw [CuspFormClass.qExpansion_coeff_zero f11 zero_lt_one h1_mem_strictPeriods_Γ11, A006571_zero]
    simp
  let PC : Polynomial ℂ := polyC m
  let φ : ℍ → ℂ := fun τ => ∑ j ∈ Finset.range (PC.natDegree + 1), PC.coeff j * Periodic.qParam 1 τ ^ j
  have hφ_eval : ∀ τ : ℍ, φ τ = PC.eval (Periodic.qParam 1 τ) := by
    intro τ
    dsimp [φ]
    rw [Polynomial.eval_eq_sum_range]
  have hφ_per : Periodic (φ ∘ ofComplex) 1 := finsetSum_periodic_comp_ofComplex _ _
  have hφ_hol : MDiff φ := finsetSum_mdiff _ _
  have hφ_bdd : UpperHalfPlane.IsBoundedAtImInfty φ := finsetSum_bdd_at_infty _ _
  have hφ_coeff : (UpperHalfPlane.qExpansion 1 φ).coeff m = PC.coeff m := by
    rw [finsetSum_qExpansion_coeff]
    by_cases hlt : m < PC.natDegree + 1
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hdiff_O : (fun τ : ℍ => (f11 : ℍ → ℂ) τ - φ τ) =O[UpperHalfPlane.atImInfty]
      fun τ : ℍ => Real.exp (-2 * Real.pi * ((m : ℝ) + 1) * τ.im) := by
    let B : ℝ := 16 / (1 - (1 / 4 : ℝ))
    have hB0 : 0 ≤ B := by norm_num [B]
    have hnorm_sum_tail : ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
        (∑' k : ℕ, ‖((1 - q ^ (m + k + 1)) ^ 2 * (1 - q ^ (11 * (m + k + 1))) ^ 2) - 1‖) ≤
          B * ‖q‖ ^ (m + 1) := by
      intro q hq
      have hq1 : ‖q‖ < 1 := lt_of_le_of_lt hq (by norm_num)
      have hterm : ∀ k : ℕ,
          ‖((1 - q ^ (m + k + 1)) ^ 2 * (1 - q ^ (11 * (m + k + 1))) ^ 2) - 1‖ ≤
            16 * ‖q‖ ^ (m + k + 1) := by
        intro k
        have hu1 : ‖q ^ (m + k + 1)‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq1.le
        have hvle : ‖q ^ (11 * (m + k + 1))‖ ≤ ‖q ^ (m + k + 1)‖ := by
          rw [norm_pow, norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg _) hq1.le (Nat.le_mul_of_pos_left _ (by norm_num))
        simpa [norm_pow] using tail_term_bound hu1 hvle
      have hgeom : Summable fun k : ℕ => 16 * ‖q‖ ^ (m + k + 1) := by
        have hg : Summable fun k : ℕ => ‖q‖ ^ k := summable_geometric_of_lt_one (norm_nonneg _) hq1
        have hs : (fun k : ℕ => 16 * ‖q‖ ^ (m + k + 1)) =
            fun k : ℕ => (16 * ‖q‖ ^ (m + 1)) * ‖q‖ ^ k := by
          ext k; rw [pow_add, pow_add]; ring
        rw [hs]
        exact hg.mul_left _
      have hts : Summable fun k : ℕ =>
          ‖((1 - q ^ (m + k + 1)) ^ 2 * (1 - q ^ (11 * (m + k + 1))) ^ 2) - 1‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
      refine (hts.tsum_le_tsum hterm hgeom).trans ?_
      have hs : (fun k : ℕ => 16 * ‖q‖ ^ (m + k + 1)) =
          fun k : ℕ => (16 * ‖q‖ ^ (m + 1)) * ‖q‖ ^ k := by
        ext k; rw [pow_add, pow_add]; ring
      rw [hs, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hq1]
      have hden : 1 - (1 / 4 : ℝ) ≤ 1 - ‖q‖ := by linarith
      have hdenpos : 0 < 1 - (1 / 4 : ℝ) := by norm_num
      have hinv : (1 - ‖q‖)⁻¹ ≤ (1 - (1 / 4 : ℝ))⁻¹ := inv_anti₀ hdenpos hden
      calc 16 * ‖q‖ ^ (m + 1) * (1 - ‖q‖)⁻¹
          ≤ 16 * ‖q‖ ^ (m + 1) * (1 - (1 / 4 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = B * ‖q‖ ^ (m + 1) := by simp [B, div_eq_mul_inv]; ring
    let δ : ℝ := min (1 / 4) (1 / (2 * B + 2))
    have hδpos : 0 < δ := by norm_num [δ, B]
    have htend : Filter.Tendsto (fun τ : ℍ => Periodic.qParam 1 (τ : ℂ))
        UpperHalfPlane.atImInfty (𝓝 0) :=
      UpperHalfPlane.qParam_tendsto_atImInfty one_pos
    have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, ‖Periodic.qParam 1 τ‖ < δ := by
      have hb := Metric.tendsto_nhds.mp htend δ hδpos
      refine hb.mono fun τ hτ => ?_
      simpa [Complex.dist_eq] using hτ
    let Mφ : ℝ := ∑ j ∈ Finset.range (PC.natDegree + 1), ‖PC.coeff j‖
    have hMφ0 : 0 ≤ Mφ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Asymptotics.isBigO_iff]
    refine ⟨Mφ * (2 * B), ?_⟩
    filter_upwards [hev] with τ hτδ
    let q : ℂ := Periodic.qParam 1 τ
    have hqleδ : ‖q‖ ≤ δ := hτδ.le
    have hq14 : ‖q‖ ≤ 1 / 4 := hqleδ.trans (min_le_left _ _)
    have hqlt1 : ‖q‖ < 1 := lt_of_le_of_lt hq14 (by norm_num)
    have hqleB : B * ‖q‖ ^ (m + 1) ≤ 1 / 2 := by
      have hpow1 : ‖q‖ ^ (m + 1) ≤ ‖q‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg _) hqlt1.le (by omega : 1 ≤ m + 1)
      have hqB : ‖q‖ ≤ 1 / (2 * B + 2) := hqleδ.trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left (hpow1.trans hqB) hB0
      have hBpos : 0 < 2 * B + 2 := by norm_num [B]
      calc B * ‖q‖ ^ (m + 1) ≤ B * (1 / (2 * B + 2)) := hmul
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ hBpos (by norm_num)]
            linarith
    let u : ℕ → ℂ := fun n => (1 - q ^ (n + 1)) ^ 2 * (1 - q ^ (11 * (n + 1))) ^ 2
    have hφ_eq : φ τ = q * ∏ k ∈ Finset.range m, u k := by
      rw [hφ_eval τ]
      dsimp [PC, polyC, polyZ]
      rw [Polynomial.eval_mul, Polynomial.eval_X, mul_eq_mul_left_iff]
      left
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [u, q]
    have hf11_eq : (f11 : ℍ → ℂ) τ = φ τ * ∏' k : ℕ, u (m + k) := by
      change f11Fun τ = _
      rw [f11Fun_eq_q_prod, q_prod_split q hqlt1 m, ← mul_assoc, ← hφ_eq]
    have hsub_eq : (f11 : ℍ → ℂ) τ - φ τ = φ τ * ((∏' k : ℕ, u (m + k)) - 1) := by
      rw [hf11_eq]; ring
    have ha_sum : Summable fun k : ℕ => ‖u (m + k) - 1‖ := by
      have hgeom : Summable fun k : ℕ => 16 * ‖q‖ ^ (m + k + 1) := by
        have hg : Summable fun k : ℕ => ‖q‖ ^ k := summable_geometric_of_lt_one (norm_nonneg _) hqlt1
        have hs : (fun k : ℕ => 16 * ‖q‖ ^ (m + k + 1)) =
            fun k : ℕ => (16 * ‖q‖ ^ (m + 1)) * ‖q‖ ^ k := by
          ext k; rw [pow_add, pow_add]; ring
        rw [hs]
        exact hg.mul_left _
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
      have hu1 : ‖q ^ (m + k + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqlt1.le
      have hvle : ‖q ^ (11 * (m + k + 1))‖ ≤ ‖q ^ (m + k + 1)‖ := by
        rw [norm_pow, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg _) hqlt1.le (Nat.le_mul_of_pos_left _ (by norm_num))
      simpa [u, norm_pow, add_assoc] using tail_term_bound hu1 hvle
    have htail_bound : ‖(∏' k : ℕ, u (m + k)) - 1‖ ≤ 2 * (B * ‖q‖ ^ (m + 1)) := by
      have h1 := norm_tprod_one_add_sub_one_le ha_sum
      have hu1 : (fun k : ℕ => 1 + (u (m + k) - 1)) = fun k : ℕ => u (m + k) := by
        ext k; ring
      rw [hu1] at h1
      have hsum_le : (∑' k : ℕ, ‖u (m + k) - 1‖) ≤ B * ‖q‖ ^ (m + 1) := by
        simpa only [u, add_assoc] using hnorm_sum_tail q hq14
      have hexp := real_exp_sub_one_le (tsum_nonneg fun _ => norm_nonneg _) (hsum_le.trans hqleB)
      linarith
    have hφ_bound : ‖φ τ‖ ≤ Mφ := by
      have hq1 : ‖q‖ ≤ 1 := hqlt1.le
      dsimp [φ, Mφ]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1)
    have hqpow : ‖q‖ ^ (m + 1) = Real.exp (-2 * Real.pi * ((m : ℝ) + 1) * τ.im) := by
      rw [norm_qParam_one_eq, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hqpow] at htail_bound
    rw [hsub_eq, norm_mul]
    have hrnonneg : 0 ≤ Real.exp (-2 * Real.pi * ((m : ℝ) + 1) * τ.im) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hrnonneg]
    calc ‖φ τ‖ * ‖(∏' k : ℕ, u (m + k)) - 1‖
        ≤ Mφ * (2 * (B * Real.exp (-2 * Real.pi * ((m : ℝ) + 1) * τ.im))) :=
          mul_le_mul hφ_bound htail_bound (norm_nonneg _) hMφ0
      _ = Mφ * (2 * B) * Real.exp (-2 * Real.pi * ((m : ℝ) + 1) * τ.im) := by ring
  have hzero : (UpperHalfPlane.qExpansion 1 (⇑f11 - φ)).coeff m = 0 := by
    have hf11_per : Periodic ((f11 : ℍ → ℂ) ∘ ofComplex) 1 :=
      SlashInvariantFormClass.periodic_comp_ofComplex f11 h1_mem_strictPeriods_Γ11
    have hsub_per : Periodic ((⇑f11 - φ) ∘ ofComplex) 1 := by
      intro z
      simp only [Function.comp_apply, Pi.sub_apply]
      rw [show (⇑f11 : ℍ → ℂ) (ofComplex (z + 1)) = (⇑f11 : ℍ → ℂ) (ofComplex z) from hf11_per z,
        show φ (ofComplex (z + 1)) = φ (ofComplex z) from hφ_per z]
    have hsub_hol : MDiff (⇑f11 - φ) := f11.holo'.sub hφ_hol
    have hsub_bdd : UpperHalfPlane.IsBoundedAtImInfty (⇑f11 - φ) :=
      (ModularFormClass.bdd_at_infty f11).sub hφ_bdd
    have hdiff_O' : (⇑f11 - φ) =O[UpperHalfPlane.atImInfty]
        fun τ : ℍ => Real.exp (-(2 * Real.pi * ((m : ℝ) + 1)) * τ.im) :=
      hdiff_O.congr (fun _ => rfl) (fun _ => by congr 1; ring)
    exact qExpansion_coeff_eq_zero_of_isBigO zero_lt_one hsub_per hsub_hol hsub_bdd m
      (2 * Real.pi * ((m : ℝ) + 1)) (by nlinarith [Real.pi_pos]) hdiff_O'
  have hsub_q : UpperHalfPlane.qExpansion 1 (⇑f11 - φ) =
      UpperHalfPlane.qExpansion 1 (f11 : ℍ → ℂ) - UpperHalfPlane.qExpansion 1 φ :=
    UpperHalfPlane.qExpansion_sub
      (ModularFormClass.analyticAt_cuspFunction_zero f11 zero_lt_one h1_mem_strictPeriods_Γ11)
      (UpperHalfPlane.analyticAt_cuspFunction_zero zero_lt_one hφ_per hφ_hol hφ_bdd)
  rw [hsub_q, map_sub, sub_eq_zero] at hzero
  rw [hzero, hφ_coeff]
  exact polyC_coeff_eq hm0

end Level11CuspForm

section DimensionOne

open UpperHalfPlane hiding I
open ModularGroup Complex Function CongruenceSubgroup
open scoped ModularForm MatrixGroups Real Topology Manifold Pointwise

private abbrev Q11 := 𝒮ℒ ⧸ (Γ11.subgroupOf 𝒮ℒ)

private lemma mapGL_real_injective :
    Function.Injective (Matrix.SpecialLinearGroup.mapGL ℝ : SL(2, ℤ) → GL (Fin 2) ℝ) := by
  intro a b hab
  ext i j
  have h := congr_arg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) i j) hab
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe] at h
  exact Int.cast_injective h

private lemma mapGL_mem_Gamma11_iff (γ : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ Γ11 ↔ γ ∈ Gamma0 11 := by
  change (∃ g ∈ Gamma0 11, Matrix.SpecialLinearGroup.mapGL ℝ g =
    Matrix.SpecialLinearGroup.mapGL ℝ γ) ↔ γ ∈ Gamma0 11
  constructor
  · rintro ⟨g, hg, heq⟩
    rwa [← mapGL_real_injective heq]
  · intro hγ
    exact ⟨γ, hγ, rfl⟩

private lemma S_inv_SL2Z : (S⁻¹ : SL(2, ℤ)) = ⟨!![0, 1; -1, 0], by decide⟩ := by
  apply inv_eq_of_mul_eq_one_left
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S] <;> decide

private def repSL : Option (ZMod 11) → SL(2, ℤ)
  | none => 1
  | some j => T ^ (j.val : ℤ) * S

private noncomputable def rep (i : Option (ZMod 11)) : 𝒮ℒ :=
  ⟨Matrix.SpecialLinearGroup.mapGL ℝ (repSL i), MonoidHom.mem_range.mpr ⟨repSL i, rfl⟩⟩

private lemma repSL_inv_mul_entries (a b : ℤ) :
    ((T ^ a * S)⁻¹ * (T ^ b * S)) 1 0 = a - b := by
  have hinv : (T ^ a * S)⁻¹ = S⁻¹ * T ^ (-a) := by
    rw [mul_inv_rev, zpow_neg]
  rw [hinv, mul_assoc]
  change ((S⁻¹ : SL(2, ℤ)).1 * ((T ^ (-a) : SL(2, ℤ)).1 * ((T ^ b : SL(2, ℤ)).1 * S.1))) 1 0 = a - b
  have hTz : ∀ k : ℤ, ((T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] := by
    intro k
    simpa using ModularGroup.coe_T_zpow k
  rw [S_inv_SL2Z, hTz (-a), hTz b]
  simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma zpow_T_mul_S_inv_mul_gamma_10 (b : ℤ) (γ : SL(2, ℤ)) :
    ((T ^ b * S)⁻¹ * γ) 1 0 = -γ 0 0 + b * γ 1 0 := by
  have hinv : (T ^ b * S)⁻¹ = S⁻¹ * T ^ (-b) := by
    rw [mul_inv_rev, zpow_neg]
  rw [hinv]
  change (((S⁻¹ : SL(2, ℤ)).1 * (T ^ (-b) : SL(2, ℤ)).1) * γ.1) 1 0 = -γ 0 0 + b * γ 1 0
  have hTz : ((T ^ (-b) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -b; 0, 1] := by
    simpa using ModularGroup.coe_T_zpow (-b)
  rw [S_inv_SL2Z, hTz]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma rep_eq_iff (i₁ i₂ : Option (ZMod 11)) :
    (⟦rep i₁⟧ : Q11) = ⟦rep i₂⟧ ↔ (repSL i₁)⁻¹ * repSL i₂ ∈ Gamma0 11 := by
  rw [Quotient.eq, QuotientGroup.leftRel_apply]
  change ((rep i₁).1⁻¹ * (rep i₂).1) ∈ Γ11 ↔ _
  have heq : (rep i₁).1⁻¹ * (rep i₂).1 =
      Matrix.SpecialLinearGroup.mapGL ℝ ((repSL i₁)⁻¹ * repSL i₂) := by
    simp [rep, map_mul, map_inv]
  rw [heq, mapGL_mem_Gamma11_iff]

private noncomputable def cosetEquiv : Option (ZMod 11) ≃ Q11 :=
  Equiv.ofBijective (fun i => ⟦rep i⟧) (by
    constructor
    · intro i₁ i₂ h
      rw [rep_eq_iff] at h
      cases i₁ with
      | none =>
        cases i₂ with
        | none => rfl
        | some j =>
          dsimp [repSL] at h
          rw [inv_one, one_mul, Gamma0_mem] at h
          have h1 : (T ^ (j.val : ℤ) * S) 1 0 = 1 := by
            change ((T ^ (j.val : ℤ) : SL(2, ℤ)).1 * S.1) 1 0 = 1
            have hTz : ((T ^ (j.val : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
                !![1, (j.val : ℤ); 0, 1] := by simpa using ModularGroup.coe_T_zpow (j.val : ℤ)
            rw [hTz]
            simp [S]
          rw [h1] at h
          exact absurd h (by decide)
      | some i =>
        cases i₂ with
        | none =>
          dsimp [repSL] at h
          rw [mul_one, Gamma0_mem] at h
          have h1 : ((T ^ (i.val : ℤ) * S)⁻¹) 1 0 = -1 := by
            have hinv : (T ^ (i.val : ℤ) * S)⁻¹ = S⁻¹ * T ^ (-(i.val : ℤ)) := by
              rw [mul_inv_rev, zpow_neg]
            rw [hinv]
            change ((S⁻¹ : SL(2, ℤ)).1 * (T ^ (-(i.val : ℤ)) : SL(2, ℤ)).1) 1 0 = -1
            have hTz : ((T ^ (-(i.val : ℤ)) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
                !![1, -(i.val : ℤ); 0, 1] := by
              simpa using ModularGroup.coe_T_zpow (-(i.val : ℤ))
            rw [S_inv_SL2Z, hTz]
            simp
          rw [h1] at h
          exact absurd h (by decide)
        | some j =>
          dsimp [repSL] at h
          rw [Gamma0_mem, repSL_inv_mul_entries] at h
          push_cast at h
          simp only [ZMod.natCast_zmod_val, sub_eq_zero] at h
          congr 1
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        obtain ⟨γ, hγ⟩ := x.prop
        by_cases hc : (γ 1 0 : ZMod 11) = 0
        · refine ⟨none, ?_⟩
          rw [Quotient.eq, QuotientGroup.leftRel_apply]
          change ((rep none).1⁻¹ * x.1) ∈ Γ11
          rw [show (rep none).1 = 1 from by simp [rep, repSL], inv_one, one_mul, ← hγ,
            mapGL_mem_Gamma11_iff, Gamma0_mem]
          exact hc
        · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
          let j : ZMod 11 := (γ 0 0 : ZMod 11) * (γ 1 0 : ZMod 11)⁻¹
          refine ⟨some j, ?_⟩
          rw [Quotient.eq, QuotientGroup.leftRel_apply]
          change ((rep (some j)).1⁻¹ * x.1) ∈ Γ11
          have heq : (rep (some j)).1⁻¹ * x.1 =
              Matrix.SpecialLinearGroup.mapGL ℝ ((repSL (some j))⁻¹ * γ) := by
            rw [← hγ]
            simp [rep, map_mul, map_inv]
          have h10 : ((repSL (some j))⁻¹ * γ) 1 0 = -γ 0 0 + (j.val : ℤ) * γ 1 0 :=
            zpow_T_mul_S_inv_mul_gamma_10 (j.val : ℤ) γ
          rw [heq, mapGL_mem_Gamma11_iff, Gamma0_mem, h10]
          push_cast
          rw [ZMod.natCast_zmod_val]
          dsimp [j]
          rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, neg_add_cancel])

private lemma card_Q11 : Nat.card Q11 = 12 := by
  rw [Nat.card_congr cosetEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_option,
    ZMod.card 11]

private lemma cuspForm_isBigO_exp_neg_4pi (g : CuspForm Γ11 2)
    (hc1 : (UpperHalfPlane.qExpansion 1 g).coeff 1 = 0) :
    (g : ℍ → ℂ) =O[UpperHalfPlane.atImInfty] fun τ : ℍ => Real.exp (-4 * Real.pi * τ.im) := by
  let c : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 g).coeff n
  have hc0 : c 0 = 0 := CuspFormClass.qExpansion_coeff_zero g zero_lt_one h1_mem_strictPeriods_Γ11
  let τ0 : ℍ := ⟨(1 / 2 : ℝ) * Complex.I, by simp⟩
  let q0 : ℂ := Periodic.qParam 1 τ0
  have hq0norm : ‖q0‖ = Real.exp (-Real.pi) := by
    dsimp [q0]
    rw [norm_qParam_one_eq]
    congr 1
    simp [τ0]
    ring
  have hq0pos : 0 < ‖q0‖ := by rw [hq0norm]; exact Real.exp_pos _
  have hs0 : HasSum (fun n : ℕ => c n * q0 ^ n) (g τ0) :=
    ModularForm.hasSum_qExpansion g zero_lt_one h1_mem_strictPeriods_Γ11 τ0
  have hzero0 : Filter.Tendsto (fun n : ℕ => c n * q0 ^ n) Filter.cofinite (𝓝 0) :=
    hs0.summable.tendsto_cofinite_zero
  have hzero_nat : Filter.Tendsto (fun n : ℕ => ‖c n * q0 ^ n‖) Filter.atTop (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop] at hzero0
    convert hzero0.norm
    simp
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hzero_nat 1 zero_lt_one)
  let M : ℝ := 1 + ∑ m ∈ Finset.range N0, ‖c m * q0 ^ m‖
  have hMpos : 0 ≤ M := by positivity
  have hM_bound : ∀ m : ℕ, ‖c m * q0 ^ m‖ ≤ M := by
    intro m
    by_cases hm : m < N0
    · have hmem : m ∈ Finset.range N0 := Finset.mem_range.mpr hm
      have hle := Finset.single_le_sum (f := fun k => ‖c k * q0 ^ k‖)
        (fun _ _ => norm_nonneg _) hmem
      linarith
    · have hge : N0 ≤ m := by omega
      have hlt := hN0 m hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N0, ‖c k * q0 ^ k‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
  have hexppi : Real.exp (-Real.pi) ≤ 1 / 2 := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hepi : (2 : ℝ) ≤ Real.exp Real.pi := he1.trans (Real.exp_le_exp.mpr hpi)
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hepi
  let C : ℝ := 2 * (M * ‖q0‖⁻¹ ^ 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨1, fun b hb τ hτb => ?_⟩
  have hτ1 : 1 ≤ τ.im := by rw [hτb]; exact hb
  let q : ℂ := Periodic.qParam 1 τ
  have hqnorm : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := norm_qParam_one_eq τ
  have hqdiv : ‖q‖ / ‖q0‖ ≤ 1 / 2 := by
    rw [hqnorm, hq0norm, ← Real.exp_sub]
    have hle : -2 * Real.pi * τ.im - -Real.pi ≤ -Real.pi := by nlinarith [Real.pi_pos]
    exact (Real.exp_le_exp.mpr hle).trans hexppi
  have hst : HasSum (fun n : ℕ => c n * q ^ n) (g τ) :=
    ModularForm.hasSum_qExpansion g zero_lt_one h1_mem_strictPeriods_Γ11 τ
  have hst2 : HasSum (fun n : ℕ => c (n + 2) * q ^ (n + 2)) (g τ) := by
    have hsum2 : (∑ i ∈ Finset.range 2, c i * q ^ i) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hc0' : c 0 = 0 := hc0
      have hc1' : c 1 = 0 := hc1
      simp [hc0', hc1']
    have hst' := (hasSum_nat_add_iff' (f := fun n => c n * q ^ n) 2).mpr hst
    rwa [hsum2, sub_zero] at hst'
  have hfact : g τ = q ^ 2 * ∑' n : ℕ, c (n + 2) * q ^ n := by
    have heq : (fun n : ℕ => c (n + 2) * q ^ (n + 2)) =
        fun n : ℕ => q ^ 2 * (c (n + 2) * q ^ n) := by
      ext n; rw [pow_add]; ring
    rw [← hst2.tsum_eq, heq, tsum_mul_left]
  have hterm : ∀ n : ℕ, ‖c (n + 2) * q ^ n‖ ≤ (M * ‖q0‖⁻¹ ^ 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    have h0ne : ‖q0‖ ≠ 0 := hq0pos.ne'
    have hdiv_pow : (‖q‖ / ‖q0‖) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) hqdiv n
    calc ‖c (n + 2) * q ^ n‖
        = ‖c (n + 2)‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]
      _ = (‖c (n + 2)‖ * ‖q0‖ ^ (n + 2)) * ‖q0‖⁻¹ ^ 2 * (‖q‖ / ‖q0‖) ^ n := by
          rw [div_pow, pow_add]
          field_simp [h0ne]
      _ = ‖c (n + 2) * q0 ^ (n + 2)‖ * ‖q0‖⁻¹ ^ 2 * (‖q‖ / ‖q0‖) ^ n := by
          rw [norm_mul, norm_pow]
      _ ≤ M * ‖q0‖⁻¹ ^ 2 * (1 / 2 : ℝ) ^ n := by gcongr; exact hM_bound (n + 2)
  have hgsum : Summable fun n : ℕ => (M * ‖q0‖⁻¹ ^ 2) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_two).mul_left _
  have hnsum : Summable fun n : ℕ => ‖c (n + 2) * q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgsum
  have htsum_bound : ‖∑' n : ℕ, c (n + 2) * q ^ n‖ ≤ C := by
    refine (norm_tsum_le_tsum_norm hnsum).trans ?_
    refine (hnsum.tsum_le_tsum hterm hgsum).trans ?_
    rw [tsum_mul_left, tsum_geometric_two]
    dsimp [C]
    linarith
  have hq2 : ‖q ^ 2‖ = Real.exp (-4 * Real.pi * τ.im) := by
    rw [norm_pow, hqnorm, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hfact, norm_mul, hq2, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-4 * Real.pi * τ.im) * ‖∑' n : ℕ, c (n + 2) * q ^ n‖
      ≤ Real.exp (-4 * Real.pi * τ.im) * C :=
        mul_le_mul_of_nonneg_left htsum_bound (Real.exp_pos _).le
    _ = C * Real.exp (-4 * Real.pi * τ.im) := mul_comm _ _

private lemma mapGL_apply (R : Type*) [CommRing R] (g : SL(2, ℤ)) (r s : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL R g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) r s =
      (g r s : R) := by
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]

private noncomputable def SQ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ S

private lemma SQ_map_real :
    SQ.map (Rat.castHom ℝ) = Matrix.SpecialLinearGroup.mapGL ℝ S := by
  ext i j
  change ((SQ : Matrix (Fin 2) (Fin 2) ℚ) i j : ℝ) =
    ((Matrix.SpecialLinearGroup.mapGL ℝ S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
  simp [SQ, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]

private lemma mem_strictPeriods_conj_S :
    (11 : ℝ) ∈ (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ S) • Γ11).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_smul_pointwise_iff_exists]
  have hconj_elem : (S⁻¹ * T ^ (11 : ℤ) * S) ∈ Gamma0 11 := by
    rw [Gamma0_mem]
    have hTz : ((T ^ (11 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 11; 0, 1] := by simpa using ModularGroup.coe_T_zpow 11
    change (((S⁻¹ : SL(2, ℤ)).1 * (T ^ (11 : ℤ) : SL(2, ℤ)).1 * S.1) 1 0 : ZMod 11) = 0
    rw [S_inv_SL2Z, hTz]
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    decide
  refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ (S⁻¹ * T ^ (11 : ℤ) * S),
    (mapGL_mem_Gamma11_iff _).mpr hconj_elem, ?_⟩
  rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
  have heq : Matrix.SpecialLinearGroup.mapGL ℝ S *
      Matrix.SpecialLinearGroup.mapGL ℝ (S⁻¹ * T ^ (11 : ℤ) * S) *
      (Matrix.SpecialLinearGroup.mapGL ℝ S)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ (T ^ (11 : ℤ)) := by
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    group
  rw [heq]
  have hTz11 : ((T ^ (11 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 11; 0, 1] := by
    simpa using ModularGroup.coe_T_zpow 11
  ext i j
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    hTz11, Matrix.GeneralLinearGroup.upperRightHom, AddChar.coe_mk]
  fin_cases i <;> fin_cases j <;> simp

private lemma nontrivial_coset_isBigO (g : CuspForm Γ11 2) (j : ZMod 11) :
    SlashInvariantForm.quotientFunc g (cosetEquiv (some j)) =O[UpperHalfPlane.atImInfty]
      fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im / 11) := by
  let SinvR : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹
  let gS : CuspForm (ConjAct.toConjAct SinvR⁻¹ • Γ11) 2 := CuspForm.translate g SinvR
  have hconj_eq : ConjAct.toConjAct SinvR⁻¹ • Γ11 =
      ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ S) • Γ11 := by
    congr 2
    simp [SinvR]
  have harith : (ConjAct.toConjAct SinvR⁻¹ • Γ11).IsArithmetic := by
    have heq2 : ConjAct.toConjAct SinvR⁻¹ • Γ11 =
        ConjAct.toConjAct (SQ.map (Rat.castHom ℝ)) • Γ11 := by
      rw [hconj_eq, SQ_map_real]
    rw [heq2]
    exact Subgroup.IsArithmetic.conj Γ11 SQ
  have h11per : (11 : ℝ) ∈ (ConjAct.toConjAct SinvR⁻¹ • Γ11).strictPeriods := by
    rw [hconj_eq]
    exact mem_strictPeriods_conj_S
  have hO_gS : (gS : ℍ → ℂ) =O[UpperHalfPlane.atImInfty]
      fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im / 11) :=
    CuspFormClass.exp_decay_atImInfty gS (by norm_num : (0 : ℝ) < 11) h11per
  obtain ⟨C, hC⟩ := hO_gS.bound
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hC
  obtain ⟨T0, hT0⟩ := hC
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨T0, fun b hb τ hτb => ?_⟩
  have hcoset : SlashInvariantForm.quotientFunc g (cosetEquiv (some j)) τ =
      ((gS : ℍ → ℂ) ∣[(2 : ℤ)] (T ^ (-(j.val : ℤ)) : SL(2, ℤ))) τ := by
    change SlashInvariantForm.quotientFunc g ⟦rep (some j)⟧ τ = _
    rw [SlashInvariantForm.quotientFunc_mk]
    have hrep_inv : (rep (some j)).val⁻¹ =
        SinvR * Matrix.SpecialLinearGroup.mapGL ℝ (T ^ (-(j.val : ℤ))) := by
      dsimp [rep, repSL, SinvR]
      rw [← map_inv, ← map_mul, mul_inv_rev, zpow_neg]
    rw [hrep_inv, SlashAction.slash_mul]
    rfl
  rw [hcoset, ModularForm.SL_slash_def]
  have hTz : ((T ^ (-(j.val : ℤ)) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -(j.val : ℤ); 0, 1] := by
    simpa using ModularGroup.coe_T_zpow (-(j.val : ℤ))
  have hden : denom ((T ^ (-(j.val : ℤ)) : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = 1 := by
    rw [ModularGroup.denom_apply]
    simp only [hTz, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_zero, zero_mul, Int.cast_one, zero_add]
  have hsmul : (T ^ (-(j.val : ℤ)) : SL(2, ℤ)) • τ = (( -(j.val : ℤ) : ℤ) : ℝ) +ᵥ τ :=
    UpperHalfPlane.modular_T_zpow_smul τ (-(j.val : ℤ))
  have him : ((T ^ (-(j.val : ℤ)) : SL(2, ℤ)) • τ).im = τ.im := by
    rw [hsmul]
    simp
  change ‖gS ((T ^ (-(j.val : ℤ)) : SL(2, ℤ)) • τ) *
      denom ((T ^ (-(j.val : ℤ)) : SL(2, ℤ)) : GL (Fin 2) ℝ) τ ^ (-2 : ℤ)‖ ≤
    C * ‖Real.exp (-2 * Real.pi * τ.im / 11)‖
  rw [hden, one_zpow, mul_one]
  have hle := hT0 τ.im (by rw [hτb]; exact hb) ((T ^ (-(j.val : ℤ)) : SL(2, ℤ)) • τ) him
  simpa only [him] using hle

private lemma cuspForm_gamma0_11_eq_zero_of_coeff_one_eq_zero (g : CuspForm Γ11 2)
    (hc1 : (UpperHalfPlane.qExpansion 1 g).coeff 1 = 0) : g = 0 := by
  let N : ModularForm 𝒮ℒ (2 * Nat.card Q11) := ModularForm.norm 𝒮ℒ g
  have hN_O : (N : ℍ → ℂ) =O[UpperHalfPlane.atImInfty] fun τ : ℍ => Real.exp (-6 * Real.pi * τ.im) := by
    have hprod_eq : (fun τ : ℍ => (N : ℍ → ℂ) τ) =
        fun τ : ℍ => (g : ℍ → ℂ) τ *
          ∏ j : ZMod 11, SlashInvariantForm.quotientFunc g (cosetEquiv (some j)) τ := by
      ext τ
      let instF : Fintype Q11 := Fintype.ofFinite Q11
      have hNτ : (N : ℍ → ℂ) τ = ∏ q : Q11, SlashInvariantForm.quotientFunc g q τ := by
        dsimp [N]
        rw [ModularForm.coe_norm, Finset.prod_apply]
      rw [hNτ, ← Equiv.prod_comp cosetEquiv (fun q => SlashInvariantForm.quotientFunc g q τ)]
      rw [Fintype.prod_option (f := fun i => SlashInvariantForm.quotientFunc g (cosetEquiv i) τ)]
      congr 1
      change SlashInvariantForm.quotientFunc g ⟦rep none⟧ τ = (g : ℍ → ℂ) τ
      rw [SlashInvariantForm.quotientFunc_mk]
      have h1 : (rep none).val⁻¹ = 1 := by simp [rep, repSL]
      rw [h1, SlashAction.slash_one]
    have hO_prod : (fun τ : ℍ => ∏ j : ZMod 11,
          SlashInvariantForm.quotientFunc g (cosetEquiv (some j)) τ) =O[UpperHalfPlane.atImInfty]
        fun τ : ℍ => Real.exp (-2 * Real.pi * τ.im) := by
      have hO_raw : (fun τ : ℍ => ∏ j ∈ (Finset.univ : Finset (ZMod 11)),
            SlashInvariantForm.quotientFunc g (cosetEquiv (some j)) τ) =O[UpperHalfPlane.atImInfty]
          fun τ : ℍ => ∏ _j ∈ (Finset.univ : Finset (ZMod 11)),
            Real.exp (-2 * Real.pi * τ.im / 11) :=
        Asymptotics.IsBigO.finsetProd fun j _ => nontrivial_coset_isBigO g j
      refine hO_raw.congr (fun _ => rfl) fun τ => ?_
      rw [Finset.prod_const, Finset.card_univ, ZMod.card 11, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hO_mul := (cuspForm_isBigO_exp_neg_4pi g hc1).mul hO_prod
    refine hO_mul.congr (fun τ => (congrFun hprod_eq τ).symm) fun τ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  let N24 : ModularForm 𝒮ℒ 24 :=
    ModularForm.mcast (by rw [card_Q11]; norm_num) N rfl
  have hN24_O : (N24 : ℍ → ℂ) =O[UpperHalfPlane.atImInfty]
      fun τ : ℍ => Real.exp (-(6 * Real.pi) * τ.im) :=
    hN_O.congr (fun _ => rfl) (fun _ => by congr 1; ring)
  have h1_SL : (1 : ℝ) ∈ Subgroup.strictPeriods 𝒮ℒ := by
    rw [← CongruenceSubgroup.Gamma_one_coe_eq_SL, CongruenceSubgroup.strictPeriods_Gamma 1]
    simp only [Nat.cast_one]
    exact AddSubgroup.mem_zmultiples 1
  have hN24_per : Periodic ((N24 : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex N24 h1_SL
  have hN24_coeff : ∀ n : ℕ, n < 3 → (UpperHalfPlane.qExpansion 1 N24).coeff n = 0 := by
    intro n hn
    refine qExpansion_coeff_eq_zero_of_isBigO zero_lt_one hN24_per N24.holo'
      (ModularFormClass.bdd_at_infty N24) n (6 * Real.pi) ?_ hN24_O
    have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast Nat.le_pred_of_lt hn
    nlinarith [Real.pi_pos]
  have horder : (((24 : ℤ).toNat / 12 : ℕ) : ℕ∞) < (UpperHalfPlane.qExpansion 1 N24).order := by
    have hle : (3 : ℕ∞) ≤ (UpperHalfPlane.qExpansion 1 N24).order :=
      PowerSeries.nat_le_order _ 3 hN24_coeff
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by decide)) hle
  have hN24_zero : N24 = 0 := ModularForm.sturm_bound_levelOne horder
  have hN_zero : N = 0 := by
    ext τ
    exact DFunLike.congr_fun hN24_zero τ
  have hg_zero : (g : ℍ → ℂ) = 0 := (ModularForm.norm_eq_zero_iff 𝒮ℒ g).mp hN_zero
  exact DFunLike.coe_injective (by simpa using hg_zero)

end DimensionOne

section HeckeOperators

open UpperHalfPlane hiding I
open ModularGroup Complex Function CongruenceSubgroup
open scoped ModularForm MatrixGroups Real Topology Manifold Pointwise

private noncomputable def αQ (p : ℕ) (hp : 0 < p) (j : ℕ) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℚ); 0, (p : ℚ)] (by
    rw [Matrix.det_fin_two]; norm_num; exact Nat.cast_ne_zero.mpr hp.ne')

private noncomputable def βQ (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1] (by
    rw [Matrix.det_fin_two]; norm_num; exact Nat.cast_ne_zero.mpr hp.ne')

private noncomputable def αR (p : ℕ) (hp : 0 < p) (j : ℕ) : GL (Fin 2) ℝ :=
  (αQ p hp j).map (Rat.castHom ℝ)

private noncomputable def βR (p : ℕ) (hp : 0 < p) : GL (Fin 2) ℝ :=
  (βQ p hp).map (Rat.castHom ℝ)

private noncomputable def heckeMatQ (p : ℕ) (hp : 0 < p) : Option (Fin p) → GL (Fin 2) ℚ
  | none => βQ p hp
  | some j => αQ p hp j.val

private noncomputable def heckeMatR (p : ℕ) (hp : 0 < p) (i : Option (Fin p)) : GL (Fin 2) ℝ :=
  (heckeMatQ p hp i).map (Rat.castHom ℝ)

private lemma cusp_smul_rat (M : GL (Fin 2) ℚ) {c : OnePoint ℝ} (hc : IsCusp c Γ11) :
    IsCusp (M.map (Rat.castHom ℝ) • c) Γ11 := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨q, rfl⟩ := hc
  refine ⟨M • q, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul]

private lemma isZeroAt_slash_rat (g : CuspForm Γ11 2) (M : GL (Fin 2) ℚ)
    {c : OnePoint ℝ} (hc : IsCusp c Γ11) :
    c.IsZeroAt ((g : ℍ → ℂ) ∣[(2 : ℤ)] M.map (Rat.castHom ℝ)) 2 := by
  rw [← OnePoint.IsZeroAt.smul_iff]
  exact g.zero_at_cusps' (cusp_smul_rat M hc)

private lemma isZeroAt_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ → ℂ)
    {c : OnePoint ℝ} {k : ℤ} (hF : ∀ i ∈ s, c.IsZeroAt (F i) k) :
    c.IsZeroAt (fun τ => ∑ i ∈ s, F i τ) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro g _
    rw [show (fun _ : ℍ => (0 : ℂ)) = (0 : ℍ → ℂ) from rfl, SlashAction.zero_slash]
    exact (Filter.zero_zeroAtFilter _ : UpperHalfPlane.IsZeroAtImInfty (0 : ℍ → ℂ))
  | insert a s ha ih =>
    have heq : (fun τ => ∑ i ∈ insert a s, F i τ) = F a + fun τ => ∑ i ∈ s, F i τ := by
      ext τ; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma mapGL_rat_mul_real (M : GL (Fin 2) ℚ) (γ : SL(2, ℤ)) :
    M.map (Rat.castHom ℝ) * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      (M * Matrix.SpecialLinearGroup.mapGL ℚ γ).map (Rat.castHom ℝ) := by
  rw [map_mul]
  congr 1
  ext i j
  change ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
    ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) i j : ℝ)
  rw [mapGL_apply ℝ, mapGL_apply ℚ]
  simp

private lemma real_mul_mapGL_rat (γ : SL(2, ℤ)) (M : GL (Fin 2) ℚ) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ * M.map (Rat.castHom ℝ) =
      (Matrix.SpecialLinearGroup.mapGL ℚ γ * M).map (Rat.castHom ℝ) := by
  rw [map_mul]
  congr 1
  ext i j
  change ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
    ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) i j : ℝ)
  rw [mapGL_apply ℝ, mapGL_apply ℚ]
  simp

private lemma hecke_coset_closure {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 11) (i : Option (Fin p)) :
    ∃ (i' : Option (Fin p)) (γ' : SL(2, ℤ)), γ' ∈ Gamma0 11 ∧
      heckeMatQ p hp.pos i * Matrix.SpecialLinearGroup.mapGL ℚ γ =
        Matrix.SpecialLinearGroup.mapGL ℚ γ' * heckeMatQ p hp.pos i' := by
  have hdvd11 : (11 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 11).mp (by simpa using Gamma0_mem.mp hγ)
  have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.prop
    rwa [Matrix.det_fin_two] at h
  have : Fact p.Prime := ⟨hp⟩
  cases i with
  | none =>
    by_cases hpc : (p : ℤ) ∣ γ 1 0
    · set c' : ℤ := γ 1 0 / p
      have hc' : (p : ℤ) * c' = γ 1 0 := Int.mul_ediv_cancel' hpc
      let M' : Matrix (Fin 2) (Fin 2) ℤ := !![γ 0 0, p * γ 0 1; c', γ 1 1]
      have hdetM' : M'.det = 1 := by
        rw [Matrix.det_fin_two]
        dsimp [M']
        calc γ 0 0 * γ 1 1 - (p : ℤ) * γ 0 1 * c'
            = γ 0 0 * γ 1 1 - γ 0 1 * ((p : ℤ) * c') := by ring
          _ = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by rw [hc']
          _ = 1 := hdetγ
      let γ' : SL(2, ℤ) := ⟨M', hdetM'⟩
      have hc11 : (11 : ℤ) ∣ c' := by
        have h11nat : 11 ∣ ((p : ℤ) * c').natAbs := by
          rw [hc']
          exact Int.natCast_dvd.mp hdvd11
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h11nat
        rcases (by decide : Nat.Prime 11).dvd_mul.mp h11nat with h11p | h11c'
        · exfalso
          exact hp11 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h11p).symm
        · exact Int.natCast_dvd.mpr h11c'
      refine ⟨none, γ', Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd c' 11).mpr hc11), ?_⟩
      ext r s
      change ∑ k : Fin 2, (βQ p hp.pos : Matrix (Fin 2) (Fin 2) ℚ) r k *
          ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) k s =
        ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ γ' : GL (Fin 2) ℚ) :
            Matrix (Fin 2) (Fin 2) ℚ) r k *
          (βQ p hp.pos : Matrix (Fin 2) (Fin 2) ℚ) k s
      simp_rw [mapGL_apply ℚ]
      have hcz : ((p : ℚ) * (c' : ℚ)) = (γ 1 0 : ℚ) := by exact_mod_cast hc'
      fin_cases r <;> fin_cases s <;>
        simp [βQ, γ', M', Fin.sum_univ_two] <;>
        linarith
    · have hc_zmod : ((γ 1 0 : ℤ) : ZMod p) ≠ 0 := by
        intro hz
        exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) p).mp hz)
      let j'z : ZMod p := (γ 1 1 : ZMod p) * ((γ 1 0 : ZMod p))⁻¹
      let j' : Fin p := ⟨j'z.val, ZMod.val_lt j'z⟩
      have hpdvd : (p : ℤ) ∣ γ 1 1 - (j'.val : ℤ) * γ 1 0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        change (γ 1 1 : ZMod p) - (j'z.val : ZMod p) * (γ 1 0 : ZMod p) = 0
        rw [ZMod.natCast_zmod_val]
        dsimp [j'z]
        rw [mul_assoc, inv_mul_cancel₀ hc_zmod, mul_one, sub_self]
      set d' : ℤ := (γ 1 1 - (j'.val : ℤ) * γ 1 0) / p
      have hd' : (p : ℤ) * d' = γ 1 1 - (j'.val : ℤ) * γ 1 0 := Int.mul_ediv_cancel' hpdvd
      let M' : Matrix (Fin 2) (Fin 2) ℤ := !![p * γ 0 0, γ 0 1 - j'.val * γ 0 0; γ 1 0, d']
      have hdetM' : M'.det = 1 := by
        rw [Matrix.det_fin_two]
        dsimp [M']
        have hmul : (p : ℤ) * ((↑p * γ 0 0) * d' - (γ 0 1 - ↑j'.val * γ 0 0) * γ 1 0) = (p : ℤ) * 1 := by
          calc (p : ℤ) * ((↑p * γ 0 0) * d' - (γ 0 1 - ↑j'.val * γ 0 0) * γ 1 0)
              = (↑p * γ 0 0) * ((p : ℤ) * d') - (p : ℤ) * (γ 0 1 - ↑j'.val * γ 0 0) * γ 1 0 := by ring
            _ = (↑p * γ 0 0) * (γ 1 1 - (j'.val : ℤ) * γ 1 0) -
                  (p : ℤ) * (γ 0 1 - ↑j'.val * γ 0 0) * γ 1 0 := by rw [hd']
            _ = (p : ℤ) * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by ring
            _ = (p : ℤ) * 1 := by rw [hdetγ]
        exact mul_left_cancel₀ hpz hmul
      let γ' : SL(2, ℤ) := ⟨M', hdetM'⟩
      refine ⟨some j', γ', Gamma0_mem.mpr (by simpa [γ', M'] using Gamma0_mem.mp hγ), ?_⟩
      ext r s
      change ∑ k : Fin 2, (βQ p hp.pos : Matrix (Fin 2) (Fin 2) ℚ) r k *
          ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) k s =
        ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ γ' : GL (Fin 2) ℚ) :
            Matrix (Fin 2) (Fin 2) ℚ) r k *
          (αQ p hp.pos j'.val : Matrix (Fin 2) (Fin 2) ℚ) k s
      simp_rw [mapGL_apply ℚ]
      have hdq : ((p : ℚ) * (d' : ℚ)) = (γ 1 1 : ℚ) - (j'.val : ℚ) * (γ 1 0 : ℚ) := by
        exact_mod_cast hd'
      fin_cases r <;> fin_cases s <;>
        simp [βQ, αQ, γ', M', Fin.sum_univ_two] <;>
        linarith
  | some j =>
    by_cases hpa : (p : ℤ) ∣ γ 0 0 + (j.val : ℤ) * γ 1 0
    · set a' : ℤ := (γ 0 0 + (j.val : ℤ) * γ 1 0) / p
      have ha' : (p : ℤ) * a' = γ 0 0 + (j.val : ℤ) * γ 1 0 := Int.mul_ediv_cancel' hpa
      let M' : Matrix (Fin 2) (Fin 2) ℤ := !![a', γ 0 1 + j.val * γ 1 1; γ 1 0, p * γ 1 1]
      have hdetM' : M'.det = 1 := by
        rw [Matrix.det_fin_two]
        dsimp [M']
        have hmul : (p : ℤ) * (a' * (↑p * γ 1 1) - (γ 0 1 + ↑j.val * γ 1 1) * γ 1 0) = (p : ℤ) * 1 := by
          calc (p : ℤ) * (a' * (↑p * γ 1 1) - (γ 0 1 + ↑j.val * γ 1 1) * γ 1 0)
              = ((p : ℤ) * a') * ((p : ℤ) * γ 1 1) - (p : ℤ) * (γ 0 1 + j.val * γ 1 1) * γ 1 0 := by ring
            _ = (γ 0 0 + (j.val : ℤ) * γ 1 0) * ((p : ℤ) * γ 1 1) -
                  (p : ℤ) * (γ 0 1 + j.val * γ 1 1) * γ 1 0 := by rw [ha']
            _ = (p : ℤ) * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by ring
            _ = (p : ℤ) * 1 := by rw [hdetγ]
        exact mul_left_cancel₀ hpz hmul
      let γ' : SL(2, ℤ) := ⟨M', hdetM'⟩
      refine ⟨none, γ', Gamma0_mem.mpr (by simpa [γ', M'] using Gamma0_mem.mp hγ), ?_⟩
      ext r s
      change ∑ k : Fin 2, (αQ p hp.pos j.val : Matrix (Fin 2) (Fin 2) ℚ) r k *
          ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) k s =
        ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ γ' : GL (Fin 2) ℚ) :
            Matrix (Fin 2) (Fin 2) ℚ) r k *
          (βQ p hp.pos : Matrix (Fin 2) (Fin 2) ℚ) k s
      simp_rw [mapGL_apply ℚ]
      have haq : ((p : ℚ) * (a' : ℚ)) = (γ 0 0 : ℚ) + (j.val : ℚ) * (γ 1 0 : ℚ) := by
        exact_mod_cast ha'
      fin_cases r <;> fin_cases s <;>
        simp [βQ, αQ, γ', M', Fin.sum_univ_two] <;>
        linarith
    · have ha_zmod : ((γ 0 0 : ZMod p) + (j.val : ZMod p) * (γ 1 0 : ZMod p)) ≠ 0 := by
        intro hz
        apply hpa
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using hz
      let j'z : ZMod p := ((γ 0 1 : ZMod p) + (j.val : ZMod p) * (γ 1 1 : ZMod p)) *
        ((γ 0 0 : ZMod p) + (j.val : ZMod p) * (γ 1 0 : ZMod p))⁻¹
      let j' : Fin p := ⟨j'z.val, ZMod.val_lt j'z⟩
      have hpdvd : (p : ℤ) ∣ (γ 0 1 + (j.val : ℤ) * γ 1 1) -
          (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        change ((γ 0 1 : ZMod p) + (j.val : ZMod p) * (γ 1 1 : ZMod p)) -
          (j'z.val : ZMod p) * ((γ 0 0 : ZMod p) + (j.val : ZMod p) * (γ 1 0 : ZMod p)) = 0
        rw [ZMod.natCast_zmod_val]
        dsimp [j'z]
        rw [mul_assoc, inv_mul_cancel₀ ha_zmod, mul_one, sub_self]
      set b' : ℤ := ((γ 0 1 + (j.val : ℤ) * γ 1 1) -
        (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0)) / p
      have hb' : (p : ℤ) * b' = (γ 0 1 + (j.val : ℤ) * γ 1 1) -
          (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0) := Int.mul_ediv_cancel' hpdvd
      let M' : Matrix (Fin 2) (Fin 2) ℤ :=
        !![γ 0 0 + j.val * γ 1 0, b'; p * γ 1 0, γ 1 1 - j'.val * γ 1 0]
      have hdetM' : M'.det = 1 := by
        rw [Matrix.det_fin_two]
        dsimp [M']
        calc (γ 0 0 + ↑j.val * γ 1 0) * (γ 1 1 - ↑j'.val * γ 1 0) - b' * (↑p * γ 1 0)
            = (γ 0 0 + ↑j.val * γ 1 0) * (γ 1 1 - ↑j'.val * γ 1 0) -
                ((p : ℤ) * b') * γ 1 0 := by ring
          _ = (γ 0 0 + ↑j.val * γ 1 0) * (γ 1 1 - ↑j'.val * γ 1 0) -
                ((γ 0 1 + (j.val : ℤ) * γ 1 1) -
                  (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0)) * γ 1 0 := by rw [hb']
          _ = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by ring
          _ = 1 := hdetγ
      let γ' : SL(2, ℤ) := ⟨M', hdetM'⟩
      have h10' : (11 : ℤ) ∣ (p : ℤ) * γ 1 0 := dvd_mul_of_dvd_right hdvd11 _
      refine ⟨some j', γ', Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h10'), ?_⟩
      ext r s
      change ∑ k : Fin 2, (αQ p hp.pos j.val : Matrix (Fin 2) (Fin 2) ℚ) r k *
          ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) k s =
        ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ γ' : GL (Fin 2) ℚ) :
            Matrix (Fin 2) (Fin 2) ℚ) r k *
          (αQ p hp.pos j'.val : Matrix (Fin 2) (Fin 2) ℚ) k s
      simp_rw [mapGL_apply ℚ]
      have hbq : ((p : ℚ) * (b' : ℚ)) = ((γ 0 1 : ℚ) + (j.val : ℚ) * (γ 1 1 : ℚ)) -
          (j'.val : ℚ) * ((γ 0 0 : ℚ) + (j.val : ℚ) * (γ 1 0 : ℚ)) := by
        exact_mod_cast hb'
      fin_cases r <;> fin_cases s <;>
        simp [αQ, γ', M', Fin.sum_univ_two] <;>
        linarith

private lemma hecke_coset_distinct {p : ℕ} (hp : p.Prime)
    {i₁ i₂ : Option (Fin p)} {Δ : SL(2, ℤ)}
    (heq : heckeMatQ p hp.pos i₁ = Matrix.SpecialLinearGroup.mapGL ℚ Δ * heckeMatQ p hp.pos i₂) :
    i₁ = i₂ := by
  have hpnot1 : ¬ (p : ℤ) ∣ 1 := by
    intro h
    have hle := Int.le_of_dvd one_pos h
    have hp2 : 2 ≤ p := hp.two_le
    omega
  cases i₁ with
  | none =>
    cases i₂ with
    | none => rfl
    | some j =>
      have h10 : (heckeMatQ p hp.pos none : Matrix (Fin 2) (Fin 2) ℚ) 1 0 =
          ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ Δ : GL (Fin 2) ℚ) :
              Matrix (Fin 2) (Fin 2) ℚ) 1 k *
            (heckeMatQ p hp.pos (some j) : Matrix (Fin 2) (Fin 2) ℚ) k 0 := by
        simpa [Matrix.mul_apply] using congr_arg (fun M : GL (Fin 2) ℚ => (M : Matrix (Fin 2) (Fin 2) ℚ) 1 0) heq
      have h11 : (heckeMatQ p hp.pos none : Matrix (Fin 2) (Fin 2) ℚ) 1 1 =
          ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ Δ : GL (Fin 2) ℚ) :
              Matrix (Fin 2) (Fin 2) ℚ) 1 k *
            (heckeMatQ p hp.pos (some j) : Matrix (Fin 2) (Fin 2) ℚ) k 1 := by
        simpa [Matrix.mul_apply] using congr_arg (fun M : GL (Fin 2) ℚ => (M : Matrix (Fin 2) (Fin 2) ℚ) 1 1) heq
      simp_rw [Fin.sum_univ_two, mapGL_apply ℚ] at h10 h11
      have h10' : (0 : ℚ) = (Δ 1 0 : ℚ) * 1 + (Δ 1 1 : ℚ) * 0 := h10
      have h11' : (1 : ℚ) = (Δ 1 0 : ℚ) * (j : ℚ) + (Δ 1 1 : ℚ) * (p : ℚ) := h11
      have hwz : Δ 1 0 = 0 := by
        have : ((Δ 1 0 : ℤ) : ℚ) = 0 := by linarith
        exact Int.cast_injective this
      rw [hwz, Int.cast_zero, zero_mul, zero_add] at h11'
      have h11z : (1 : ℤ) = Δ 1 1 * p := by exact_mod_cast h11'
      exact absurd ⟨Δ 1 1, by linarith⟩ hpnot1
  | some j₁ =>
    cases i₂ with
    | none =>
      have h00 : (heckeMatQ p hp.pos (some j₁) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 =
          ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ Δ : GL (Fin 2) ℚ) :
              Matrix (Fin 2) (Fin 2) ℚ) 0 k *
            (heckeMatQ p hp.pos none : Matrix (Fin 2) (Fin 2) ℚ) k 0 := by
        simpa [Matrix.mul_apply] using congr_arg (fun M : GL (Fin 2) ℚ => (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0) heq
      simp_rw [Fin.sum_univ_two, mapGL_apply ℚ] at h00
      have h00' : (1 : ℚ) = (Δ 0 0 : ℚ) * (p : ℚ) + (Δ 0 1 : ℚ) * 0 := h00
      simp only [mul_zero, add_zero] at h00'
      have h00z : (1 : ℤ) = Δ 0 0 * p := by exact_mod_cast h00'
      exact absurd ⟨Δ 0 0, by linarith⟩ hpnot1
    | some j₂ =>
      have h00 : (heckeMatQ p hp.pos (some j₁) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 =
          ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ Δ : GL (Fin 2) ℚ) :
              Matrix (Fin 2) (Fin 2) ℚ) 0 k *
            (heckeMatQ p hp.pos (some j₂) : Matrix (Fin 2) (Fin 2) ℚ) k 0 := by
        simpa [Matrix.mul_apply] using congr_arg (fun M : GL (Fin 2) ℚ => (M : Matrix (Fin 2) (Fin 2) ℚ) 0 0) heq
      have h01 : (heckeMatQ p hp.pos (some j₁) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 =
          ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ Δ : GL (Fin 2) ℚ) :
              Matrix (Fin 2) (Fin 2) ℚ) 0 k *
            (heckeMatQ p hp.pos (some j₂) : Matrix (Fin 2) (Fin 2) ℚ) k 1 := by
        simpa [Matrix.mul_apply] using congr_arg (fun M : GL (Fin 2) ℚ => (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) heq
      simp_rw [Fin.sum_univ_two, mapGL_apply ℚ] at h00 h01
      have h00' : (1 : ℚ) = (Δ 0 0 : ℚ) * 1 + (Δ 0 1 : ℚ) * 0 := h00
      have h01' : ((j₁.val : ℤ) : ℚ) = (Δ 0 0 : ℚ) * (j₂.val : ℚ) + (Δ 0 1 : ℚ) * (p : ℚ) := h01
      have hu : Δ 0 0 = 1 := by
        have : ((Δ 0 0 : ℤ) : ℚ) = 1 := by linarith
        exact Int.cast_injective this
      have h01z : (j₁.val : ℤ) = Δ 0 0 * j₂.val + Δ 0 1 * p := by exact_mod_cast h01'
      rw [hu, one_mul] at h01z
      have hj : j₁.val = j₂.val := by
        have hlt1 := j₁.isLt
        have hlt2 := j₂.isLt
        have hdiff : (j₁.val : ℤ) - j₂.val = (p : ℤ) * Δ 0 1 := by linarith
        rcases le_or_gt (Δ 0 1) (-1) with hle | hgt
        · nlinarith
        rcases le_or_gt 1 (Δ 0 1) with hge | hlt
        · nlinarith
        have hz : Δ 0 1 = 0 := by omega
        rw [hz, mul_zero] at hdiff
        omega
      congr 1
      exact Fin.ext hj

private noncomputable def heckeT {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11)
    (g : CuspForm Γ11 2) : CuspForm Γ11 2 where
  toFun τ := ∑ i : Option (Fin p), ((g : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatR p hp.pos i) τ
  slash_action_eq' γ hγ := by
    obtain ⟨γZ, hγZ, rfl⟩ := hγ
    ext τ
    rw [← Finset.sum_fn, SlashAction.sum_slash, Finset.sum_apply]
    choose i' γ' hγ' hmul using fun i => hecke_coset_closure hp hp11 γZ hγZ i
    have hinj : Function.Injective i' := by
      intro i₁ i₂ hii
      have hm1 := hmul i₁
      have hm2 := hmul i₂
      rw [hii] at hm1
      have hrel : heckeMatQ p hp.pos i₁ * Matrix.SpecialLinearGroup.mapGL ℚ γZ =
          Matrix.SpecialLinearGroup.mapGL ℚ (γ' i₁ * (γ' i₂)⁻¹) *
            (heckeMatQ p hp.pos i₂ * Matrix.SpecialLinearGroup.mapGL ℚ γZ) := by
        rw [hm1, hm2]
        simp [map_mul, map_inv, mul_assoc]
      have hmul_eq : heckeMatQ p hp.pos i₁ =
          Matrix.SpecialLinearGroup.mapGL ℚ (γ' i₁ * (γ' i₂)⁻¹) * heckeMatQ p hp.pos i₂ :=
        mul_right_cancel (by simpa [heckeMatQ, mul_assoc] using hrel)
      exact hecke_coset_distinct hp hmul_eq
    have hbij : Function.Bijective i' := Finite.injective_iff_bijective.mp hinj
    refine Finset.sum_bijective i' hbij (fun _ => by simp) fun i _ => ?_
    have hmR : heckeMatR p hp.pos i * Matrix.SpecialLinearGroup.mapGL ℝ γZ =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ' i) * heckeMatR p hp.pos (i' i) := by
      dsimp [heckeMatR]
      rw [mapGL_rat_mul_real, hmul i, ← real_mul_mapGL_rat]
    change (((g : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatR p hp.pos i) ∣[(2 : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ γZ) τ =
      ((g : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatR p hp.pos (i' i)) τ
    rw [← SlashAction.slash_mul, hmR, SlashAction.slash_mul]
    have hinv : (g : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ (γ' i) = g :=
      g.slash_action_eq' _ ⟨γ' i, hγ' i, rfl⟩
    rw [hinv]
  holo' := by
    have hsum : MDiff (∑ i : Option (Fin p), ((g : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatR p hp.pos i)) :=
      MDifferentiable.sum fun i _ => (CuspForm.translate g (heckeMatR p hp.pos i)).holo'
    simpa [Finset.sum_fn] using hsum
  zero_at_cusps' {c} hc :=
    isZeroAt_finset_sum Finset.univ _ fun i _ => isZeroAt_slash_rat g (heckeMatQ p hp.pos i) hc

private lemma u11_coset_closure (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 11) (j : Fin 11) :
    ∃ (j' : Fin 11) (γ' : SL(2, ℤ)), γ' ∈ Gamma0 11 ∧
      αQ 11 (by norm_num) j.val * Matrix.SpecialLinearGroup.mapGL ℚ γ =
        Matrix.SpecialLinearGroup.mapGL ℚ γ' * αQ 11 (by norm_num) j'.val := by
  have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.prop
    rwa [Matrix.det_fin_two] at h
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have ha_nz : (γ 0 0 : ZMod 11) ≠ 0 := by
    intro hz
    have h11 : (1 : ZMod 11) = 0 := by
      have hc0 : (γ 1 0 : ZMod 11) = 0 := Gamma0_mem.mp hγ
      have hdetz := congr_arg (Int.cast : ℤ → ZMod 11) hdetγ
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at hdetz
      rw [hz, zero_mul, hc0, mul_zero, sub_zero] at hdetz
      exact hdetz.symm
    exact absurd h11 (by norm_num)
  have ha_plus_nz : ((γ 0 0 : ZMod 11) + (j.val : ZMod 11) * (γ 1 0 : ZMod 11)) ≠ 0 := by
    have hc0 : (γ 1 0 : ZMod 11) = 0 := Gamma0_mem.mp hγ
    rw [hc0, mul_zero, add_zero]
    exact ha_nz
  let j'z : ZMod 11 := ((γ 0 1 : ZMod 11) + (j.val : ZMod 11) * (γ 1 1 : ZMod 11)) *
    ((γ 0 0 : ZMod 11) + (j.val : ZMod 11) * (γ 1 0 : ZMod 11))⁻¹
  let j' : Fin 11 := ⟨j'z.val, ZMod.val_lt j'z⟩
  have h11dvd : (11 : ℤ) ∣ (γ 0 1 + (j.val : ℤ) * γ 1 1) -
      (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
    push_cast
    change ((γ 0 1 : ZMod 11) + (j.val : ZMod 11) * (γ 1 1 : ZMod 11)) -
      (j'z.val : ZMod 11) * ((γ 0 0 : ZMod 11) + (j.val : ZMod 11) * (γ 1 0 : ZMod 11)) = 0
    rw [ZMod.natCast_zmod_val]
    dsimp [j'z]
    rw [mul_assoc, inv_mul_cancel₀ ha_plus_nz, mul_one, sub_self]
  set b' : ℤ := ((γ 0 1 + (j.val : ℤ) * γ 1 1) -
    (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0)) / 11
  have hb' : (11 : ℤ) * b' = (γ 0 1 + (j.val : ℤ) * γ 1 1) -
      (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0) := Int.mul_ediv_cancel' h11dvd
  let M' : Matrix (Fin 2) (Fin 2) ℤ :=
    !![γ 0 0 + j.val * γ 1 0, b'; 11 * γ 1 0, γ 1 1 - j'.val * γ 1 0]
  have hdetM' : M'.det = 1 := by
    rw [Matrix.det_fin_two]
    dsimp [M']
    calc (γ 0 0 + ↑j.val * γ 1 0) * (γ 1 1 - ↑j'.val * γ 1 0) - b' * (11 * γ 1 0)
        = (γ 0 0 + ↑j.val * γ 1 0) * (γ 1 1 - ↑j'.val * γ 1 0) -
            ((11 : ℤ) * b') * γ 1 0 := by ring
      _ = (γ 0 0 + ↑j.val * γ 1 0) * (γ 1 1 - ↑j'.val * γ 1 0) -
            ((γ 0 1 + (j.val : ℤ) * γ 1 1) -
              (j'.val : ℤ) * (γ 0 0 + (j.val : ℤ) * γ 1 0)) * γ 1 0 := by rw [hb']
      _ = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by ring
      _ = 1 := hdetγ
  let γ' : SL(2, ℤ) := ⟨M', hdetM'⟩
  have h10' : (11 : ℤ) ∣ 11 * γ 1 0 := dvd_mul_right _ _
  refine ⟨j', γ', Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h10'), ?_⟩
  ext r s
  change ∑ k : Fin 2, (αQ 11 (by norm_num) j.val : Matrix (Fin 2) (Fin 2) ℚ) r k *
      ((Matrix.SpecialLinearGroup.mapGL ℚ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) k s =
    ∑ k : Fin 2, ((Matrix.SpecialLinearGroup.mapGL ℚ γ' : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) r k *
      (αQ 11 (by norm_num) j'.val : Matrix (Fin 2) (Fin 2) ℚ) k s
  simp_rw [mapGL_apply ℚ]
  have hbq : ((11 : ℚ) * (b' : ℚ)) = ((γ 0 1 : ℚ) + (j.val : ℚ) * (γ 1 1 : ℚ)) -
      (j'.val : ℚ) * ((γ 0 0 : ℚ) + (j.val : ℚ) * (γ 1 0 : ℚ)) := by
    exact_mod_cast hb'
  fin_cases r <;> fin_cases s <;>
    simp [αQ, γ', M', Fin.sum_univ_two] <;>
    linarith

private noncomputable def heckeU11 (g : CuspForm Γ11 2) : CuspForm Γ11 2 where
  toFun τ := ∑ j : Fin 11, ((g : ℍ → ℂ) ∣[(2 : ℤ)] αR 11 (by norm_num) j.val) τ
  slash_action_eq' γ hγ := by
    obtain ⟨γZ, hγZ, rfl⟩ := hγ
    ext τ
    rw [← Finset.sum_fn, SlashAction.sum_slash, Finset.sum_apply]
    choose j' γ' hγ' hmul using fun j => u11_coset_closure γZ hγZ j
    have hinj : Function.Injective j' := by
      intro j₁ j₂ hjj
      have hm1 := hmul j₁
      have hm2 := hmul j₂
      rw [hjj] at hm1
      have hrel : αQ 11 (by norm_num) j₁.val * Matrix.SpecialLinearGroup.mapGL ℚ γZ =
          Matrix.SpecialLinearGroup.mapGL ℚ (γ' j₁ * (γ' j₂)⁻¹) *
            (αQ 11 (by norm_num) j₂.val * Matrix.SpecialLinearGroup.mapGL ℚ γZ) := by
        rw [hm1, hm2]
        simp [map_mul, map_inv, mul_assoc]
      have hmul_eq : heckeMatQ 11 (by norm_num) (some j₁) =
          Matrix.SpecialLinearGroup.mapGL ℚ (γ' j₁ * (γ' j₂)⁻¹) *
            heckeMatQ 11 (by norm_num) (some j₂) :=
        mul_right_cancel (by simpa [heckeMatQ, mul_assoc] using hrel)
      exact Option.some.inj (hecke_coset_distinct (by norm_num : Nat.Prime 11) hmul_eq)
    have hbij : Function.Bijective j' := Finite.injective_iff_bijective.mp hinj
    refine Finset.sum_bijective j' hbij (fun _ => by simp) fun j _ => ?_
    have hmR : αR 11 (by norm_num) j.val * Matrix.SpecialLinearGroup.mapGL ℝ γZ =
        Matrix.SpecialLinearGroup.mapGL ℝ (γ' j) * αR 11 (by norm_num) (j' j).val := by
      dsimp [αR]
      rw [mapGL_rat_mul_real, hmul j, ← real_mul_mapGL_rat]
    change (((g : ℍ → ℂ) ∣[(2 : ℤ)] αR 11 (by norm_num) j.val) ∣[(2 : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ γZ) τ =
      ((g : ℍ → ℂ) ∣[(2 : ℤ)] αR 11 (by norm_num) (j' j).val) τ
    rw [← SlashAction.slash_mul, hmR, SlashAction.slash_mul]
    have hinv : (g : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ (γ' j) = g :=
      g.slash_action_eq' _ ⟨γ' j, hγ' j, rfl⟩
    rw [hinv]
  holo' := by
    have hsum : MDiff (∑ j : Fin 11, ((g : ℍ → ℂ) ∣[(2 : ℤ)] αR 11 (by norm_num) j.val)) :=
      MDifferentiable.sum fun j _ =>
        (CuspForm.translate g (αR 11 (by norm_num) j.val)).holo'
    simpa [Finset.sum_fn] using hsum
  zero_at_cusps' {c} hc :=
    isZeroAt_finset_sum Finset.univ _ fun j _ =>
      isZeroAt_slash_rat g (αQ 11 (by norm_num) j.val) hc

private lemma αR_coe (p : ℕ) (hp : 0 < p) (j : ℕ) :
    ((αR p hp j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [αR, αQ, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private lemma βR_coe (p : ℕ) (hp : 0 < p) :
    ((βR p hp : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [βR, βQ, Matrix.GeneralLinearGroup.mkOfDetNeZero]

private lemma det_αR (p : ℕ) (hp : 0 < p) (j : ℕ) :
    (αR p hp j).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, αR_coe, Matrix.det_fin_two]
  norm_num

private lemma det_βR (p : ℕ) (hp : 0 < p) :
    (βR p hp).det.val = (p : ℝ) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, βR_coe, Matrix.det_fin_two]
  norm_num

private lemma slash_αR_apply (p : ℕ) (hp : 0 < p) (j : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] αR p hp j) τ = (p : ℂ)⁻¹ * f (αR p hp j • τ) := by
  have hdet : 0 < (αR p hp j).det.val := by rw [det_αR]; exact Nat.cast_pos.mpr hp
  have hσ : σ (αR p hp j) = .refl ℝ ℂ := by rw [σ, if_pos hdet]
  have hdenom : denom (αR p hp j) τ = (p : ℂ) := by
    rw [denom, αR_coe]
    simp [zero_mul, zero_add]
  rw [ModularForm.slash_apply, hσ, ContinuousAlgEquiv.refl_apply, hdenom, det_αR]
  rw [abs_of_pos (Nat.cast_pos.mpr hp), show (2 : ℤ) - 1 = 1 from rfl, zpow_one,
    show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, sq, mul_inv]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  push_cast
  field_simp [hpC]

private lemma slash_βR_apply (p : ℕ) (hp : 0 < p) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] βR p hp) τ = (p : ℂ) * f (βR p hp • τ) := by
  have hdet : 0 < (βR p hp).det.val := by rw [det_βR]; exact Nat.cast_pos.mpr hp
  have hσ : σ (βR p hp) = .refl ℝ ℂ := by rw [σ, if_pos hdet]
  have hdenom : denom (βR p hp) τ = 1 := by
    rw [denom, βR_coe]
    simp [zero_mul, zero_add]
  rw [ModularForm.slash_apply, hσ, ContinuousAlgEquiv.refl_apply, hdenom, det_βR]
  rw [abs_of_pos (Nat.cast_pos.mpr hp), show (2 : ℤ) - 1 = 1 from rfl, zpow_one,
    one_zpow, mul_one]
  push_cast
  ring

private lemma coe_αR_smul (p : ℕ) (hp : 0 < p) (j : ℕ) (τ : ℍ) :
    ((αR p hp j • τ : ℍ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
  have hdet : 0 < (αR p hp j).det.val := by rw [det_αR]; exact Nat.cast_pos.mpr hp
  rw [coe_smul_of_det_pos hdet, num, denom, αR_coe]
  simp [one_mul, zero_mul, zero_add]

private lemma coe_βR_smul (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    ((βR p hp • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  have hdet : 0 < (βR p hp).det.val := by rw [det_βR]; exact Nat.cast_pos.mpr hp
  rw [coe_smul_of_det_pos hdet, num, denom, βR_coe]
  simp [zero_mul, zero_add, add_zero, div_one]

private lemma qParam_αR_pow (p : ℕ) (hp : 0 < p) (j m : ℕ) (τ : ℍ) :
    Periodic.qParam 1 ((αR p hp j • τ : ℍ) : ℂ) ^ m =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) ^ j := by
  rw [Periodic.qParam, coe_αR_smul, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp [hpC]

private lemma qParam_βR_pow (p : ℕ) (hp : 0 < p) (m : ℕ) (τ : ℍ) :
    Periodic.qParam 1 ((βR p hp • τ : ℍ) : ℂ) ^ m = Periodic.qParam 1 τ ^ (p * m) := by
  rw [Periodic.qParam, Periodic.qParam, coe_βR_smul, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma sum_exp_div_eq (p : ℕ) (hp : 0 < p) (m : ℕ) :
    (∑ j : Fin p, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) ^ j.val) =
      if p ∣ m then (p : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  by_cases hpm : p ∣ m
  · rw [if_pos hpm]
    obtain ⟨n, rfl⟩ := hpm
    have hζ : ζ = 1 := by
      dsimp [ζ]
      rw [show (2 * (Real.pi : ℂ) * Complex.I * ((p * n : ℕ) : ℂ) / (p : ℂ)) =
          (n : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hpC]]
      exact Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩
    simp [hζ]
  · rw [if_neg hpm]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (m : ℂ) / (p : ℂ) = k := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (p : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) := by ring
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      have hmp : (m : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hrat
      have hmZ : (m : ℤ) = k * p := by exact_mod_cast hmp
      exact hpm (Int.natCast_dvd_natCast.mp ⟨k, by linarith⟩)
    have hζp : ζ ^ p = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul, show (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) =
          ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hpC]]
      exact Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ1, hζp, sub_self, zero_div]

private lemma hasSum_sum_αR (p : ℕ) (hp : 0 < p) (g : CuspForm Γ11 2) (τ : ℍ) :
    HasSum (fun n : ℕ =>
        (UpperHalfPlane.qExpansion 1 g).coeff (p * n) * Periodic.qParam 1 τ ^ n)
      (∑ j : Fin p, ((g : ℍ → ℂ) ∣[(2 : ℤ)] αR p hp j.val) τ) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hterm : ∀ j : Fin p,
      HasSum (fun m : ℕ => (p : ℂ)⁻¹ *
          ((UpperHalfPlane.qExpansion 1 g).coeff m * Periodic.qParam 1 ((αR p hp j.val • τ : ℍ) : ℂ) ^ m))
        (((g : ℍ → ℂ) ∣[(2 : ℤ)] αR p hp j.val) τ) := by
    intro j
    rw [slash_αR_apply]
    exact (ModularForm.hasSum_qExpansion g zero_lt_one h1_mem_strictPeriods_Γ11
      (αR p hp j.val • τ)).mul_left (p : ℂ)⁻¹
  have hsum : HasSum (fun m : ℕ =>
      ∑ j : Fin p, (p : ℂ)⁻¹ *
        ((UpperHalfPlane.qExpansion 1 g).coeff m * Periodic.qParam 1 ((αR p hp j.val • τ : ℍ) : ℂ) ^ m))
      (∑ j : Fin p, ((g : ℍ → ℂ) ∣[(2 : ℤ)] αR p hp j.val) τ) :=
    hasSum_sum fun j _ => hterm j
  have hsimp : ∀ m : ℕ,
      (∑ j : Fin p, (p : ℂ)⁻¹ *
          ((UpperHalfPlane.qExpansion 1 g).coeff m * Periodic.qParam 1 ((αR p hp j.val • τ : ℍ) : ℂ) ^ m)) =
        if p ∣ m then (UpperHalfPlane.qExpansion 1 g).coeff m * Periodic.qParam 1 τ ^ (m / p) else 0 := by
    intro m
    calc (∑ j : Fin p, (p : ℂ)⁻¹ *
            ((UpperHalfPlane.qExpansion 1 g).coeff m * Periodic.qParam 1 ((αR p hp j.val • τ : ℍ) : ℂ) ^ m))
        = (p : ℂ)⁻¹ * (UpperHalfPlane.qExpansion 1 g).coeff m *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
            ∑ j : Fin p, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) ^ j.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [qParam_αR_pow]
          ring
      _ = (p : ℂ)⁻¹ * (UpperHalfPlane.qExpansion 1 g).coeff m *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
            (if p ∣ m then (p : ℂ) else 0) := by
          rw [sum_exp_div_eq p hp m]
      _ = if p ∣ m then (UpperHalfPlane.qExpansion 1 g).coeff m * Periodic.qParam 1 τ ^ (m / p) else 0 := by
          by_cases hpm : p ∣ m
          · rw [if_pos hpm, if_pos hpm]
            obtain ⟨n, rfl⟩ := hpm
            rw [Nat.mul_div_right n hp, Periodic.qParam, Complex.ofReal_one, div_one,
              ← Complex.exp_nat_mul]
            have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((p * n : ℕ) : ℂ) * (τ : ℂ) / (p : ℂ) =
                (n : ℂ) * (2 * Real.pi * Complex.I * (τ : ℂ)) := by
              push_cast; field_simp [hpC]
            rw [hexp]
            field_simp [hpC]
          · simp [hpm]
  simp_rw [hsimp] at hsum
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff ?_).mpr hsum |>.congr_fun ?_
  · intro m hm
    have hnot : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [hnot]
  · intro n
    simp [Nat.mul_div_right n hp]

private lemma hasSum_βR (p : ℕ) (hp : 0 < p) (g : CuspForm Γ11 2) (τ : ℍ) :
    HasSum (fun n : ℕ =>
        (if p ∣ n then (p : ℂ) * (UpperHalfPlane.qExpansion 1 g).coeff (n / p) else 0) *
          Periodic.qParam 1 τ ^ n)
      (((g : ℍ → ℂ) ∣[(2 : ℤ)] βR p hp) τ) := by
  have hβ : HasSum (fun m : ℕ =>
      (p : ℂ) * (UpperHalfPlane.qExpansion 1 g).coeff m * Periodic.qParam 1 τ ^ (p * m))
      (((g : ℍ → ℂ) ∣[(2 : ℤ)] βR p hp) τ) := by
    rw [slash_βR_apply]
    have hbase := (ModularForm.hasSum_qExpansion g zero_lt_one h1_mem_strictPeriods_Γ11
      (βR p hp • τ)).mul_left (p : ℂ)
    refine hbase.congr_fun fun m => ?_
    rw [qParam_βR_pow]
    ring
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b hab => Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff (f := fun n : ℕ =>
      (if p ∣ n then (p : ℂ) * (UpperHalfPlane.qExpansion 1 g).coeff (n / p) else 0) * Periodic.qParam 1 τ ^ n) ?_).mp ?_
  · intro n hn
    have hnot : ¬ p ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [hnot]
  · refine hβ.congr_fun fun m => ?_
    simp [Nat.mul_div_right m hp]

private lemma heckeT_qExpansion_coeff {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11)
    (g : CuspForm Γ11 2) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (heckeT hp hp11 g)).coeff n =
      (UpperHalfPlane.qExpansion 1 g).coeff (p * n) +
        if p ∣ n then (p : ℂ) * (UpperHalfPlane.qExpansion 1 g).coeff (n / p) else 0 := by
  refine (ModularFormClass.qExpansion_coeff_unique zero_lt_one h1_mem_strictPeriods_Γ11
    (f := heckeT hp hp11 g)
    (c := fun m => (UpperHalfPlane.qExpansion 1 g).coeff (p * m) +
      if p ∣ m then (p : ℂ) * (UpperHalfPlane.qExpansion 1 g).coeff (m / p) else 0)
    ?_ n).symm
  intro τ
  have hsumα := hasSum_sum_αR p hp.pos g τ
  have hsumβ := hasSum_βR p hp.pos g τ
  have hval : (heckeT hp hp11 g) τ =
      (∑ j : Fin p, ((g : ℍ → ℂ) ∣[(2 : ℤ)] αR p hp.pos j.val) τ) +
        ((g : ℍ → ℂ) ∣[(2 : ℤ)] βR p hp.pos) τ := by
    change ∑ i : Option (Fin p), ((g : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatR p hp.pos i) τ = _
    rw [Fintype.sum_option, add_comm]
    rfl
  rw [hval]
  refine (hsumα.add hsumβ).congr_fun fun m => ?_
  simp only [smul_eq_mul, add_mul]

private lemma heckeU11_qExpansion_coeff (g : CuspForm Γ11 2) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (heckeU11 g)).coeff n =
      (UpperHalfPlane.qExpansion 1 g).coeff (11 * n) := by
  refine (ModularFormClass.qExpansion_coeff_unique zero_lt_one h1_mem_strictPeriods_Γ11
    (f := heckeU11 g)
    (c := fun m => (UpperHalfPlane.qExpansion 1 g).coeff (11 * m))
    ?_ n).symm
  intro τ
  have hval : (heckeU11 g) τ = ∑ j : Fin 11, ((g : ℍ → ℂ) ∣[(2 : ℤ)] αR 11 (by norm_num) j.val) τ := rfl
  rw [hval]
  simpa [smul_eq_mul] using hasSum_sum_αR 11 (by norm_num) g τ

end HeckeOperators

section Multiplicativity

open UpperHalfPlane

private lemma qExpansion_smul_f11 (a : ℂ) :
    UpperHalfPlane.qExpansion 1 ((a • f11 : CuspForm Γ11 2) : ℍ → ℂ) =
      a • UpperHalfPlane.qExpansion 1 (f11 : ℍ → ℂ) := by
  change UpperHalfPlane.qExpansion 1 (a • (f11 : ℍ → ℂ)) =
    a • UpperHalfPlane.qExpansion 1 (f11 : ℍ → ℂ)
  exact ModularForm.qExpansion_smul zero_lt_one h1_mem_strictPeriods_Γ11 a f11

private lemma cuspForm_eq_smul_f11 (g : CuspForm Γ11 2) :
    g = (UpperHalfPlane.qExpansion 1 g).coeff 1 • f11 := by
  let c : ℂ := (UpperHalfPlane.qExpansion 1 g).coeff 1
  let h : CuspForm Γ11 2 := g - c • f11
  have hc1 : (UpperHalfPlane.qExpansion 1 h).coeff 1 = 0 := by
    have hsub : UpperHalfPlane.qExpansion 1 (h : ℍ → ℂ) =
        UpperHalfPlane.qExpansion 1 (g : ℍ → ℂ) -
          c • UpperHalfPlane.qExpansion 1 (f11 : ℍ → ℂ) := by
      rw [show (h : ℍ → ℂ) = (g : ℍ → ℂ) - ((c • f11 : CuspForm Γ11 2) : ℍ → ℂ) from rfl]
      rw [ModularForm.qExpansion_sub zero_lt_one h1_mem_strictPeriods_Γ11 g (c • f11)]
      rw [qExpansion_smul_f11]
    rw [hsub]
    simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, f11_qExpansion_coeff,
      A006571_one, Int.cast_one, mul_one, c, sub_self]
  have hzero : h = 0 := cuspForm_gamma0_11_eq_zero_of_coeff_one_eq_zero h hc1
  exact sub_eq_zero.mp hzero

private lemma A006571_hecke_prime {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) (n : ℕ) :
    OMA.S_oeis_a366417.A006571 (p * n) +
        (if p ∣ n then (p : ℤ) * OMA.S_oeis_a366417.A006571 (n / p) else 0) =
      OMA.S_oeis_a366417.A006571 p * OMA.S_oeis_a366417.A006571 n := by
  have heq := cuspForm_eq_smul_f11 (heckeT hp hp11 f11)
  have hc1 : (UpperHalfPlane.qExpansion 1 (heckeT hp hp11 f11)).coeff 1 =
      (OMA.S_oeis_a366417.A006571 p : ℂ) := by
    rw [heckeT_qExpansion_coeff hp hp11 f11 1, if_neg hp.not_dvd_one, add_zero, mul_one,
      f11_qExpansion_coeff]
  rw [hc1] at heq
  have hn := congr_arg (fun F : CuspForm Γ11 2 => (UpperHalfPlane.qExpansion 1 F).coeff n) heq
  rw [heckeT_qExpansion_coeff hp hp11 f11 n, qExpansion_smul_f11] at hn
  simp only [PowerSeries.coeff_smul, smul_eq_mul, f11_qExpansion_coeff] at hn
  by_cases hpn : p ∣ n
  · simp only [if_pos hpn] at hn ⊢
    exact_mod_cast hn
  · simp only [if_neg hpn, add_zero] at hn ⊢
    exact_mod_cast hn

private lemma A006571_hecke_11 (n : ℕ) :
    OMA.S_oeis_a366417.A006571 (11 * n) =
      OMA.S_oeis_a366417.A006571 11 * OMA.S_oeis_a366417.A006571 n := by
  have heq := cuspForm_eq_smul_f11 (heckeU11 f11)
  have hc1 : (UpperHalfPlane.qExpansion 1 (heckeU11 f11)).coeff 1 =
      (OMA.S_oeis_a366417.A006571 11 : ℂ) := by
    rw [heckeU11_qExpansion_coeff f11 1, mul_one, f11_qExpansion_coeff]
  rw [hc1] at heq
  have hn := congr_arg (fun F : CuspForm Γ11 2 => (UpperHalfPlane.qExpansion 1 F).coeff n) heq
  rw [heckeU11_qExpansion_coeff f11 n, f11_qExpansion_coeff, qExpansion_smul_f11] at hn
  simp only [PowerSeries.coeff_smul, smul_eq_mul, f11_qExpansion_coeff] at hn
  exact_mod_cast hn

private lemma A006571_prime_pow_mul {p : ℕ} (hp : p.Prime) (k n : ℕ) (hnd : ¬ p ∣ n) :
    OMA.S_oeis_a366417.A006571 (p ^ k * n) =
      OMA.S_oeis_a366417.A006571 (p ^ k) * OMA.S_oeis_a366417.A006571 n := by
  by_cases hp11 : p = 11
  · subst hp11
    induction k with
    | zero => rw [pow_zero, one_mul, A006571_one, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc, A006571_hecke_11, ih, A006571_hecke_11, mul_assoc]
  · induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | r
      · rw [pow_zero, one_mul, A006571_one, one_mul]
      · have h := A006571_hecke_prime hp hp11 n
        rw [if_neg hnd, add_zero] at h
        simpa [pow_one] using h
      · have hdvd_n : p ∣ p ^ (r + 1) * n := ⟨p ^ r * n, by ring⟩
        have hdiv_n : (p ^ (r + 1) * n) / p = p ^ r * n := by
          rw [show p ^ (r + 1) * n = p * (p ^ r * n) by ring, Nat.mul_div_right _ hp.pos]
        have h1 := A006571_hecke_prime hp hp11 (p ^ (r + 1) * n)
        rw [if_pos hdvd_n, hdiv_n, show p * (p ^ (r + 1) * n) = p ^ (r + 2) * n by ring] at h1
        have hdvd_1 : p ∣ p ^ (r + 1) := ⟨p ^ r, by ring⟩
        have hdiv_1 : p ^ (r + 1) / p = p ^ r := by
          rw [show p ^ (r + 1) = p * p ^ r by ring, Nat.mul_div_right _ hp.pos]
        have h2 := A006571_hecke_prime hp hp11 (p ^ (r + 1))
        rw [if_pos hdvd_1, hdiv_1, show p * p ^ (r + 1) = p ^ (r + 2) by ring] at h2
        have ihr := ih r (by omega)
        have ihr1 := ih (r + 1) (by omega)
        rw [ihr, ihr1] at h1
        linear_combination h1 - OMA.S_oeis_a366417.A006571 n * h2

end Multiplicativity

theorem OMA.solution : OMA.R_oeis_a366417_R1.H2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hcop
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [A006571_zero]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [A006571_one]
    have hm2 : 2 ≤ m := by omega
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    set k : ℕ := m.factorization p
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    have hk : 0 < k := hp.factorization_pos_of_dvd hm0 hp_dvd
    have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
    set m' : ℕ := m / p ^ k
    have hm_eq : m = p ^ k * m' := (Nat.mul_div_cancel' hpk_dvd).symm
    have hnd_m' : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm0
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
    have hm'_lt : m' < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hpk_gt1
    have hnd_n : ¬ p ∣ n := fun hpn => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd hpn)
    have hnd_mul : ¬ p ∣ m' * n := by
      intro hpm
      rcases hp.dvd_mul.mp hpm with h | h
      · exact hnd_m' h
      · exact hnd_n h
    have hcop' : m'.Coprime n := hcop.coprime_dvd_left ⟨p ^ k, by rw [hm_eq, mul_comm]⟩
    calc OMA.S_oeis_a366417.A006571 (m * n)
        = OMA.S_oeis_a366417.A006571 (p ^ k * (m' * n)) := by rw [hm_eq, mul_assoc]
      _ = OMA.S_oeis_a366417.A006571 (p ^ k) * OMA.S_oeis_a366417.A006571 (m' * n) :=
          A006571_prime_pow_mul hp k (m' * n) hnd_mul
      _ = OMA.S_oeis_a366417.A006571 (p ^ k) *
            (OMA.S_oeis_a366417.A006571 m' * OMA.S_oeis_a366417.A006571 n) := by
          rw [ih m' hm'_lt n hcop']
      _ = (OMA.S_oeis_a366417.A006571 (p ^ k) * OMA.S_oeis_a366417.A006571 m') *
            OMA.S_oeis_a366417.A006571 n := by ring
      _ = OMA.S_oeis_a366417.A006571 (p ^ k * m') * OMA.S_oeis_a366417.A006571 n := by
          rw [A006571_prime_pow_mul hp k m' hnd_m']
      _ = OMA.S_oeis_a366417.A006571 m * OMA.S_oeis_a366417.A006571 n := by rw [← hm_eq]
