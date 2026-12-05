import OMAStatements.S_mo_342830
import Mathlib

open scoped MatrixGroups Real
open ModularForm EisensteinSeries UpperHalfPlane

theorem OMA.solution : type_of% @OMA.S_mo_342830.main := by
  intro n
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = -Complex.exp (-π) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, (τ : ℂ) = (1 + Complex.I) / 2 :=
    ⟨⟨(1 + Complex.I) / 2, by norm_num⟩, rfl⟩
  obtain ⟨γ, h00, h01, h10, h11⟩ : ∃ γ : SL(2, ℤ),
      γ 0 0 = 1 ∧ γ 0 1 = -1 ∧ γ 1 0 = 2 ∧ γ 1 1 = -1 :=
    ⟨⟨!![1, -1; 2, -1], by norm_num [Matrix.det_fin_two_of]⟩, rfl, rfl, rfl, rfl⟩
  have hr1 : ‖r‖ < 1 := by
    rw [hr, norm_neg, Complex.norm_exp]
    simp [Real.pi_pos]
  have hq : Complex.exp (2 * π * Complex.I * (τ : ℂ)) = r := by
    have e : 2 * π * Complex.I * ((1 + Complex.I) / 2) = π * Complex.I + -π := by
      linear_combination (π : ℂ) * Complex.I_sq
    rw [hτ, e, Complex.exp_add, Complex.exp_pi_mul_I, hr]
    ring
  have hq' : ∀ m : ℕ, Complex.exp (2 * π * Complex.I * m * τ) = r ^ m := by
    intro m
    rw [← hq, ← Complex.exp_nat_mul]
    ring_nf
  have hden : denom γ τ = Complex.I := by
    show (((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ) = Complex.I
    rw [h10, h11, hτ]
    push_cast
    ring
  have hfix : γ • τ = τ := by
    apply UpperHalfPlane.ext
    first
      | rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      | (rw [UpperHalfPlane.specialLinearGroup_apply]; show _ / _ = _)
    rw [div_eq_iff]
    · simp only [h00, h01, h10, h11, hτ, eq_intCast]
      push_cast
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    · intro h
      apply Complex.I_ne_zero
      simp only [h10, h11, hτ, eq_intCast] at h
      push_cast at h
      linear_combination h
  have ht : ∀ m : ℕ, m ≠ 0 → (OMA.S_mo_342830.term n m : ℂ) =
      -((m : ℂ) ^ (4 * n + 1) * r ^ m / (1 - r ^ m)) := by
    intro m hm
    have he := Complex.exp_ne_zero (m * π)
    have hp : r ^ m = (-1) ^ m / Complex.exp (m * π) := by
      rw [hr, neg_pow, ← Complex.exp_nat_mul, mul_neg, Complex.exp_neg, div_eq_mul_inv]
    have h1 : 1 - r ^ m ≠ 0 := sub_ne_zero.2 fun h => by
      have := pow_lt_one₀ (norm_nonneg r) hr1 hm
      rw [← norm_pow, ← h, norm_one] at this
      exact lt_irrefl _ this
    have h2 : Complex.exp (m * π) - (-1) ^ m = Complex.exp (m * π) * (1 - r ^ m) := by
      rw [hp, mul_sub, mul_one, mul_div_cancel₀ _ he]
    have h3 : (-1 : ℂ) ^ (m + 1) = -(r ^ m * Complex.exp (m * π)) := by
      rw [hp, div_mul_cancel₀ _ he, pow_succ, mul_neg_one]
    unfold OMA.S_mo_342830.term
    push_cast
    rw [h2, h3]
    field_simp <;> ring
  have hs : Summable (fun m : ℕ => (m : ℂ) ^ (4 * n + 1) * r ^ m / (1 - r ^ m)) := by
    refine Summable.of_norm_bounded ((summable_pow_mul_geometric_of_norm_lt_one (4 * n + 1)
      (show ‖‖r‖‖ < 1 by rwa [norm_norm])).mul_right (1 - ‖r‖)⁻¹) fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (by positivity) (sub_pos.2 hr1) ?_
    have h1 := norm_sub_norm_le (1 : ℂ) (r ^ m)
    rw [norm_one, norm_pow] at h1
    have h2 := pow_le_of_le_one (norm_nonneg r) hr1.le hm
    linarith
  have hsum : HasSum (fun k : ℕ => (OMA.S_mo_342830.term n (k + 1) : ℂ))
      (-∑' m : ℕ+, ((ArithmeticFunction.sigma (4 * n + 1) m : ℕ) : ℂ) * r ^ (m : ℕ)) := by
    have hsh : (∑' m : ℕ+, ((m : ℕ) : ℂ) ^ (4 * n + 1) * r ^ (m : ℕ) / (1 - r ^ (m : ℕ)))
        = ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (4 * n + 1) * r ^ (k + 1) / (1 - r ^ (k + 1)) :=
      (Equiv.pnatEquivNat.symm.tsum_eq fun m : ℕ+ =>
        ((m : ℕ) : ℂ) ^ (4 * n + 1) * r ^ (m : ℕ) / (1 - r ^ (m : ℕ))).symm
    rw [← tsum_pow_div_one_sub_eq_tsum_sigma hr1 (4 * n + 1), hsh,
      funext fun k => ht (k + 1) k.succ_ne_zero]
    exact ((summable_nat_add_iff 1).2 hs).hasSum.neg
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.mul_zero, Nat.zero_add] at hsum
    have hG : G2 τ = 2 * π := by
      have h := congrFun (G2_slash_action γ) τ
      rw [ModularForm.SL_slash_apply, hfix, hden, Pi.sub_apply] at h
      have hD : D2 γ τ = 4 * π := by
        unfold D2
        rw [h10, hden, div_eq_iff Complex.I_ne_zero]
        push_cast
        ring
      have hI : Complex.I ^ (-2 : ℤ) = -1 := by simp [zpow_neg, zpow_ofNat]
      rw [hD, hI] at h
      linear_combination (-1 / 2 : ℂ) * h
    have hS : (∑' m : ℕ+, ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ) * r ^ (m : ℕ))
        = 1 / 24 - 1 / (4 * π) := by
      first
        | have h := E2_eq_tsum_cexp τ
          simp only [E2, Pi.smul_apply, smul_eq_mul, hG, riemannZeta_two, hq, hq',
            zpow_natCast] at h
          linear_combination (norm := (field_simp <;> ring)) (1 / 24 : ℂ) * h
        | have h := G2_eq_tsum_cexp τ
          simp only [hG, riemannZeta_two, hq, hq', zpow_natCast] at h
          linear_combination (norm := (field_simp <;> ring)) (1 / (8 * (π : ℂ) ^ 2)) * h
        | have h := G2_q_exp τ
          simp only [hG, riemannZeta_two, hq, hq', zpow_natCast] at h
          linear_combination (norm := (field_simp <;> ring)) (1 / (8 * (π : ℂ) ^ 2)) * h
    convert hsum using 1
    rw [if_pos rfl, show -(4 * ((0 : ℕ) : ℂ) + 1) = -((1 : ℕ) : ℂ) by norm_num,
      riemannZeta_neg_nat_eq_bernoulli, hS,
      bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (1 + 1 : ℕ) ≠ 1),
      show (1 + 1 : ℕ) = 2 from rfl, bernoulli'_two]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have key : ∀ {Γ : Subgroup (GL (Fin 2) ℝ)} (f : ModularForm Γ ((4 * j + 6 : ℕ) : ℤ)),
        (γ : GL (Fin 2) ℝ) ∈ Γ → f τ = 0 := by
      intro Γ f hf
      have hm : (⇑f ∣[((4 * j + 6 : ℕ) : ℤ)] γ) τ = f τ :=
        congrFun (SlashInvariantFormClass.slash_action_eq f (γ : GL (Fin 2) ℝ) hf) τ
      have hI : Complex.I ^ (-((4 * j + 6 : ℕ) : ℤ)) = -1 := by
        rw [zpow_neg, zpow_natCast, show 4 * j + 6 = 4 * (j + 1) + 2 by ring, pow_add, pow_mul,
          Complex.I_pow_four, one_pow, one_mul, Complex.I_sq, inv_neg_one]
      rw [ModularForm.SL_slash_apply, hfix, hden, hI] at hm
      linear_combination (-1 / 2 : ℂ) * hm
    have h := EisensteinSeries.q_expansion_bernoulli (k := 4 * j + 6) (by omega)
      ⟨2 * j + 3, by omega⟩ τ
    rw [show 4 * j + 6 - 1 = 4 * (j + 1) + 1 by omega] at h
    simp only [hq, zpow_natCast] at h
    rw [key _ ?mem] at h
    case mem =>
      first
        | exact ⟨γ, rfl⟩
        | exact ⟨γ, by simp, rfl⟩
    have hB : (bernoulli (4 * j + 6) : ℂ) ≠ 0 := fun h0 => by
      rw [h0, div_zero, zero_mul, sub_zero] at h
      exact zero_ne_one h
    have hk0 : ((4 * j + 6 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hk : ((4 * j + 5 : ℕ) : ℂ) + 1 = ((4 * j + 6 : ℕ) : ℂ) := by
      push_cast
      ring
    convert hsum using 1
    rw [if_neg j.succ_ne_zero, Complex.ofReal_zero, add_zero,
      show -(4 * ((j + 1 : ℕ) : ℂ) + 1) = -((4 * j + 5 : ℕ) : ℂ) by push_cast; ring,
      riemannZeta_neg_nat_eq_bernoulli,
      Odd.neg_one_pow (show Odd (4 * j + 5) from ⟨2 * j + 2, by ring⟩),
      show 4 * j + 5 + 1 = 4 * j + 6 by ring, hk]
    generalize ((4 * j + 6 : ℕ) : ℂ) = K at h hk0 ⊢
    linear_combination (norm := (field_simp <;> ring))
      ((bernoulli (4 * j + 6) : ℂ) / (2 * K)) * h
