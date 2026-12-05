import OMAStatements.S_oeis_a370382
import Mathlib

-- Problem: A370382, Kurkov's conjecture R(n,0) = (n+1)! [x^(n+1)] B for B' = B + B^2 log B.
-- Upstream: formal-conjectures statements/oeis-a370382.lean:0 (declaration OMA.S_oeis_a370382.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `E_n = Sum_q R(n,q) y^q/q!`. The recurrence of the array says
`E_{n+1} = (F_n)'` with `F_n = E_n + y e^y E_n`, and `E_0 = e^y`. Put `phi = log B`; then
`phi(0) = 0`, `phi' B = B'`, so `phi' = 1 + B phi`, and `e^phi = B` (both solve `G' = G phi'`
with `G(0) = 1`). By the chain rule `(F_n(phi))' = E_{n+1}(phi) phi'
= E_{n+1}(phi) (1 + phi e^phi) = F_{n+1}(phi)`, and `F_0(phi) = B + phi B^2 = B'`.
Hence `F_n(phi) = B^(n+1)` (derivative), and the constant terms give
`R(n,0) = (n+1)! [x^(n+1)] B`. -/

namespace A370382Aux

open PowerSeries OMA.S_oeis_a370382

noncomputable def E (n : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun q => (R n q : ℚ) / (q.factorial : ℚ)

noncomputable def F (n : ℕ) : ℚ⟦X⟧ := E n + X * (E n * exp ℚ)

theorem egf_mul (f g : ℕ → ℚ) (n : ℕ) :
    coeff n ((PowerSeries.mk fun k => f k / (k.factorial : ℚ)) *
      (PowerSeries.mk fun k => g k / (k.factorial : ℚ))) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * f k * g (n - k)) / (n.factorial : ℚ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only
  simp only [coeff_mk]
  rw [Nat.cast_choose ℚ hk']
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  try ring

theorem hexp : exp ℚ = PowerSeries.mk fun k => (1 : ℚ) / (k.factorial : ℚ) := by
  ext k
  simp [coeff_exp]

theorem E0 : E 0 = exp ℚ := by
  rw [hexp]
  ext k
  simp [E, R]

theorem factE (n : ℕ) : E (n + 1) = derivative ℚ (F n) := by
  ext q
  have hm : coeff q (E n * exp ℚ) =
      (∑ k ∈ Finset.range (q + 1), (q.choose k : ℚ) * (R n k : ℚ) * 1) / (q.factorial : ℚ) := by
    rw [hexp]
    exact egf_mul (fun k => (R n k : ℚ)) (fun _ => (1 : ℚ)) q
  rw [F, coeff_derivative, map_add, coeff_succ_X_mul, hm]
  simp only [E, coeff_mk, R]
  push_cast
  rw [Nat.factorial_succ]
  push_cast
  have hf : (q.factorial : ℚ) ≠ 0 := by positivity
  have hq : ((q : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  try ring

theorem cc_subst {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (f : ℚ⟦X⟧) :
    constantCoeff (f.subst a : ℚ⟦X⟧) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_subst' (HasSubst.of_constantCoeff_zero' ha), finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow hd]

theorem solve : ∀ B : PowerSeries ℚ, B.constantCoeff = 1 →
    PowerSeries.derivative (R := ℚ) B = B + B ^ 2 * PowerSeries.logOf B →
    ∀ n : ℕ, (R n 0 : ℚ) = ((n + 1).factorial : ℚ) * PowerSeries.coeff (n + 1) B := by
  intro B hB hODE n
  obtain ⟨φ, hφ⟩ : ∃ φ : ℚ⟦X⟧, φ = logOf B := ⟨_, rfl⟩
  rw [← hφ] at hODE
  have hφ0 : constantCoeff φ = 0 := by rw [hφ]; exact constantCoeff_logOf hB
  have hA : HasSubst φ := HasSubst.of_constantCoeff_zero' hφ0
  have hB1 : constantCoeff (B - 1) = 0 := by rw [map_sub, map_one, hB, sub_self]
  have hA1 : HasSubst (B - 1) := HasSubst.of_constantCoeff_zero' hB1
  have hBne : B ≠ 0 := by
    intro h
    rw [h, map_zero] at hB
    exact zero_ne_one hB
  have hdφ : derivative ℚ φ * B = derivative ℚ B := by
    have hmk : (PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) =
        PowerSeries.mk fun n => (-1 : ℚ) ^ n := by
      ext n
      simp
    have h1 : derivative ℚ φ =
        (PowerSeries.mk fun n => (-1 : ℚ) ^ n).subst (B - 1) * derivative ℚ B := by
      rw [hφ, logOf_eq, derivative_subst hA1, deriv_log, hmk, map_sub,
        Derivation.map_one_eq_zero, sub_zero]
    have h2 : (1 + X) * (PowerSeries.mk fun n => (-1 : ℚ) ^ n) = 1 := by
      ext n
      rcases n with _ | m
      · rw [add_mul, one_mul, map_add, coeff_zero_X_mul, coeff_mk, coeff_one, if_pos rfl]
        simp
      · rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one,
          if_neg (Nat.succ_ne_zero m), pow_succ]
        ring
    have h3 := congrArg (substAlgHom (R := ℚ) hA1) h2
    simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h3
    rw [h1]
    linear_combination (derivative ℚ B) * h3
  have hdφ2 : derivative ℚ φ = 1 + B * φ := by
    apply mul_right_cancel₀ hBne
    rw [hdφ, hODE]
    ring
  have hG : ((exp ℚ).subst φ : ℚ⟦X⟧) = B := by
    obtain ⟨G, hGdef⟩ : ∃ G : ℚ⟦X⟧, G = (exp ℚ).subst φ := ⟨_, rfl⟩
    rw [← hGdef]
    have hdG : derivative ℚ G = G * derivative ℚ φ := by
      rw [hGdef, derivative_subst hA, derivative_exp]
    have hG0 : constantCoeff G = 1 := by rw [hGdef, cc_subst hφ0, constantCoeff_exp]
    have hBinv : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B (by rw [hB]; exact one_ne_zero)
    have hQ : G * B⁻¹ = 1 := by
      apply derivative.ext
      · rw [Derivation.leibniz, derivative_inv', hdG, ← hdφ, Derivation.map_one_eq_zero,
          smul_eq_mul, smul_eq_mul]
        linear_combination (-(G * B⁻¹ * derivative ℚ φ)) * hBinv
      · rw [map_mul, constantCoeff_inv, hG0, hB, map_one]
        norm_num
    linear_combination (-G) * hBinv + B * hQ
  have hFs : ∀ m, ((F m).subst φ : ℚ⟦X⟧) =
      (E m).subst φ + φ * ((E m).subst φ * B) := by
    intro m
    rw [F, ← coe_substAlgHom (R := ℚ) hA, map_add, map_mul, map_mul, substAlgHom_X,
      coe_substAlgHom, hG]
  have key : ∀ m, derivative ℚ ((F m).subst φ : ℚ⟦X⟧) = (F (m + 1)).subst φ := by
    intro m
    rw [derivative_subst hA, ← factE m, hFs (m + 1), hdφ2]
    ring
  have hD : ∀ m, ((F m).subst φ : ℚ⟦X⟧) = (derivative ℚ)^[m + 1] B := by
    intro m
    induction m with
    | zero =>
      rw [hFs 0, E0, hG, zero_add, Function.iterate_one, hODE]
      ring
    | succ k ih =>
      rw [← key k, ih, ← Function.iterate_succ_apply' (derivative ℚ)]
  have h1 := congrArg constantCoeff (hD n)
  rw [cc_subst hφ0, constantCoeff_iterate_derivative] at h1
  have hF0 : constantCoeff (F n) = (R n 0 : ℚ) := by
    rw [F, map_add, map_mul, constantCoeff_X, zero_mul, add_zero,
      ← coeff_zero_eq_constantCoeff_apply, E, coeff_mk]
    simp
  rw [← h1, hF0]

end A370382Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a370382.main := A370382Aux.solve
