import OMAStatements.S_mo_417010
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MvPowerSeries OMA.S_mo_417010

-- The filtration by degree in z is insensitive to differentiation in u.
private def Vanishes (n : ℕ) (f : Series) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d 1 < n → coeff d f = 0

private theorem vanish_add {n : ℕ} {f g : Series} (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f + g) := by
  intro d hd
  rw [map_add, hf d hd, hg d hd, add_zero]

private theorem vanish_mul {n : ℕ} {f : Series} (hf : Vanishes n f) (g : Series) :
    Vanishes n (g * f) := by
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := congrArg (fun a : Fin 2 →₀ ℕ => a 1) hsum
  rw [Finsupp.add_apply] at h1
  rw [hf p.2 (by omega), mul_zero]

private theorem vanish_shift {n : ℕ} {f : Series} (hf : Vanishes n f) :
    Vanishes (n + 1) (Z * f) := by
  intro d hd
  change coeff d (monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) * f) = 0
  rw [coeff_monomial_mul]
  split
  next hle =>
    have hpos : 1 ≤ d 1 := by simpa using hle (1 : Fin 2)
    rw [hf, mul_zero]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    omega
  next => rfl

private theorem vanish_du {n : ℕ} {f : Series} (hf : Vanishes n f) :
    Vanishes n (pderiv ℚ 0 f) := by
  intro d hd
  rw [coeff_pderiv, hf, zero_mul]
  simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hd

private noncomputable def T (f : Series) : Series := 2 * Z ^ 3 * pderiv ℚ 1 f

private theorem vanish_T {n : ℕ} {f : Series} (hf : Vanishes n f) : Vanishes n (T f) := by
  cases n with
  | zero => exact fun _ hd => (Nat.not_lt_zero _ hd).elim
  | succ n =>
    have hd : Vanishes n (pderiv ℚ 1 f) := by
      intro d h
      rw [coeff_pderiv, hf, zero_mul]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    have hh := vanish_mul (vanish_shift (vanish_shift (vanish_shift hd))) (2 : Series)
    rw [show T f = 2 * (Z * (Z * (Z * pderiv ℚ 1 f))) by unfold T; ring]
    exact fun d h => hh d (by omega)

private theorem zero_of_fixed (A f : Series) (F : Series → Series)
    (hF : ∀ n, Vanishes n f → Vanishes n (F f))
    (h : f = Z * (A * f + F f)) : f = 0 := by
  have hv (n : ℕ) : Vanishes n f := by
    induction n with
    | zero => exact fun _ hd => (Nat.not_lt_zero _ hd).elim
    | succ n ih =>
      have hh := vanish_shift (vanish_add (vanish_mul ih A) (hF n ih))
      exact fun d hd => (congrArg (coeff d) h).trans (hh d hd)
  ext d
  rw [map_zero]
  exact hv (d 1 + 1) d (Nat.lt_succ_self _)

private theorem partials_commute (f : Series) :
    pderiv ℚ 0 (pderiv ℚ 1 f) = pderiv ℚ 1 (pderiv ℚ 0 f) := by
  ext d
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
  rw [add_right_comm d (Finsupp.single (0 : Fin 2) 1) (Finsupp.single 1 1)]
  ring

private theorem deriv_U : pderiv ℚ 0 U = 1 := pderiv_X_self
private theorem deriv_Z : pderiv ℚ 0 Z = 0 := pderiv_X_of_ne (by decide)
private theorem T_U : T U = 0 := by
  unfold T U
  rw [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
private theorem T_Z : T Z = 2 * Z ^ 3 := by
  unfold T
  rw [show pderiv ℚ 1 Z = 1 from pderiv_X_self, mul_one]
private theorem T_mul (f g : Series) : T (f * g) = f * T g + g * T f := by
  simp only [T, Derivation.leibniz, smul_eq_mul]
  ring
private theorem T_add (f g : Series) : T (f + g) = T f + T g := by
  simp [T, mul_add]
private theorem T_sub (f g : Series) : T (f - g) = T f - T g := by
  simp [T, mul_sub]

private theorem deriv_T (f : Series) : pderiv ℚ 0 (T f) = T (pderiv ℚ 0 f) := by
  have htwo : pderiv ℚ 0 (2 : Series) = 0 := by
    simpa using (pderiv ℚ (0 : Fin 2)).map_natCast 2
  simp [T, smul_eq_mul, htwo, deriv_Z, partials_commute]

theorem OMA.solution : type_of% @OMA.S_mo_417010.main := by
  intro L₁ L₂ h₁ h₂
  let D := pderiv ℚ (0 : Fin 2)
  have h₂' : L₂ = U * Z + Z ^ 2 + Z * L₂ ^ 2 + Z * T L₂ := by
    unfold T
    linear_combination h₂
  have hD : D L₂ = Z + 2 * Z * L₂ * D L₂ + Z * T (D L₂) := by
    have h := congrArg D h₂'
    dsimp only [D] at h ⊢
    simp only [map_add, pow_two, Derivation.leibniz, smul_eq_mul, deriv_U, deriv_Z,
      deriv_T, mul_zero, mul_one, add_zero, zero_add] at h
    linear_combination h
  have hT : Z + T L₂ = Z + 2 * Z * L₂ * (Z + T L₂) + Z * T (Z + T L₂) := by
    have h := congrArg T h₂'
    simp only [T_add, pow_two, T_mul, T_U, T_Z, mul_zero, add_zero] at h
    rw [T_add, T_Z]
    linear_combination h - 2 * Z ^ 2 * h₂'
  have hfix : D L₂ - (Z + T L₂) =
      Z * ((2 * L₂) * (D L₂ - (Z + T L₂)) + T (D L₂ - (Z + T L₂))) := by
    rw [T_sub]
    linear_combination hD - hT
  have hrel : D L₂ = Z + T L₂ := sub_eq_zero.mp
    (zero_of_fixed (2 * L₂) _ T (fun _ => vanish_T) hfix)
  have h₂'' : L₂ = U * Z + Z * L₂ ^ 2 + Z * D L₂ := by
    rw [hrel]
    linear_combination h₂'
  have hfix' : L₁ - L₂ = Z * ((L₁ + L₂) * (L₁ - L₂) + D (L₁ - L₂)) := by
    rw [map_sub]
    change L₁ = _ + _ + _ * D L₁ at h₁
    linear_combination h₁ - h₂''
  exact sub_eq_zero.mp (zero_of_fixed (L₁ + L₂) _ D (fun _ => vanish_du) hfix')
