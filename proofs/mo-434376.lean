import OMAStatements.S_mo_434376

namespace OMA.D_mo_434376

open MvPowerSeries

abbrev P := MvPowerSeries (Fin 2) ℚ

/-- Multiply the coefficient of `x^n` by `n 0`: the Euler derivation `x₀ ∂/∂x₀`. -/
noncomputable def eL : P →ₗ[ℚ] P where
  toFun f := fun n => (n 0 : ℚ) * f n
  map_add' f g := by
    funext n; show (n 0 : ℚ) * (f n + g n) = (n 0 : ℚ) * f n + (n 0 : ℚ) * g n; ring
  map_smul' c f := by
    funext n; show (n 0 : ℚ) * (c * f n) = c * ((n 0 : ℚ) * f n); ring

theorem eL_coeff (f : P) (n : Fin 2 →₀ ℕ) : coeff n (eL f) = (n 0 : ℚ) * coeff n f := rfl

noncomputable def eD : Derivation ℚ P P :=
  Derivation.mk' eL fun a b => by
    ext n
    rw [eL_coeff, smul_eq_mul, smul_eq_mul, map_add, mul_comm b, coeff_mul, coeff_mul, coeff_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [eL_coeff, eL_coeff, ← hp', Finsupp.add_apply, Nat.cast_add]
    ring

theorem eD_coeff (f : P) (n : Fin 2 →₀ ℕ) : coeff n (eD f) = (n 0 : ℚ) * coeff n f := rfl

theorem eD_ne : eD ≠ 0 := by
  intro h
  have := congrArg (fun D : Derivation ℚ P P => coeff (Finsupp.single 0 1) (D (X 0))) h
  simp only [eD_coeff, Derivation.zero_apply, map_zero, coeff_X, if_true,
    Finsupp.single_eq_same] at this
  norm_num at this

end OMA.D_mo_434376

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434376.main) := by
  intro h
  obtain ⟨g, k, hg, hk, hk0⟩ := h ℚ OMA.D_mo_434376.eD OMA.D_mo_434376.eD_ne
  apply hk0
  ext n
  have e1 : MvPowerSeries.coeff n k = (n 0 : ℚ) * MvPowerSeries.coeff n g := by
    rw [← hg]; rfl
  have e2 : (n 0 : ℚ) * MvPowerSeries.coeff n k = 0 := by
    have := congrArg (MvPowerSeries.coeff n) hk
    rw [OMA.D_mo_434376.eD_coeff, (MvPowerSeries.coeff n).map_zero] at this
    exact this
  rw [(MvPowerSeries.coeff n).map_zero]
  rcases eq_or_ne (n 0 : ℚ) 0 with h0 | h0
  · rw [e1, h0, zero_mul]
  · exact (mul_eq_zero.1 e2).resolve_left h0
