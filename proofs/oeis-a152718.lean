import OMAStatements.S_oeis_a152718

namespace OMA.A152718

open Finset PowerSeries S_oeis_a152718

private noncomputable def d : ℚ⟦X⟧ := 1 + X + X^2
private noncomputable def p : ℚ⟦X⟧ := 1 - 2 * X + X^2 - 2 * X^3 + X^4 - X^5

private theorem dk : d * kernel = X := by
  have hi := PowerSeries.mul_inv_cancel d (by simp [d])
  change d * (X * d⁻¹) = X
  rw [mul_left_comm, hi, mul_one]

private theorem hsubst : HasSubst kernel := by
  simp [HasSubst, ← constantCoeff.eq_def, kernel]

private noncomputable def state (h : ℕ) : ℚ⟦X⟧ := mk (fun n => descendants n h)

private theorem state_eq (h : ℕ) :
    state h = 1 + X * children state h := by
  ext (_ | n)
  · simp [state, coeff_zero_eq_constantCoeff_apply, descendants]
  · simp [state, children, descendants, coeff_succ_X_mul]

-- Polynomial numerators for the state series after substitution.
private noncomputable def numerator : ℕ → ℚ⟦X⟧
  | 0 => d * (1 - X - X^3)
  | 1 => d^2 * (1-X)
  | 2 => d^2
  | n+3 => d^3 * (1+X)^n

private theorem numerator_eq (h : ℕ) :
    d * numerator h = d * p + X * children numerator h := by
  induction h with
  | zero => simp [children, numerator, d, p]; ring
  | succ h ih =>
    have step : d * (numerator (h+1) - numerator h) =
        X * (children numerator (h+1) - children numerator h) := by
      simp only [children, sum_range_succ]
      rcases h with _ | _ | _ | h
      rotate_left 3
      · rw [show min (h+3) 3 = 3 by omega, show min (h+3+1) 3 = 3 by omega]
        simp only [numerator, d, pow_succ (1 + X : ℚ⟦X⟧)]
        ring
      all_goals norm_num [numerator, d]; ring
    linear_combination ih + step

private theorem unique_state (q : ℕ → ℚ⟦X⟧)
    (hq : ∀ h, d * q h = X * children q h) (h : ℕ) : q h = 0 := by
  have vanish (n : ℕ) : ∀ h, coeff n (q h) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      have hh := congrArg (coeff n) (hq h)
      cases n with
      | zero =>
        simpa [d, coeff_zero_eq_constantCoeff_apply] using hh
      | succ n =>
        simp only [d, add_mul, one_mul, map_add, coeff_succ_X_mul, children,
          map_sum, coeff_X_pow_mul'] at hh
        have ht : (if 1 ≤ n then coeff (n-1) (q h) else 0) = 0 := by
          split_ifs
          exacts [ih _ (by omega) h, rfl]
        simpa [ht, ih n (Nat.lt_succ_self n)] using hh
  exact PowerSeries.ext (fun n => by simpa using vanish n h)

private theorem state_subst (h : ℕ) :
    p * (state h).subst kernel = numerator h := by
  let u : ℕ → ℚ⟦X⟧ := fun i => (state i).subst kernel
  have hu (i : ℕ) : d * u i = d + X * children u i := by
    have e := congrArg (substAlgHom hsubst) (state_eq i)
    have eu : u i = 1 + kernel * children u i := by
      simp [children, substAlgHom_X] at e
      simpa [u, children, coe_substAlgHom] using e
    rw [eu, mul_add, mul_one, ← mul_assoc, dk]
  let q : ℕ → ℚ⟦X⟧ := fun i => p * u i - numerator i
  have hq (i : ℕ) : d * q i = X * children q i := by
    have hc : children q i = p * children u i - children numerator i := by
      simp [q, children, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
      ring
    rw [hc]
    dsimp [q]
    linear_combination p * hu i - numerator_eq i
  exact sub_eq_zero.mp (unique_state q hq h)

private theorem g_eq : g = 1 + X * state 0 := by
  ext (_ | n)
  · simp [g, state, coeff_zero_eq_constantCoeff_apply, permCount]
  · simp [g, state, permCount, coeff_succ_X_mul]

private theorem generating :
    p * (g.subst kernel - 1) = X * (1 - X - X^3) := by
  have e := congrArg (substAlgHom hsubst) g_eq
  have eg : g.subst kernel = 1 + kernel * (state 0).subst kernel := by
    simp [substAlgHom_X] at e
    simpa [coe_substAlgHom] using e
  rw [eg, add_sub_cancel_left, mul_left_comm, state_subst, numerator, ← mul_assoc,
    mul_comm kernel d, dk]

private theorem recurrence : p * (f - 1) = X * (1 - X - X^3) := by
  have lhs : p * (f - 1) =
      (f - 1) - X^1 * ((f - 1) + (f - 1)) + X^2 * (f - 1) -
      X^3 * ((f - 1) + (f - 1)) + X^4 * (f - 1) - X^5 * (f - 1) := by unfold p; ring
  rw [lhs, show (X : ℚ⟦X⟧) * (1 - X - X^3) = X - X^2 - X^4 by ring]
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | n
  all_goals
    norm_num [coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one, f, a]
  simp (disch := omega)
  ring

theorem result : Statement := by
  have hp : p ≠ 0 := fun e => by simpa [p] using congrArg constantCoeff e
  have he : g.subst kernel = f :=
    sub_left_injective (b := (1 : ℚ⟦X⟧)) (mul_left_cancel₀ hp (generating.trans recurrence.symm))
  exact ⟨he, by have hr := recurrence; unfold p at hr; linear_combination -hr⟩

end OMA.A152718

theorem OMA.solution : type_of% @OMA.S_oeis_a152718.main := OMA.A152718.result
