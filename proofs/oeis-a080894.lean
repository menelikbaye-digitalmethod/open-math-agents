import OMAStatements.S_oeis_a080894
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Mathar’s recurrence follows by differentiating exp(x M(x)) three times
with the Euler operator and using t = x (1+t+t²) for t = x M(x). -/

open PowerSeries
open scoped PowerSeries
namespace MotzkinRecurrence
noncomputable section
private abbrev E : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

private theorem E_X : E X = X := by simp [E, Derivation.smul_apply, smul_eq_mul]

private theorem euler_exp {exponent : ℚ⟦X⟧} (hz : constantCoeff exponent = 0) :
    E ((exp ℚ).subst exponent) = E exponent * (exp ℚ).subst exponent := by
  simpa [E, Derivation.smul_apply, smul_eq_mul, derivative_subst (HasSubst.of_constantCoeff_zero' hz),
    derivative_exp, mul_comm, mul_left_comm, mul_assoc]

private def q (t : ℚ⟦X⟧) := 1+t+t^2
private def v (t : ℚ⟦X⟧) := 1-t^2
private def u (t : ℚ⟦X⟧) := t*q t

private theorem velocity {exponent : ℚ⟦X⟧} (motzkin_equation : exponent = X*q exponent) : v exponent * E exponent = u exponent := by
  let t := exponent
  have ht : X * q t = t := motzkin_equation.symm
  have hd := congrArg E ht
  simp only [Derivation.leibniz, q, map_add, Derivation.map_one_eq_zero,
    Derivation.leibniz_pow, E_X, smul_eq_mul, nsmul_eq_mul] at hd
  norm_num at hd
  change X * (E t + 2 * (t * E t)) + (1+t+t^2) * X = E t at hd
  change v t * E t = u t
  unfold v u
  unfold q at *
  linear_combination -(1+t+t^2)*hd + ((1+2*t)*E t + 1+t+t^2)*ht

private def du (t : ℚ⟦X⟧) := 1+2*t+3*t^2
private def r (t : ℚ⟦X⟧) := t^5 + 2*t^4 - 5*t^2 - 3*t - 1
private def p₂ (t : ℚ⟦X⟧) := -(u t * r t)
private def dp₂ (t : ℚ⟦X⟧) := -(du t * r t + u t * (5*t^4+8*t^3-10*t-3))
private def p₃ (t : ℚ⟦X⟧) :=
  u t * (t^10+5*t^9+5*t^8-14*t^7-29*t^6-8*t^5+46*t^4+56*t^3+36*t^2+9*t+1)

private theorem deriv_u (D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (t : ℚ⟦X⟧) :
    D (u t) = du t * D t := by
  simp [u, q, du, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul]
  ring

private theorem deriv_p₂ (D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (t : ℚ⟦X⟧) :
    D (p₂ t) = dp₂ t * D t := by
  have hc (m : ℕ) : D (m : ℚ⟦X⟧) = 0 := D.map_natCast m
  have h₂ : D 2 = 0 := hc 2
  have h₃ : D 3 = 0 := hc 3
  have h₅ : D 5 = 0 := hc 5
  simp [p₂, dp₂, r, deriv_u, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
    h₂, h₃, h₅]
  ring

/-- Differentiate V^(k+1)Y = P F with the Euler derivation.
Here V = 1−t², V E(t) = U, and E(F) = E(t)F. -/
private theorem lift_deriv (D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (k : ℕ)
    (t f y p dp : ℚ⟦X⟧) (ht : v t * D t = u t) (hf : D f = D t * f)
    (hy : v t^(k+1) * y = p * f) (hp : D p = dp * D t) :
    v t^(k+3) * D y =
      (u t * (v t*(dp+p) + 2*((k:ℚ⟦X⟧)+1)*t*p)) * f := by
  have hv : D (v t) = -(2*t*D t) := by
    simp [v, smul_eq_mul, nsmul_eq_mul, mul_assoc]
  calc
    _ = v t^2 * D (v t^(k+1) * y) -
        ((k:ℚ⟦X⟧)+1)*v t*D (v t)*(v t^(k+1)*y) := by
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      simp only [pow_succ (v t) k, pow_add (v t) k 3]
      ring
    _ = (v t * D t) * (v t*(dp+p) + 2*((k:ℚ⟦X⟧)+1)*t*p) * f := by
      rw [hy, Derivation.leibniz, hf, hp, hv]
      simp only [smul_eq_mul]
      ring
    _ = _ := by rw [ht]

private theorem euler_powers (exponent F : ℚ⟦X⟧)
    (velocity : v exponent * E exponent = u exponent) (euler_exp : E F = E exponent*F) :
    (v exponent * E F = u exponent * F) ∧
    (v exponent^3 * E (E F) = p₂ exponent * F) ∧
    (v exponent^5 * E (E (E F)) = p₃ exponent * F) := by
  let t := exponent
  have h₁ : v t * E F = u t * F := by
    rw [euler_exp, ← mul_assoc, velocity]
  have h₂ := lift_deriv E 0 t F (E F) (u t) (du t) velocity euler_exp (by simpa using h₁) (deriv_u E t)
  have g₂ : v t^3 * E (E F) = p₂ t * F := by
    rw [h₂]
    simp only [p₂, r, u, du, q, v, Nat.cast_zero]
    ring
  have h₃ := lift_deriv E 2 t F (E (E F)) (p₂ t) (dp₂ t) velocity euler_exp g₂ (deriv_p₂ E t)
  refine ⟨h₁, g₂, ?_⟩
  change v t^5 * E (E (E F)) = p₃ t * F
  rw [h₃]
  simp only [p₃, p₂, dp₂, r, u, du, q, v, Nat.cast_ofNat]
  ring

/-- The differential equation, grouped by powers of X for coefficient extraction. -/
private def lhs (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (C 3 * E f - C 2 * E (E f)) +
  X * (-f + C 3 * E f + C 3 * E (E f) - C 2 * E (E (E f))) +
  X^2 * (C 9 * E f + C 14 * E (E f) + C 4 * E (E (E f))) +
  X^3 * (C 15 * E f + C 21 * E (E f) + C 6 * E (E (E f)))

private theorem differential_equation (exponent F : ℚ⟦X⟧)
    (motzkin_equation : exponent = X*q exponent) (exponent_zero : constantCoeff exponent = 0)
    (hf : E F = E exponent * F) : lhs F = 0 := by
  let t := exponent
  let c₀ := 3*(v t)^4*u t - 2*(v t)^2*p₂ t
  let c₁ := -(v t)^5 + 3*(v t)^4*u t + 3*(v t)^2*p₂ t - 2*p₃ t
  let c₂ := 9*(v t)^4*u t + 14*(v t)^2*p₂ t + 4*p₃ t
  let c₃ := 15*(v t)^4*u t + 21*(v t)^2*p₂ t + 6*p₃ t
  have ht : X * q t = t := motzkin_equation.symm
  have hq : q t ≠ 0 := by
    intro h
    have := congrArg (constantCoeff) h
    simp [q, t, exponent_zero] at this
  have hv : v t ≠ 0 := by
    intro h
    have := congrArg (constantCoeff) h
    simp [v, t, exponent_zero] at this
  have cert : c₀ + X*c₁ + X^2*c₂ + X^3*c₃ = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hq)
    rw [mul_zero]
    calc
      _ = (q t)^3*c₀ + (X*q t)*(q t)^2*c₁ + (X*q t)^2*q t*c₂ + (X*q t)^3*c₃ := by ring
      _ = 0 := by
        rw [ht]
        dsimp only [c₀,c₁,c₂,c₃,p₃,p₂,r,u,v,q]
        ring
  obtain ⟨h₁,h₂,h₃⟩ := euler_powers exponent F (velocity motzkin_equation) hf
  change v t * E F = u t * F at h₁
  change v t^3 * E (E F) = p₂ t * F at h₂
  change v t^5 * E (E (E F)) = p₃ t * F at h₃
  apply mul_left_cancel₀ (pow_ne_zero 5 hv)
  rw [mul_zero]
  calc
    _ = (c₀ + X*c₁ + X^2*c₂ + X^3*c₃) * F := by
      simp only [lhs, c₀, c₁, c₂, c₃, map_ofNat]
      linear_combination
        ((15*X^3+9*X^2+3*X+3)*(v t)^4) * h₁ +
        ((21*X^3+14*X^2+3*X-2)*(v t)^2) * h₂ +
        (6*X^3+4*X^2-2*X) * h₃
    _ = 0 := by rw [cert, zero_mul]

private theorem coeff_euler (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (E f) = n * coeff n f := by
  change coeff n (X * (d⁄dX ℚ f)) = _
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]

end
end MotzkinRecurrence

open MotzkinRecurrence OMA.S_oeis_a080894

theorem OMA.solution : type_of% @OMA.S_oeis_a080894.main := by
  intro M hm n hn
  let exponent : ℚ⟦X⟧ := X*M
  have he : exponent = X*q exponent := by
    dsimp only [exponent,q]
    linear_combination X*hm
  have hz : constantCoeff exponent = 0 := by simp [exponent]
  have de := differential_equation exponent ((exp ℚ).subst exponent) he hz (euler_exp hz)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 k]
  rw [show k+3-1 = k+2 by omega, show k+3-2 = k+1 by omega, show k+3-3 = k by omega]
  have h := congrArg (coeff (k+3)) de
  have shift₁ (f : ℚ⟦X⟧) : coeff (k+3) (X*f) = coeff (k+2) f := by
    simpa only [pow_one] using coeff_X_pow_mul f 1 (k+2)
  have shift₂ (f : ℚ⟦X⟧) : coeff (k+3) (X^2*f) = coeff (k+1) f :=
    coeff_X_pow_mul f 2 (k+1)
  have shift₃ (f : ℚ⟦X⟧) : coeff (k+3) (X^3*f) = coeff k f := coeff_X_pow_mul f 3 k
  simp only [lhs, map_add, map_sub, map_neg, shift₁, shift₂, shift₃, coeff_C_mul,
    coeff_euler, map_zero] at h
  simp only [a, exponent, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add,
    Nat.cast_ofNat] at h ⊢
  linear_combination (((k:ℚ)+2)*(k+1)*(k.factorial:ℚ)) * h

