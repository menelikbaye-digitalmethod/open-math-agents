import Mathlib

/-!
# Tropicalization does not commute with composition even without constant terms

Source: https://mathoverflow.net/questions/444617

The source already gives a counterexample with a constant term in the
inner polynomial. The identity fails even for complex polynomials with
strictly positive real nonzero coefficients and no constant terms, both
for the stated raw-coefficient maximum and for the log-modulus maximum.
The polynomial identity is a special case of the proposed rational one.
-/
namespace OMA.S_mo_444617

open Polynomial

def Height (w : ℂ → ℝ) (p : ℂ[X]) (x y : ℝ) : Prop :=
  IsGreatest {a | ∃ n : ℕ, p.coeff n ≠ 0 ∧ a = w (p.coeff n) + n * x} y

def Failure (w : ℂ → ℝ) (f g : ℂ[X]) : Prop :=
  ∃ y z t : ℝ, Height w g 0 y ∧ Height w f y z ∧ Height w (f.comp g) 0 t ∧ z ≠ t

theorem main : ∃ f g : ℂ[X], f.coeff 0 = 0 ∧ g.coeff 0 = 0 ∧
    (∀ p ∈ ({f, g} : Set ℂ[X]), ∀ n, p.coeff n ≠ 0 →
      0 < (p.coeff n).re ∧ (p.coeff n).im = 0) ∧
    Failure Complex.re f g ∧ Failure (fun c => Real.log ‖c‖) f g := by
  sorry

end OMA.S_mo_444617
