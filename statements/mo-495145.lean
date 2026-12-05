import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Computability.Primrec.Basic

/-!
# Primitive recursive lower bounds for positive sine polynomials

Source: Lucio Tanzini, MathOverflow question 495145,
https://mathoverflow.net/questions/495145.
Credit: @francescog91

The denominator is positive, and the floor of the Euclidean norm is
taken in the natural numbers since the norm is nonnegative.
-/

namespace OMA.S_mo_495145

/-- Evaluate the first block of variables at the coordinates and the second at their sines. -/
noncomputable def sineEval {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p.eval₂ (Int.castRingHom ℝ) (Sum.elim (fun i => x i) (fun i => Real.sin (x i)))

theorem main :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ),
      (∀ x : EuclideanSpace ℝ (Fin n), 0 < sineEval p x) →
      ∃ g : ℕ → ℕ, Nat.Primrec g ∧ (∀ r : ℕ, 0 < g r) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), 1 / (g (Nat.floor ‖x‖) : ℝ) < sineEval p x := by
  sorry

end OMA.S_mo_495145
