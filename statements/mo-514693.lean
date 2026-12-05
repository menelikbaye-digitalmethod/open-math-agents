import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Hermitian square factorization over complex Laurent polynomial rings

Source: https://mathoverflow.net/questions/514693 (Ruser)
Credit: @OriRune

The question is the rank-at-least-two factorization for the invertible
Hermitian matrix G, not the preceding rank-one observation about idempotents.
-/

namespace OMA.S_mo_514693

open scoped ComplexOrder

/-- Laurent polynomials in `d` variables, with all exponent vectors integral. -/
abbrev Laurent (d : ℕ) := AddMonoidAlgebra ℂ (Fin d → ℤ)

noncomputable def evalLaurent {d : ℕ} (z : Fin d → ℂ) (p : Laurent d) : ℂ :=
  p.coeff.sum fun e c => c * ∏ i, z i ^ e i

noncomputable def starLaurent {d : ℕ} (p : Laurent d) : Laurent d :=
  p.coeff.sum fun e c => AddMonoidAlgebra.single (-e) (star c)

noncomputable def dagger {d s : ℕ} (A : Matrix (Fin s) (Fin s) (Laurent d)) :
    Matrix (Fin s) (Fin s) (Laurent d) :=
  fun i j => starLaurent (A j i)

theorem main :
    ∀ d s : ℕ, 0 < d → 2 ≤ s →
      ∀ G : Matrix (Fin s) (Fin s) (Laurent d),
        IsUnit G → dagger G = G →
        (∀ z : Fin d → ℂ, (∀ i, Complex.normSq (z i) = 1) →
          (G.map (evalLaurent z)).PosDef) →
        ∃ C : Matrix (Fin s) (Fin s) (Laurent d), IsUnit C ∧ G = dagger C * C := by
  sorry

end OMA.S_mo_514693
