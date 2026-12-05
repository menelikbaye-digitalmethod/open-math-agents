import Mathlib

/-! Source: https://mathoverflow.net/questions/226289 -/

namespace OMA.S_mo_226289

open Polynomial MvPolynomial
open scoped Polynomial

/-- The full coordinate multiset is encoded by the monic polynomial with its
negatives as roots. Formal monic division removes a chosen coordinate, and
Vieta's formula then supplies the elementary symmetric values of the others. -/
noncomputable def complementCoeffs {n : ℕ} (x : Fin (n + 1) → ℂ) (j : Fin n) : ℂ[X] :=
  let F : ℂ[X][X] := ∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (Polynomial.C (x i)))
  let Q := F /ₘ (Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X]))
  Q.coeff (n - (j.val + 1))

/-- All permutation equations of a polynomial symmetric in the nondistinguished
coordinates can be replaced by a single divisibility test in one variable.
The product in this test takes each distinct coordinate just once. -/
theorem main :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℂ[X]), p.IsSymmetric →
      ∃ q : MvPolynomial (Fin n) ℂ[X], ∀ x : Fin (n + 1) → ℂ,
        (∀ σ : Equiv.Perm (Fin (n + 1)),
          Polynomial.eval (x (σ 0))
            (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) = 0) ↔
        (∏ z ∈ Finset.univ.image x, (Polynomial.X - Polynomial.C z)) ∣
          MvPolynomial.eval (complementCoeffs x) q := by sorry

end OMA.S_mo_226289
