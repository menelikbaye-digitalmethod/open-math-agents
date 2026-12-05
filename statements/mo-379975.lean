import Mathlib

/-!
# How to write down an explicit equation of given degree yielding a smooth hypersurface in a projective space?
Source: https://mathoverflow.net/questions/379975
Credit: @Aryan-Poonacha
Can we explicitly write down an equation defining a smooth hypersurface $X_d⊂\mathbb P^n_F$ of degree d ?
Yes. There was no accepted answer when I read the question and displayed
comments on 2026-11-29 UTC. The question gives the Fermat equation. For p
dividing d, lefuneste (2020-12-30) credits Ofer Gabber with the equation
from Katz cited by alpoge (2020-12-29). I reverse the coordinate order.
SashaP also pointed to Poonen (2020-12-29). Only the Lean formalization of
the answer is this submission's own. No further ask is omitted.

The equation is P = 0 in homogeneous coordinates. Smoothness is expressed by the
projective hypersurface Jacobian criterion at geometric points over an algebraic closure.
-/

namespace OMA.S_mo_379975

open scoped BigOperators

theorem main : ∀ (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (d n : ℕ), 0 < d → 0 < n →
    let P : MvPolynomial (Fin (n + 1)) F :=
      if p ∣ d then
        MvPolynomial.X (R := F) (Fin.last n) ^ d +
          ∑ i : Fin n, MvPolynomial.X (R := F) i.castSucc ^ (d - 1) * MvPolynomial.X (R := F) i.succ
      else
        ∑ i : Fin (n + 1), MvPolynomial.X (R := F) i ^ d
    P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ x : Fin (n + 1) → AlgebraicClosure F, x ≠ 0 →
        MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x P = 0 →
          ∃ i : Fin (n + 1),
            MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x
              (MvPolynomial.pderiv i P) ≠ 0 := by
  sorry

end OMA.S_mo_379975
