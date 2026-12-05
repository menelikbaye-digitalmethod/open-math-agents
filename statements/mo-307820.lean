import Mathlib

/-!
# On a real part of a series with complex numbers

Source: https://mathoverflow.net/questions/307820
Credit: @marcusbuffett
-/

namespace OMA.S_mo_307820

open scoped BigOperators

open Polynomial

noncomputable def rootMultiset (P : ℂ[X]) : Multiset ℂ :=
  (X ^ P.natDegree + C (‖P.coeff 0‖ : ℂ)).roots

noncomputable def weightedPolynomial (P : ℂ[X]) : ℂ[X] :=
  ((rootMultiset P).map fun w => C (w / (w - 1) ^ 2) * P.comp (C w * X)).sum

noncomputable def objective (P : ℂ[X]) (z : ℂ) : ℝ :=
  (((rootMultiset P).map fun w => P.eval (z * w) * w / (w - 1) ^ 2).sum).re

noncomputable def criticalPolynomial (Q : ℂ[X]) : ℂ[X] :=
  let p := X * Q.derivative
  let d := p.natDegree
  X ^ d * p - p.sum fun k c => monomial (d - k) (star c)

noncomputable def candidates (Q : ℂ[X]) : Finset ℂ := by
  classical
  exact if criticalPolynomial Q = 0 then {1}
    else (criticalPolynomial Q).roots.toFinset.filter fun z => ‖z‖ = 1

-- The least value on the unit circle can be computed from a finite list of roots.
theorem main : ∀ P : ℂ[X], P ≠ 0 → (∀ z, P.IsRoot z → ‖z‖ ≤ 1) →
    ∃ z ∈ candidates (weightedPolynomial P),
      IsLeast (objective P '' {w | ‖w‖ = 1}) (objective P z) ∧
      ∀ w ∈ candidates (weightedPolynomial P), objective P z ≤ objective P w := by
  sorry

end OMA.S_mo_307820
