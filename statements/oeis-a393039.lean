import Mathlib

/-!
# Maximum Mahler measure of {-1,0,1}-polynomials (OEIS A393039)

Source: https://oeis.org/A393039
Credit: @max-otc

Claim: with M(d) the maximum Mahler measure of polynomials of exact degree d with coefficients in {-1,0,1}, for every d ≥ 1 both M(d+1) > M(d) (Conjecture 1) and M(d) < sqrt(d+1) (Conjecture 2).
Conventions: Mahler measure is |leading coeff| times the product of max(1, |root|) over complex roots with multiplicity. The degree d starts at 1 (the d in the OEIS table). M(d) is the supremum over the finite set of admissible polynomials, which is attained.
-/

namespace OMA.S_oeis_a393039

/-- Mahler measure of an integer polynomial: |leading coeff| * product of max 1 |root| over complex roots. -/
noncomputable def mahler (p : Polynomial ℤ) : ℝ :=
  |(p.leadingCoeff : ℝ)| *
    (((p.map (Int.castRingHom ℂ)).roots.map (fun z => max 1 ‖z‖)).prod)

/-- Maximum Mahler measure of polynomials of exact degree d with coefficients in {-1,0,1}. -/
noncomputable def M (d : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ p : Polynomial ℤ, p.natDegree = d ∧ p ≠ 0 ∧
    (∀ i, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1) ∧ mahler p = x}

theorem main : ∀ d : ℕ, 1 ≤ d → M d < M (d + 1) ∧ M d < Real.sqrt ((d : ℝ) + 1) := by
  sorry

end OMA.S_oeis_a393039
