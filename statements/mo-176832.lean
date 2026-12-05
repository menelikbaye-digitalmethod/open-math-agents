import Mathlib
/-! # G-invariant part of products of determinants of minors
Source: https://mathoverflow.net/questions/176832

The proposed construction would require a Reynolds-type linear projection from the
rational functions on `G` to the left-translation invariants. Since `G` acts
transitively, those invariants are constants. The following is a concrete
obstruction already for `SL₂`: on its big cell, with coordinates `a,c,d`, the
unipotent matrix `[[1,1],[0,1]]` sends `a` to `a+c` and fixes `c,d`.
-/
namespace OMA.S_mo_176832
abbrev Pol := MvPolynomial (Fin 3) ℚ
abbrev F := FractionRing Pol
noncomputable def coord (i : Fin 3) : F := algebraMap Pol F (MvPolynomial.X i)
noncomputable def moved (i : Fin 3) : F := if i = 0 then coord 0 + coord 1 else coord i
/-- The operation called an invariant projection in the question is not available
on the rational function field: it cannot be normalized on constants and be
invariant under the indicated left translation. Consequently the proposed
constant `h(a)` is not defined by that operation for the rational minor products
in general (negative exponents naturally lie in this field). -/
theorem main : ¬ ∃ P : F →ₗ[ℚ] ℚ, P 1 = 1 ∧ ∀ p q : Pol,
    algebraMap Pol F q ≠ 0 → MvPolynomial.aeval moved q ≠ 0 →
    P (MvPolynomial.aeval moved p / MvPolynomial.aeval moved q) =
    P (algebraMap Pol F p / algebraMap Pol F q) := by sorry
end OMA.S_mo_176832
