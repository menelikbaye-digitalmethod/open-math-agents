import Mathlib

/-!
# Asymptotics for integral zeros of a polynomial divided difference

Source: https://mathoverflow.net/questions/303598

The count is eventually exactly constant. The cutoff is given by Cauchy bounds on
the derivative and on the polynomials for the finitely many small input values.
-/

namespace OMA.S_mo_303598

open Polynomial

/-- On the diagonal the polynomial divided difference evaluates to the derivative. -/
noncomputable def countZeros (p : ℤ[X]) (B : ℕ) : ℕ :=
  ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter fun xy =>
    if xy.1 = xy.2 then p.derivative.eval (xy.1 : ℤ) = 0
    else p.eval (xy.1 : ℤ) = p.eval (xy.2 : ℤ)).card

/-- The bounds involve only finite coefficient maxima, rational arithmetic and ceilings. -/
noncomputable def cutoff (p : ℤ[X]) : ℕ :=
  let q := p.map (Int.castRingHom ℝ)
  let A := ⌈(q.derivative.cauchyBound : ℝ)⌉₊
  max A ((Finset.Icc 1 A).sup fun i =>
    ⌈((q - C (q.eval (i : ℝ))).cauchyBound : ℝ)⌉₊)

theorem main : ∀ (p : ℤ[X]), 0 < p.natDegree →
    ∀ B ≥ cutoff p, countZeros p B = countZeros p (cutoff p) := by
  sorry

end OMA.S_mo_303598
