import Mathlib

/-!
# Sturm variations and the residues of the logarithmic derivative

Source: https://mathoverflow.net/questions/261133

A signed Sturm remainder chain satisfies pᵢ=qᵢ pᵢ₊₁-pᵢ₊₂ and ends in a
nonvanishing constant for a squarefree input. The variation at a nonroot
endpoint counts opposite adjacent signs, with weight one half on an edge ending
or beginning at zero. The opposite neighbors of any interior zero make its two
half weights count exactly one sign change after deletion of the zero.

The drop in variation from a to b counts the distinct real roots in (a,b).
For every such root the integral of P'/P along any sufficiently small
positively oriented circle is exactly 2πi. This identifies the individual
contributions in the argument principle for a thin contour around [a,b].
-/

namespace OMA.S_mo_261133

open Polynomial

noncomputable def variations (p : ℕ → ℝ[X]) (m : ℕ) (x : ℝ) : ℝ :=
  ((m:ℝ) - ∑ i ∈ Finset.range m, Real.sign ((p i).eval x) * Real.sign ((p (i+1)).eval x)) / 2

noncomputable def withinRoots (P : ℝ[X]) (a b : ℝ) : Finset ℝ :=
  P.roots.toFinset.filter (fun t => a < t ∧ t < b)

theorem main : ∀ (p : ℕ → ℝ[X]) (m : ℕ) (a b : ℝ),
    a < b → (p 0).eval a ≠ 0 → (p 0).eval b ≠ 0 →
    p 1 = (p 0).derivative → (∀ x : ℝ, (p m).eval x ≠ 0) →
    (∀ i, i+2 ≤ m → ∃ q : ℝ[X], p i = q*p (i+1)-p (i+2)) →
    variations p m a - variations p m b = ((withinRoots (p 0) a b).card:ℝ) ∧
    ∀ t ∈ withinRoots (p 0) a b, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      let P := (p 0).map (algebraMap ℝ ℂ)
      (∮ z in C((t:ℂ),r), P.derivative.eval z / P.eval z) = 2*Real.pi*Complex.I := by
  sorry

end OMA.S_mo_261133
