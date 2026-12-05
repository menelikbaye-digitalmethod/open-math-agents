import Mathlib

/-!
# Coefficient bounds for affine functions
The question asks for approximation by polynomials with bounded coefficient
sum. For an affine function f(x)=a+bx, the function itself is a degree-at-
most-one polynomial. When |a|<N and |b|≤L, its coefficient absolute sum is
less than N+L and the approximation error is zero for every ε>0.

Source: https://mathoverflow.net/questions/442523
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_442523

theorem main : ∀ a b N L ε : ℝ, |a| < N → |b| ≤ L → 0 < ε →
    ∃ p : Polynomial ℝ, (∀ x : ℝ, |p.eval x-(a+b*x)| < ε) ∧
      (∀ j : ℕ, 2 ≤ j → p.coeff j = 0) ∧
      (∑ j ∈ Finset.range 2, |p.coeff j|) < N+L := by sorry

end OMA.S_mo_442523