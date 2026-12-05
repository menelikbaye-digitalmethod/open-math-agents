import Mathlib
/-! # Is the Čech complex of a coherent sheaf on a compact separated rigid analytic space admissible?
https://mathoverflow.net/questions/338149

Counterexample in the closed 2-adic unit bidisc: take the union of the two closed
polydiscs of polyradii (1,1/2) and (1/2,1), with their affinoid covering by these
polydiscs and with the structure sheaf. This finite union is quasi-compact and is
separated as an analytic domain of the bidisc. Analytic functions are restricted
power series; restriction to the intersection preserves coefficients.
-/
namespace OMA.S_mo_338149
noncomputable section
abbrev Series := ℕ × ℕ → ℚ_[2]
def weight (r s : ℝ) (a : Series) (p : ℕ × ℕ) := ‖a p‖ * r ^ p.1 * s ^ p.2
def Analytic (r s : ℝ) (a : Series) := ∀ ε : ℝ, 0 < ε → {p | ε ≤ weight r s a p}.Finite
/-- The Gauss norm is at most B (coefficientwise formulation). -/
def Bound (r s : ℝ) (a : Series) (B : ℝ) := ∀ p, weight r s a p ≤ B
/-- The difference-of-restrictions differential has no uniform bounded lifting constant.
Using upper bounds for the overlap norm is equivalent to using the norm itself.
The normalized Čech differential is used (the redundant ordered pairs merely add
zero and the negative of the same difference). -/
theorem main : ¬ ∃ C : ℝ, 0 < C ∧ ∀ (a b : Series), Analytic 1 (1/2) a → Analytic (1/2) 1 b → ∀ B : ℝ, Bound (1/2) (1/2) (a-b) B → ∃ u v : Series, Analytic 1 (1/2) u ∧ Analytic (1/2) 1 v ∧ u-v = a-b ∧ Bound 1 (1/2) u (C*B) ∧ Bound (1/2) 1 v (C*B) := by sorry
end
end OMA.S_mo_338149
