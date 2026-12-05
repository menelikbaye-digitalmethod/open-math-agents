import Mathlib
/-! # Algorithmically computing Weil cohomology groups
https://mathoverflow.net/questions/331339

Obstruction with complex equation coefficients given by fast Cauchy names and
no equality oracle. It suffices to restrict to names of real coefficients.
Consider rational Betti cohomology in degree zero of XY = tX = 0 in P¹.
In Y = 1 the ideal is (X); in X = 1 the ideal is (Y,t). Thus all fibers
are disjoint unions of reduced complex points, hence smooth projective, and
H⁰ consists of all maps from their discrete complex point sets to ℚ.
We write normalized homogeneous coordinates [z:1] as `some z`, [1:0] as `none`.
A terminating oracle computation depends locally on only a finite prefix.
-/
namespace OMA.S_mo_331339

def Name (q : ℕ → ℚ) (t : ℂ) : Prop := ∀ n, ‖(q n : ℂ) - t‖ ≤ (1/2 : ℝ)^n

def Points (t : ℂ) := {p : Option ℂ // let x := p.getD 1; let y : ℂ := if p.isSome then 1 else 0; x*y = 0 ∧ t*x = 0}

theorem main : ¬ ∃ A : (ℕ → ℚ) → ℕ,
 (∀ q t, Name q t → ∃ N, ∀ r s, Name r s → (∀ i < N, r i = q i) → A r = A q) ∧
 (∀ q t, Name q t → A q = Module.finrank ℚ (Points t → ℚ)) := by sorry
end OMA.S_mo_331339
