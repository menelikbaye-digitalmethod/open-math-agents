import Mathlib
/-! # Definition of coercive boundary value problems
Source: https://mathoverflow.net/questions/476798

Real-part coercivity is stable under adding a sufficiently large positive
lower-order term: it becomes strict coercivity, as used in the shifted
variational problem. The modulus condition does not have this property.
We use the sequence Hilbert-scale model of the Sobolev/L² pair, with
normalized Sobolev coordinates and weaker squared norm sum |u_n|²/(n+1)².
The counterexample is minus the strong inner product. At arbitrarily large
positive lower-order shifts its diagonal vanishes on a unit vector.
-/
namespace OMA.S_mo_476798
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2
noncomputable def weakSq (u : H) : ℝ := ∑' n : ℕ, ‖u n‖ ^ 2 / ((n : ℝ) + 1) ^ 2
theorem main :
    (∀ (D : H →L⋆[ℂ] H →L[ℂ] ℂ) (C lam : ℝ),
      (∀ u, (D u u).re ≥ C * ‖u‖ ^ 2 - lam * weakSq u) →
      ∀ u, (D u u + (lam * weakSq u : ℝ)).re ≥ C * ‖u‖ ^ 2) ∧
    ∃ D : H →L⋆[ℂ] H →L[ℂ] ℂ,
    (∀ u : H, ‖D u u‖ ≥ ‖u‖ ^ 2) ∧
    (¬ (∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ,
      ∀ u : H, (D u u).re ≥ C * ‖u‖ ^ 2 - lam * weakSq u)) ∧
    (∀ R : ℝ, ∃ t : ℝ, R ≤ t ∧ 0 < t ∧ ∃ u : H,
      ‖u‖ = 1 ∧ D u u + (t * weakSq u : ℝ) = 0) := by sorry
end OMA.S_mo_476798
