import Mathlib

/-! # When is the Chern class of a principal G-bundle same to the Chern class of the associated complex vector bundle?
https://mathoverflow.net/questions/307511

We test the proposed universal equality on circle bundles over the oriented two-sphere
(including the Hopf bundle over the Riemann sphere). We use the clutching presentation:
a circle-valued smooth transition function on the equator specifies the principal bundle,
and the transition function of its associated line is the character applied to that function.
In this presentation the integral first Chern class, evaluated on the oriented sphere,
is the winding number of the transition function. We use the logarithmic derivative
integral for that number, with the equator parametrized once counterclockwise.
The circle's defining character is the convention for the principal first Chern class.
-/
namespace OMA.S_mo_307511

noncomputable def equator (t : ℝ) : Circle := Circle.exp t

noncomputable def chernNumber (g : Circle → Circle) : ℂ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi),
    deriv (fun s : ℝ => ((g (equator s) : Circle) : ℂ)) t / (g (equator t) : ℂ)) /
    (2 * (Real.pi : ℂ) * Complex.I)

theorem main : ∀ (g : C(Circle, Circle)) (ρ : Circle →* Circle), Continuous ρ →
    ContDiff ℝ ⊤ (fun t : ℝ => (g (equator t) : ℂ)) →
    ContDiff ℝ ⊤ (fun t : ℝ => (ρ (g (equator t)) : ℂ)) →
    chernNumber g = chernNumber (fun z => ρ (g z)) := by sorry

end OMA.S_mo_307511
