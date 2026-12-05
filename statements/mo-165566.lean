import Mathlib

/-!
# When is the analytification of a variety homeomorphic to ℂ

https://mathoverflow.net/questions/165566

The complex plane curve `y² = x³` with its analytic topology is homeomorphic
also to the real plane. Its origin is singular by the plane-curve Jacobian
criterion (the two coordinate partials of its defining equation vanish).
-/
namespace OMA.S_mo_165566

abbrev Cusp := {p : ℂ × ℂ // p.2 ^ 2 = p.1 ^ 3}

theorem main :
    Nonempty (Cusp ≃ₜ (ℝ × ℝ)) ∧
    ∃ p : Cusp,
      deriv (fun x : ℂ => (p.val.2)^2 - x^3) p.val.1 = 0 ∧
      deriv (fun y : ℂ => y^2 - (p.val.1)^3) p.val.2 = 0 := by sorry

end OMA.S_mo_165566
