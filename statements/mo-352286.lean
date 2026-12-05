import Mathlib

/-! # When is a virtual bundle an actual bundle?
https://mathoverflow.net/questions/352286

Test the proposed sufficiency criterion on the compact zero-dimensional manifold
consisting of one point. Bundles there are finite-dimensional complex vector
spaces, classified by dimension, so we use their skeleton `ℂⁿ`. The entire
cohomology ring of the point is its coefficient ring in degree zero; each
bundle's total Chern class in this model is 1. The total class of a difference
is the quotient. Equality of a difference with an honest bundle is expressed
by the stabilized direct-sum isomorphism defining group completion.
-/
namespace OMA.S_mo_352286

abbrev Fiber (n : ℕ) := Fin n → ℂ

def totalChernPoint (_ : ℕ) : ℚ := 1

theorem main : ∀ v w : ℕ,
    (∃ z : ℤ, (z : ℚ) = totalChernPoint v / totalChernPoint w) →
    ∃ n s : ℕ, Nonempty ((Fiber v × Fiber s) ≃ₗ[ℂ] ((Fiber n × Fiber w) × Fiber s)) := by sorry

end OMA.S_mo_352286
