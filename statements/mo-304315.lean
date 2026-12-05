import Mathlib

/-! Source: https://mathoverflow.net/questions/304315 -/

open MvPolynomial

namespace OMA.S_mo_304315

/-- A necessary condition for two irreducible homogeneous quadrics to
generate a prime ideal is that their pencil contain no product of two
nonzero homogeneous linear forms. The same obstruction works over any
field, and does not require the two original quadrics to be irreducible. -/
theorem main : ∀ (k σ : Type) [Field k] (q₁ q₂ : MvPolynomial σ k),
    q₁.IsHomogeneous 2 → q₂.IsHomogeneous 2 →
    (Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k))).IsPrime →
    ∀ (a b : k) (u v : MvPolynomial σ k),
      u.IsHomogeneous 1 → v.IsHomogeneous 1 → u ≠ 0 → v ≠ 0 →
      C a * q₁ + C b * q₂ ≠ u * v := by sorry

end OMA.S_mo_304315
