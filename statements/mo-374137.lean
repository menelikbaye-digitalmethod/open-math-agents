import Mathlib

/-!
# Linearly dependent vector fields not spanned by fewer continuous vector fields

Source: https://mathoverflow.net/questions/374137
Credit: @bry789123-star

The post considers the vector fields `w₁(p) = (a,b,0,0)`, `w₂(p) = (0,0,a,b)`,
`w₃(p) = (c,0,d,0)`, `w₄(p) = (0,c,0,d)` on `ℂ⁴`, where `p = (a,b,c,d)`.  It states that
they are linearly dependent at each point, and that outside of the planes `a = b = 0`
and `c = d = 0` their span is 3-dimensional.  These two facts are stated here.
The post's actual question (whether three continuous vector fields can span the `wᵢ`
at every point) is not what is stated.
-/

namespace OMA.S_mo_374137

/-- The four vector fields `w₁, w₂, w₃, w₄` of the post at the point `p = (a, b, c, d)`. -/
def w (a b c d : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![a, b, 0, 0], ![0, 0, a, b], ![c, 0, d, 0], ![0, c, 0, d]]

theorem main : ∀ a b c d : ℂ,
    ¬ LinearIndependent ℂ (w a b c d) ∧
    (¬ (a = 0 ∧ b = 0) → ¬ (c = 0 ∧ d = 0) →
      Module.finrank ℂ (Submodule.span ℂ (Set.range (w a b c d))) = 3) := by
  sorry

end OMA.S_mo_374137
