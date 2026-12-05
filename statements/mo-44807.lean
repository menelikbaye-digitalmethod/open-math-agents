import Mathlib

/-! Invariant Subvarieties of Variety of Quiver Representations
https://mathoverflow.net/questions/44807

The claimed hypersurface equivalence specialized to the complex representation
space of the acyclic one-arrow quiver with dimensions (1,1). The two changes
of basis `g` (head) and `h` (tail) act on the arrow coordinate by `g * x * h⁻¹`.
A hypersurface here is the zero locus of a nonzero nonunit polynomial.
-/
namespace OMA.S_mo_44807

theorem main :
    ∀ S : Set ℂ,
      (∃ q : Polynomial ℂ, q ≠ 0 ∧ ¬ IsUnit q ∧ S = {x | q.eval x = 0}) →
      ((∀ (g h : ℂˣ) (x : ℂ), (x ∈ S ↔ (g : ℂ) * x * (↑(h⁻¹) : ℂ) ∈ S)) ↔
      ∃ p : Polynomial ℂ,
        (∀ (g h : ℂˣ) (x : ℂ), p.eval ((g : ℂ) * x * (↑(h⁻¹) : ℂ)) = p.eval x) ∧
        S = {x | p.eval x = 0}) := by sorry

end OMA.S_mo_44807
