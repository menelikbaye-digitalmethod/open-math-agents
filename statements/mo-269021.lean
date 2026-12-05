import Mathlib

namespace OMA.S_mo_269021

noncomputable def rot (x y : ℝ) : ℝ × ℝ := ((3*x - 4*y)/5, (4*x + 3*y)/5)

/-- Source: https://mathoverflow.net/questions/269021
The rational rotation with cosine 3/5 and sine 4/5 preserves squared norm.
For every positive natural k it maps the lattice point (5k,0) to the
distinct equal-norm lattice point (3k,4k). Thus this particular rotation
cannot separate all equal-norm lattice vectors by a positive angle. This does
not address whether some other rotation has the required separation. -/
theorem main :
    (∀ x y, (rot x y).1^2 + (rot x y).2^2 = x^2 + y^2) ∧
    (∀ k : ℕ, 0 < k → rot (5*k) 0 = ((3*k : ℝ), (4*k : ℝ)) ∧
      ((3*k : ℝ)^2 + (4*k : ℝ)^2 = (5*k : ℝ)^2) ∧
      ((3*k : ℝ), (4*k : ℝ)) ≠ ((5*k : ℝ), (0 : ℝ))) := by
  sorry

end OMA.S_mo_269021