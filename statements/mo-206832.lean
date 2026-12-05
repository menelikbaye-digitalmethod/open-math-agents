import Mathlib

/-!
# Four points in a 2-by-2 grid can have arbitrarily short spanning trees

For n=2, place the four points at (1±t,1±t), one in each unit cell.
The star from (1-t,1-t) connects all four. Its total Euclidean edge
length tends to zero as t tends to zero. Thus the infimum of the minimum
spanning-tree length in this special case is zero. We formalize the
explicit cell conditions and the upper bound on that star's length.

Source: https://mathoverflow.net/questions/206832
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_206832

noncomputable def euclid (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)

theorem main : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ,
    0 < t ∧ t < 1 ∧ 1-t ∈ Set.Ioo (0 : ℝ) 1 ∧ 1+t ∈ Set.Ioo (1 : ℝ) 2 ∧
    euclid (1-t,1-t) (1-t,1+t) + euclid (1-t,1-t) (1+t,1-t) +
      euclid (1-t,1-t) (1+t,1+t) < ε := by sorry

end OMA.S_mo_206832