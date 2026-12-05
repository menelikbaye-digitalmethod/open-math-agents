import Mathlib

/-!
# OEIS A118955: existence of Romanoff's density

Source: https://oeis.org/A118955

A118955 lists the integers that are the sum of a prime and a power of two. We
state existence of its natural density, the limit implicit in Romani's numerical
conjecture. The entry includes `2^0 = 1`, as seen in its first term and listing
programs. The numerator counts each represented integer once, even if it has
more than one representation.
-/

namespace OMA.S_oeis_a118955

/-- The number of representable positive integers at most `N`. -/
noncomputable def count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => ∃ p k : ℕ, p.Prime ∧ n = p + 2 ^ k).card

/-- The proportion of representable integers converges. -/
theorem main : ∃ d : ℝ,
    Filter.Tendsto (fun N : ℕ => (count N : ℝ) / N) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a118955
