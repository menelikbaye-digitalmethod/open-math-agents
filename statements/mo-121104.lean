import Mathlib

/-! The explicitly posed affine hyperelliptic-twist variant of MO 121104,
with all signed integers ordered by absolute value. This concerns affine
rational solutions, excluding the points at infinity of an odd-degree model.
Source: https://mathoverflow.net/questions/121104
Credit: @ihor-sokoliuk -/
namespace OMA.S_mo_121104
open Filter Topology
noncomputable section

def solubleTwists (f : Polynomial ℤ) (h : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(h : ℤ)) (h : ℤ)).filter
    (fun n => ∃ x y : ℚ, f.aeval x = (n : ℚ) * y ^ 2)

theorem main : ∀ f : Polynomial ℤ, Irreducible f → 4 < f.natDegree →
    Tendsto (fun h : ℕ => ((solubleTwists f h).card : ℝ) / (2 * (h : ℝ) + 1))
      atTop (𝓝 0) := by
  sorry

end
end OMA.S_mo_121104
