import Mathlib

open Filter
open scoped BigOperators

namespace OMA.S_arxiv_2607_19283

def forwardDifference (u : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => u
  | m + 1 => fun i => forwardDifference u m (i + 1) - forwardDifference u m i

noncomputable def stencilLeft (u : ℤ → ℝ) (i : ℤ) : ℕ → ℤ
  | 0 => i
  | m + 1 =>
      let left := stencilLeft u i m
      if |forwardDifference u (m + 1) (left - 1)| < |forwardDifference u (m + 1) left| then
        left - 1
      else left

noncomputable def reconstruction (k : ℕ) (u : ℤ → ℝ) (i : ℤ) : Polynomial ℝ :=
  let left := stencilLeft u i (k - 1)
  let nodes := Finset.range (k + 1)
  let primitive := ∑ j ∈ nodes,
    Polynomial.C (∑ s ∈ Finset.range j, u (left + (s : ℤ))) *
      ∏ m ∈ nodes.erase j,
        Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
          (Polynomial.X - Polynomial.C ((left : ℝ) + (m : ℝ)))
  primitive.derivative

noncomputable def reconstructedJump (k : ℕ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  (reconstruction k u (i + 1)).eval ((i : ℝ) + 1) -
    (reconstruction k u i).eval ((i : ℝ) + 1)

noncomputable def jumpPowerSum (k : ℕ) (u : ℤ →₀ ℝ) : ℝ :=
  ∑' i : ℤ, |u (i + 1) - u i| ^ (k + 1)

noncomputable def scaledDissipation (k : ℕ) (u : ℤ →₀ ℝ) : ℝ :=
  let maxAbs := sSup (Set.range fun i : ℤ => |u i|)
  maxAbs ^ (k - 1) * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i

/-- Theorem A, the uniform-grid parity classification for ENO cell-average reconstruction. -/
theorem main :
    (∀ k : ℕ, 2 ≤ k →
      ((∃ C : ℝ, 0 < C ∧ ∀ u : ℤ →₀ ℝ,
        jumpPowerSum k u ≤ C * scaledDissipation k u) ↔ k = 2 ∨ Odd k)) ∧
    (∀ k : ℕ, 4 ≤ k → Even k →
      ∃ data : ℕ → (ℤ →₀ ℝ),
        Tendsto (fun L : ℕ => jumpPowerSum k (data L) / scaledDissipation k (data L))
          atTop atTop) := by
  sorry

end OMA.S_arxiv_2607_19283
