import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spectrum of large Hilbert matrices

Source: https://mathoverflow.net/questions/435581
Credit: @davidNbreslauer

The finite section includes indices 0 through N. The limiting levels are the
suprema of the corresponding ordered finite-section eigenvalues. For square
nodes the bounds give the scale of the logarithm of the eigenvalues.
-/

namespace OMA.S_mo_435581
noncomputable section
open Filter Topology

/-- Principal section whose last row and column have index N. -/
def sectionMatrix (x : ℕ → ℝ) (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  fun i j => 1 / (x i.val + x j.val)

/-- Finite-section eigenvalues in decreasing order, counting multiplicity and padding by zeros. -/
def sectionEigen (x : ℕ → ℝ) (N j : ℕ) : ℝ :=
  let hermitian : (sectionMatrix x N).IsHermitian := by
    ext i j
    simp [sectionMatrix,Matrix.conjTranspose_apply,add_comm]
  if h : j≤N then hermitian.eigenvalues₀ ⟨j, by simpa using Nat.lt_succ_of_le h⟩ else 0

/-- The limiting spectral levels determined by the nested principal sections. -/
def limitingEigen (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  sSup (Set.range (fun N => sectionEigen x N j))

def squareNodes (n : ℕ) : ℝ := ((n:ℝ)+1)^2

/-- General finite-section convergence and the square-node spectral asymptotic. -/
theorem main :
    (∀ x : ℕ → ℝ, (∀ i, 0 < x i) → StrictMono x → Summable (fun i => 1 / x i) →
      (∀ j, Tendsto (fun N => sectionEigen x N j) atTop (𝓝 (limitingEigen x j))) ∧
      Summable (limitingEigen x)) ∧
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ j : ℕ in atTop,
      Real.exp (-b * Real.sqrt (j:ℝ)) ≤ limitingEigen squareNodes j ∧
      limitingEigen squareNodes j ≤ Real.exp (-a * Real.sqrt (j:ℝ))) := by
  sorry

end
end OMA.S_mo_435581
