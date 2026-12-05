import Mathlib

/-!
# The boundary conjecture for doubly stochastic spectra

Source: https://arxiv.org/abs/1908.03647, Conjecture 2.7
Credit: @SantaDemolisher
-/

namespace OMA.S_arxiv_1908_03647

/-- The eigenvalues over the complex numbers of a real square matrix. -/
def complexSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set ℂ :=
  spectrum ℂ (A.map Complex.ofReal)

/-- The region DSₙ of eigenvalues attained by doubly stochastic matrices. -/
def eigenvalueRegion (n : ℕ) : Set ℂ :=
  {z | ∃ A ∈ doublyStochastic ℝ (Fin n), z ∈ complexSpectrum A}

/-- Each boundary eigenvalue occurs on a closed segment joining permutation matrices.
The endpoints include the case of a single permutation matrix. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ z ∈ frontier (eigenvalueRegion n),
      ∃ (P Q : Equiv.Perm (Fin n)) (t : ℝ), t ∈ Set.Icc 0 1 ∧
        z ∈ complexSpectrum (t • P.permMatrix ℝ + (1 - t) • Q.permMatrix ℝ) := by
  sorry

end OMA.S_arxiv_1908_03647
