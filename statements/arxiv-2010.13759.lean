import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.Module.Cardinality

namespace OMA.S_arxiv_2010_13759

open scoped BigOperators

/-- The odd-root pairing in Equation (3.3) at highest-weight parameter a = 0.
The two root indices are represented by zero-based indices. -/
def rootOffset (m n : ℕ) (c : ℕ → ℂ) (ij : Fin m × Fin n) : ℂ :=
  (∑ k ∈ Finset.Icc (ij.1.val + 1) (m - 1), c k) -
  (∑ k ∈ Finset.Icc m (m + n - 1 - (ij.2.val + 1)), c k) +
  ((m : ℂ) + 1 - (ij.1.val + 1 : ℕ) - (ij.2.val + 1 : ℕ))

/-- The exceptional parameters for one odd root, obtained by solving
a + rootOffset ∈ (ℓ / 2) ℤ in Equation (3.3). -/
def exceptional (m n ℓ : ℕ) (c : ℕ → ℂ) (ij : Fin m × Fin n) : Set ℂ :=
  Set.range fun z : ℤ => ((ℓ : ℂ) / 2) * z - rootOffset m n c ij

/-- The parameter locus specified by the typicality criterion of Theorem 3.4. -/
def typicalParameters (m n ℓ : ℕ) (c : ℕ → ℂ) : Set ℂ :=
  (⋃ ij : Fin m × Fin n, exceptional m n ℓ c ij)ᶜ

/-- Corollary 3.6, using Equation (3.3) as the coordinate description of typical weights. -/
theorem main : ∀ (m n ℓ : ℕ) (c : ℕ → ℂ), 0 < ℓ →
    IsOpen (typicalParameters m n ℓ c) ∧ Dense (typicalParameters m n ℓ c) := by
  sorry

end OMA.S_arxiv_2010_13759
