import Mathlib

namespace OMA.S_arxiv_2611_30144

open MeasureTheory
open scoped ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) : Set (E n) :=
  {x | ∀ i, |x i| ≤ (1 / 2 : ℝ)}

noncomputable def sectionVolume {n k : ℕ} (f : E k →ₗᵢ[ℝ] E n) : ℝ≥0∞ :=
  volume (f ⁻¹' cube n)

noncomputable def blockSize {n k : ℕ} (b : Fin n → Fin k) (j : Fin k) : ℕ :=
  Nat.card {i // b i = j}

/-- The span of signed diagonal vectors of a partition into balanced coordinate blocks. -/
def IsBalanced {n : ℕ} (k : ℕ) (H : Submodule ℝ (E n)) : Prop :=
  ∃ (b : Fin n → Fin k) (sign : Fin n → ℝ),
    (∀ i, sign i = 1 ∨ sign i = -1) ∧
    (∀ j, blockSize b j = n / k ∨ blockSize b j = n / k + 1) ∧
    Nat.card {j // blockSize b j = n / k + 1} = n % k ∧
    H = Submodule.span ℝ (Set.range fun j : Fin k =>
      (WithLp.toLp 2 (fun i => if b i = j then sign i else 0) : E n))

noncomputable def balancedVolume (n k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.sqrt (((n / k : ℕ) : ℝ)^(k - n % k) * ((n / k + 1 : ℕ) : ℝ)^(n % k)))

/-- Maximal central sections of the unit cube, with attainment and equality cases. -/
theorem main :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      (∃ f : E k →ₗᵢ[ℝ] E n, sectionVolume f = balancedVolume n k) ∧
      ∀ f : E k →ₗᵢ[ℝ] E n,
        sectionVolume f ≤ balancedVolume n k ∧
        (sectionVolume f = balancedVolume n k ↔ IsBalanced k f.toLinearMap.range) := by
  sorry

end OMA.S_arxiv_2611_30144
