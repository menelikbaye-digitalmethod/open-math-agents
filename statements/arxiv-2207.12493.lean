import Mathlib

namespace OMA.S_arxiv_2207_12493

open Filter Polynomial
open scoped BigOperators

/-- The function `a` chooses the `n` coefficients below the leading
term of a monic polynomial. Subtracting `L` turns the indices into
the integer coefficient range `[-L,L]`. -/
private noncomputable def boxPolynomial {n L : ℕ}
    (a : Fin n → Fin (2 * L + 1)) : ℚ[X] :=
  X ^ n + ∑ i : Fin n, C ((a i).val - (L : ℚ)) * X ^ i.val

private noncomputable def hasAlternatingGaloisGroup (f : ℚ[X]) : Prop := by
  classical
  letI : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨Polynomial.SplittingField.splits f⟩
  exact f.Separable ∧
    (Polynomial.Gal.galActionHom f f.SplittingField).range =
      alternatingGroup (f.rootSet f.SplittingField)

private noncomputable def alternatingProbability (n L : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter
    (fun a : Fin n → Fin (2 * L + 1) => hasAlternatingGaloisGroup (boxPolynomial a))).card : ℝ) /
    (2 * (L : ℝ) + 1) ^ n

/-- Bary-Soroker, Ben-Porath and Matei, arXiv:2207.12493, Conjecture 1.1
(https://arxiv.org/html/2207.12493).
For any fixed degree at least four, the probability that the Galois
group in the monic large-box model is the full alternating group is
bounded below by a positive multiple of `L ^ (-n / 2)` and above by
a multiple of `L ^ (-n / 2 + epsilon)` for each positive `epsilon`. -/
theorem main :
    ∀ n : ℕ, 4 ≤ n →
      (∃ c : ℝ, 0 < c ∧
        ∀ᶠ L : ℕ in atTop,
          c * (L : ℝ) ^ (-(n : ℝ) / 2) ≤ alternatingProbability n L) ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ L : ℕ in atTop,
          alternatingProbability n L ≤ C * (L : ℝ) ^ (-(n : ℝ) / 2 + epsilon) := by
  sorry

end OMA.S_arxiv_2207_12493
