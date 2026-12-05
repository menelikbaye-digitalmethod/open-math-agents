import Mathlib

/-!
# Extension, separation and isomorphic reverse isoperimetry

Source: https://arxiv.org/abs/2112.11523
-- Credit: @max-otc

Claim (from the abstract): there is a universal constant `c > 0` such that every
`n`-dimensional normed space `X` satisfies `e(X) ≥ n^c`, where `e(M)` is the Lipschitz
extension modulus of the metric space `M`.

Definition of `e(M)`: the infimum over `L ≥ 1` such that for any Banach space `Z` and any
`C ⊂ M`, any 1-Lipschitz function `f : C → Z` extends to an `L`-Lipschitz function `F : M → Z`.

Conventions: normed spaces and Banach spaces are over `ℝ`. For universe reasons, `X` and `Z`
range over `Type`. Quantifying `Z` over `Type` only enlarges the set of admissible `L`, so
the lower bound `e(X) ≥ n^c` is, if anything, the stronger statement. `C` is a subset of `M`,
viewed as a subtype carrying the induced metric. `n^c` is the real power `(n : ℝ) ^ c`.
-/

namespace OMA.S_arxiv_2112_11523

/-- The Lipschitz extension modulus `e(M)` of a metric space `M`: the infimum of all `L ≥ 1`
such that for every real Banach space `Z`, every subset `C ⊆ M` and every 1-Lipschitz
`f : C → Z`, there is an `L`-Lipschitz `F : M → Z` extending `f`. -/
noncomputable def extModulus (M : Type) [MetricSpace M] : ℝ :=
  sInf {L : ℝ | 1 ≤ L ∧
    ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
      ∀ (C : Set M) (f : C → Z), LipschitzWith 1 f →
        ∃ F : M → Z, LipschitzWith L.toNNReal F ∧ ∀ (x : M) (hx : x ∈ C), F x = f ⟨x, hx⟩}

theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
        Module.finrank ℝ X = n → (n : ℝ) ^ c ≤ extModulus X := by
  sorry

end OMA.S_arxiv_2112_11523
