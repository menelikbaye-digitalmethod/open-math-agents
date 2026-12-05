import Mathlib

/-!
# Singular values of a real two-by-two matrix

Source: https://arxiv.org/abs/2610.04567, Lemmas 3.2, 3.3 and 3.4 (Mohammad Sababheh and
Jean-Christophe Bourin, "Crossed-Heinz Inequalities")

For a real matrix `M = [a b; c d]` put `r₊(M) = √((a + d)² + (b - c)²)` and
`r₋(M) = √((a - d)² + (b + c)²)`, and let `s₁(M) ≥ s₂(M) ≥ 0` be the singular values of `M`.
Then

* Lemma 3.2: `s₁(M) = (r₊(M) + r₋(M)) / 2`;
* Lemma 3.3: `s₂(M) = |(r₊(M) - r₋(M)) / 2|`;
* Lemma 3.4: `s₁(M) + s₂(M) = max (r₊(M)) (r₋(M))`.

Modelling notes. The singular values of `M` are the square roots of the eigenvalues of `Mᵀ M`
counted with multiplicity, in decreasing order. For a two-by-two matrix this is expressed by
`IsSingularValues M s₁ s₂`: `s₁ ≥ s₂ ≥ 0` and the characteristic polynomial of `Mᵀ M` is
`(X - s₁²)(X - s₂²)`. The theorem says that the two closed formulas are singular values in this
sense, that they are the only such pair (so the lemmas hold for the singular values however
they are obtained), and that their sum is the maximum of `r₊` and `r₋`.

These lemmas are the paper's tools for its two-by-two crossed-Heinz inequalities; the general
question on crossed-Heinz inequalities left open in the paper is not what is stated here.
-/

namespace OMA.S_arxiv_2610_04567

open Polynomial Matrix

/-- `r₊(M) = √((a + d)² + (b - c)²)` for `M = [a b; c d]`. -/
noncomputable def rPlus (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt ((M 0 0 + M 1 1) ^ 2 + (M 0 1 - M 1 0) ^ 2)

/-- `r₋(M) = √((a - d)² + (b + c)²)` for `M = [a b; c d]`. -/
noncomputable def rMinus (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt ((M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2)

/-- `s₁ ≥ s₂ ≥ 0` are the singular values of the real two-by-two matrix `M`: their squares are
the eigenvalues of `Mᵀ M`, counted with multiplicity. -/
def IsSingularValues (M : Matrix (Fin 2) (Fin 2) ℝ) (s₁ s₂ : ℝ) : Prop :=
  s₂ ≤ s₁ ∧ 0 ≤ s₂ ∧ (Mᵀ * M).charpoly = (X - C (s₁ ^ 2)) * (X - C (s₂ ^ 2))

/-- Lemmas 3.2, 3.3 and 3.4: the singular values of a real two-by-two matrix `M` are
`(r₊ + r₋) / 2` and `|(r₊ - r₋) / 2|`, and they add up to `max r₊ r₋`. -/
theorem main : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
    IsSingularValues M ((rPlus M + rMinus M) / 2) |(rPlus M - rMinus M) / 2| ∧
    (∀ s₁ s₂ : ℝ, IsSingularValues M s₁ s₂ →
      s₁ = (rPlus M + rMinus M) / 2 ∧ s₂ = |(rPlus M - rMinus M) / 2| ∧
      s₁ + s₂ = max (rPlus M) (rMinus M)) := by
  sorry

end OMA.S_arxiv_2610_04567
