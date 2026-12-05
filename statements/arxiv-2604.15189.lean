import Mathlib

/-!
# Log-height bound for a homogenized integer polynomial

Gal Binyamini, Noriko Hirata-Kohno, Makoto Kawashima, and Yuval Salant,
*Counting Theorems for Algebraic Relations*, Lemma 7.1 (1).
https://arxiv.org/abs/2604.15189

Homogenization preserves the coefficient at each affine multi-index and
prepends the exponent needed to make the total degree constant. The
projective log-height is the logarithm of the weighted Euclidean norm
with reciprocal multinomial weights. The bound uses the affine
coefficient log-height and the degree bound.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2604_15189

noncomputable def projectiveNormSq {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) : ℝ :=
  ∑ m ∈ Q.support,
    ((Q.coeff m : ℤ) : ℝ) ^ 2 /
      (Nat.multinomial Finset.univ
        (Fin.cons (Q.totalDegree - m.sum (fun _ k => k)) (fun i => m i)) : ℝ)

theorem main : ∀ (n : ℕ) (Q : MvPolynomial (Fin n) ℤ) (δ τ : ℝ),
    Q ≠ 0 → 2 ≤ δ → 2 ≤ τ → (Q.totalDegree : ℝ) ≤ δ →
    (∀ m ∈ Q.support, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp τ) →
    Real.log (Real.sqrt (projectiveNormSq Q)) ≤ τ + n * Real.log δ := by
  sorry

end OMA.S_arxiv_2604_15189
