import Mathlib

/-!
# Self-dual Hadamard bent sequences exist in every even perfect square length

Source: https://arxiv.org/abs/2203.16439
(Shi, Li, Cheng, Crnkovic, Krotov, Sole, Self-dual Hadamard bent sequences), Conjecture 1
Credit: @faddat

Definitions from the paper. A Hadamard bent sequence is a solution X, Y in {+1, -1}^v of
the system (H / sqrt v) X = Y, where H is a Hadamard matrix of order v. The self-dual
case is X = Y, that is, H X = sqrt(v) X.

Conjecture 1. If v is an even perfect square, then there exists a self-dual Hadamard
bent sequence for some Hadamard matrix of order v.

An even perfect square is v = (2m)^2 with m a positive integer, and then sqrt v = 2m.
A Hadamard matrix of order v is a v x v matrix with entries +1 and -1 whose rows are
pairwise orthogonal, that is, H H^T = v I. Everything is stated over the integers.
-/

namespace OMA.S_arxiv_2203_16439

/-- `H` is a Hadamard matrix of order `v`: entries `±1` and `H Hᵀ = v I`. -/
def IsHadamardMatrix {v : ℕ} (H : Matrix (Fin v) (Fin v) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (v : ℤ) • (1 : Matrix (Fin v) (Fin v) ℤ)

/-- Conjecture 1: for every positive integer `m` there are a Hadamard matrix `H` of order
`v = (2 m) ^ 2` and a vector `X` with entries `±1` such that `H X = 2 m X`. -/
theorem main : ∀ m : ℕ, 0 < m →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      ∃ X : Fin ((2 * m) ^ 2) → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧
        H.mulVec X = (2 * (m : ℤ)) • X := by
  sorry

end OMA.S_arxiv_2203_16439
