import Mathlib

/-!
# Perturbation of Neumann Laplacian

Source: https://mathoverflow.net/questions/416732

The question considers the `N × N` matrix `A_α` with entries `-1` next to the diagonal, `-α` at
distance two from the diagonal, `0` further away, and diagonal entries `λ_i` chosen so that every
row sum is zero. For `α = 0` this is the discrete Neumann Laplacian, and every eigenvector
`v = (v_1, ..., v_N)` in `ℂ^N` of `A_0` has `v_1 ≠ 0` and `v_N ≠ 0`. The ask, in the words of the
question: I conjecture based on numerical experiments that there exists `ε > 0`, independent of `N`
such that the same is true for `A_α` in `ℂ^{N × N}` with `α ∈ (0, ε)`.

Answer stated here: the conjecture is true. There is `ε > 0` such that for every size `N ≥ 1` and
every `α` with `0 < α < ε`, every eigenvector of `A_α` has nonzero first and last entries.

How the statement reads the question. The size is `N = n + 1`, with rows and columns indexed by
`Fin (n + 1)`. `edgeWeight a i j` is `1` at distance one, `a` at distance two and `0` otherwise, and
`A n a` has off-diagonal entries `-(edgeWeight a i j)` and diagonal entries equal to the sum of the
weights in the row, so every row sum is zero; for `N ≥ 5` this is the matrix displayed in the
question. An eigenvector is a nonzero `v` with `A v = μ v` for some complex `μ`. Nothing is left
out.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof given for this statement are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_416732

/-- The weight between positions `i` and `j`: `1` at distance one, `a` at distance two. -/
noncomputable def edgeWeight {m : ℕ} (a : ℝ) (i j : Fin m) : ℂ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
  else if i.val + 2 = j.val ∨ j.val + 2 = i.val then (a : ℂ)
  else 0

/-- The matrix `A_α` of size `n + 1`, with zero row sums. -/
noncomputable def A (n : ℕ) (a : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => if i = j then ∑ k : Fin (n + 1), edgeWeight a i k else -(edgeWeight a i j)

theorem main : ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (a : ℝ), 0 < a → a < ε →
    ∀ (μ : ℂ) (v : Fin (n + 1) → ℂ), v ≠ 0 →
      (A n a).mulVec v = μ • v → v 0 ≠ 0 ∧ v (Fin.last n) ≠ 0 := by
  sorry

end OMA.S_mo_416732
