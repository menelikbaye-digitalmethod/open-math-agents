import Mathlib

/-!
# Weak limits of consecutive projections and of greedy steps

Source: https://arxiv.org/abs/2112.05094
Authors: Petr A. Borodin, Eva Kopecka.

Claim (Corollary 2.1 of the paper, which gives the short proof of the theorem of Amemiya and Ando announced in
the abstract): let `A_1, ..., A_K` (`K ≥ 2`) be closed convex sets in a real Hilbert space `H` with
`A_1 ∩ ... ∩ A_K = {0}`, let `i : ℕ → {1..K}` be an index sequence containing each index infinitely often and let
`x_n = P_{i(n)} x_{n-1}` (metric projection onto `A_{i(n)}`) for `n ≥ 1`, with arbitrary `x_0`.
If zero is a weak internal point of each `A_k` (for `a ∈ A_k` there is `l > 0` with `-l a ∈ A_k`), then the set `W`
of subsequential weak limits of `(x_n)` equals `{0}`. In particular, if all `A_k` are closed linear subspaces,
`x_n` converges weakly to `0`.

Conventions: the metric projection is encoded by the nearest point property of `x (n+1)` in `A (i (n+1))` seen from
`x n`. Indices are `Fin K`. The paper's harmless assumption `i(n) ≠ i(n+1)` is not imposed (more general).
-/

namespace OMA.S_arxiv_2112_05094

open Filter Topology

/-- The set `W` of subsequential weak limits of a sequence in a real inner product space. -/
def weakLimits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : ℕ → H) : Set H :=
  {w | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ v : H, Tendsto (fun k => inner ℝ (x (φ k)) v) atTop (𝓝 (inner ℝ w v))}

/-- Corollary 2.1 (Borodin-Kopecka): weak convergence of consecutive projections onto closed convex sets
whose common intersection is `{0}`, when `0` is a weak internal point of each set; in particular for closed
subspaces (Amemiya-Ando). -/
theorem main : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : ℕ) (_ : 2 ≤ K) (A : Fin K → Set H)
    (_ : ∀ k, IsClosed (A k)) (_ : ∀ k, Convex ℝ (A k))
    (_ : (⋂ k, A k) = {0})
    (i : ℕ → Fin K) (_ : ∀ (k : Fin K) (N : ℕ), ∃ n ≥ N, i n = k)
    (x : ℕ → H)
    (_ : ∀ n, x (n + 1) ∈ A (i (n + 1)) ∧ ∀ y ∈ A (i (n + 1)), ‖x n - x (n + 1)‖ ≤ ‖x n - y‖),
    ((∀ k, ∀ a ∈ A k, ∃ l : ℝ, 0 < l ∧ (-l) • a ∈ A k) → weakLimits x = {0}) ∧
    ((∀ k, ∃ S : Submodule ℝ H, IsClosed (S : Set H) ∧ A k = S) →
      ∀ v : H, Tendsto (fun n => inner ℝ (x n) v) atTop (𝓝 0)) := by
  sorry

end OMA.S_arxiv_2112_05094
