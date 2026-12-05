import Mathlib

/-!
# A detail in the proof of the Motzkin-Straus theorem

Source: https://mathoverflow.net/questions/130479 (Pedro Martins Rodrigues, 13 May 2013).

Let `A` be the adjacency matrix of a simple graph `G` on `n` vertices and consider the quadratic
program `max f(x) = ½ xᵀ A x` subject to `∑ xᵢ = 1`, `xᵢ ≥ 0`. For a local maximum `x` let
`s(x) = {i : xᵢ > 0}` and let `N(i)` be the set of neighbours of `i`. Presentations of the
Motzkin-Straus theorem say: let `i, j ∈ s(x)` and assume without loss of generality that
`∑_{k ∈ N(i)} x_k ≥ ∑_{k ∈ N(j)} x_k`. The question claims that these sums must in fact be equal,
since moving a small amount `ε` of mass from `i` to `j` shows
`∑_{k ∈ N(i)} x_k ≥ ∑_{k ∈ N(j)} x_k` for every `i ∈ s(x)` and every `j`. It asks whether this
is right. `main` states the claim: both the inequality for `i ∈ s(x)` and arbitrary `j`, and
the equality for `i, j ∈ s(x)`.

Conventions: vertices are `Fin n`; a local maximum is a feasible point `x` that is a local
maximum of `f` on the feasible region in the subspace topology (`IsLocalMaxOn`).
-/

namespace OMA.S_mo_130479

/-- The objective `f(x) = ½ xᵀ A x`, where `A` is the adjacency matrix of `G`. -/
noncomputable def f {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) * x i * x j

/-- The feasible region `∑ xᵢ = 1`, `xᵢ ≥ 0`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- `∑_{k ∈ N(i)} x_k`. -/
noncomputable def nbSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.filter (G.Adj i), x k

/-- At a local maximum `x` of the program, `∑_{k ∈ N(i)} x_k ≥ ∑_{k ∈ N(j)} x_k` for every
`i ∈ s(x)` and every `j`; in particular these sums are equal for all `i, j ∈ s(x)`. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ),
      x ∈ simplex n → IsLocalMaxOn (f G) (simplex n) x →
        (∀ i j, 0 < x i → nbSum G x j ≤ nbSum G x i) ∧
          (∀ i j, 0 < x i → 0 < x j → nbSum G x i = nbSum G x j) := by
  sorry

end OMA.S_mo_130479
