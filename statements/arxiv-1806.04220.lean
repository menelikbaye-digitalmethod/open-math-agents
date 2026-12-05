import Mathlib

/-!
# Degree of localization versus expected overlap for measures on lattice paths

Source: https://arxiv.org/abs/1806.04220, Proposition 1.4 (Sourav Chatterjee, "Proof of the
path localization conjecture for directed polymers")

Let P_n be the set of nearest-neighbour paths of length n in ℤ^d starting at the origin, each
written as its sequence of n visited vertices (x_1, ..., x_n) with the origin omitted. For two
paths p, p' the overlap |p ∩ p'| is the number of times k with x_k = x'_k. For a probability
measure μ on P_n, with P and P' independent paths of law μ, the paper sets
ℓ(μ, p) = E|P ∩ p| / n, the degree of localization ℓ(μ) = max over p in P_n of ℓ(μ, p)
(Definition 1.1), and the expected overlap ρ(μ) = E|P ∩ P'| / n (equation (1.1)).
Proposition 1.4 states that ℓ(μ)² ≤ ρ(μ) ≤ ℓ(μ) for every probability measure μ on P_n.

Modelling notes. A nearest-neighbour path from the origin is the same thing as its sequence of
n steps, each step being plus or minus a coordinate unit vector; so P_n is represented by the
finite type `LatticePath d n` of step sequences, and `pos p k` is the vertex reached after the steps
0, ..., k (the paper's x_{k+1}). A probability measure on the finite set P_n is a nonnegative
real weight function with total weight 1. Expectations are the corresponding finite sums, and
the maximum over the finite set P_n is written as a supremum.

This is the paper's Proposition 1.4, an auxiliary result. The path localization theorem itself
(Theorem 1.5 of the paper) is not what is stated here.
-/

namespace OMA.S_arxiv_1806_04220

/-- A nearest-neighbour path of length `n` in `ℤ^d` from the origin, encoded by its steps: the
`j`-th step moves along coordinate `(p j).1`, by `+1` if `(p j).2` is true and by `-1`
otherwise. -/
abbrev LatticePath (d n : ℕ) : Type := Fin n → Fin d × Bool

/-- The lattice vector of a single step: plus or minus a coordinate unit vector. -/
def stepVec {d : ℕ} (s : Fin d × Bool) : Fin d → ℤ :=
  fun i => if i = s.1 then (if s.2 then 1 else -1) else 0

/-- The vertex of the path reached after the steps `0, ..., k`. -/
def pos {d n : ℕ} (p : LatticePath d n) (k : Fin n) : Fin d → ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), stepVec (p j)

/-- The overlap `|p ∩ p'|`: the number of times at which the two paths are at the same
vertex. -/
def overlap {d n : ℕ} (p p' : LatticePath d n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => pos p k = pos p' k)).card

/-- `ℓ(μ, p)`: the expected fraction of times a `μ`-distributed path coincides with `p`. -/
noncomputable def ellAt {d n : ℕ} (μ : LatticePath d n → ℝ) (p : LatticePath d n) : ℝ :=
  (∑ q, μ q * (overlap q p : ℝ)) / n

/-- The degree of localization `ℓ(μ)`: the maximum of `ℓ(μ, p)` over all paths `p`. -/
noncomputable def ell {d n : ℕ} (μ : LatticePath d n → ℝ) : ℝ :=
  ⨆ p, ellAt μ p

/-- The expected overlap `ρ(μ)` of two independent `μ`-distributed paths, divided by `n`. -/
noncomputable def rho {d n : ℕ} (μ : LatticePath d n → ℝ) : ℝ :=
  (∑ q, ∑ q', μ q * μ q' * (overlap q q' : ℝ)) / n

theorem main : ∀ (d n : ℕ) (μ : LatticePath d n → ℝ), (∀ p, 0 ≤ μ p) → ∑ p, μ p = 1 →
    ell μ ^ 2 ≤ rho μ ∧ rho μ ≤ ell μ := by
  sorry

end OMA.S_arxiv_1806_04220
