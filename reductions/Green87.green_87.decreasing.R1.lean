import FormalConjectures.GreensOpenProblems.«87»

/-!
# Reduction of Green's Open Problem 87 (Cameron's monotonicity conjecture for fixed k-sets)

Let `p(k) = lim_{n -> ∞} i(n, k)` be the limiting probability that a uniformly random permutation
of `Fin n` preserves some subset of cardinality `k`. Cameron (2010) conjectured that `p` is
strictly decreasing (`StrictAnti p`), which by `strictAnti_nat_of_succ_lt` is equivalent to
`p (k + 1) < p k` for every `k : ℕ`.

Here `H1` isolates the initial monotonicity inequalities `p 2 < p 1` and `p 1 < p 0` (which
follow from exact combinatorial recurrences for permutations without 1-cycles and 2-cycles),
while `H2` isolates the open monotonicity problem `p (k + 1) < p k` for all `k ≥ 2`.

Credit: @IvanWest33
-/

namespace OMA.R_Green87_green_87_decreasing_R1

open Filter Topology

/-- The initial strict inequalities `p 2 < p 1` and `p 1 < p 0` for the limiting fixed-set
probabilities `p(k) = lim_{n -> ∞} i(n, k)`. -/
def H1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    p 2 < p 1 ∧ p 1 < p 0

/-- The remaining strict inequalities `p (k + 1) < p k` for all `k ≥ 2`. -/
def H2 : Prop :=
  ∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n ↦ Green87.i n k) atTop (𝓝 (p k))) →
    ∀ k : ℕ, 2 ≤ k → p (k + 1) < p k

theorem main :
    H1 → H2 → type_of% @Green87.green_87.decreasing := by
  intro h1 h2 p hp
  refine strictAnti_nat_of_succ_lt fun k => ?_
  match k with
  | 0 => exact (h1 p hp).2
  | 1 => exact (h1 p hp).1
  | k + 2 => exact h2 p hp (k + 2) (by omega)

end OMA.R_Green87_green_87_decreasing_R1
