import Mathlib

/-!
# Self-avoiding walks: the count is 2d times the count with a fixed first step

Source: https://arxiv.org/abs/2310.07564, Theorems 2.6 and 2.7 (Udrea Păun, "GG Method in Action:
Pivot+ Algorithm for Self-avoiding Walk")

Let d ≥ 1 and N ≥ 1. An N-step self-avoiding walk on ℤ^d (Definition 2.1) is a sequence
ω_0, ..., ω_N of pairwise distinct points of ℤ^d with ω_0 = 0 and every step ω_{i+1} - ω_i of
Euclidean length 1. Let Ω_N be the set of these walks, c_N its cardinality, and for a unit
vector g of ℤ^d let K_(0,g) be the set of walks in Ω_N whose first step is g; put
a_N = |K_(0,e_1)|.

* Theorem 2.6 (the cardinality part for M = 1): all the sets K_(0,g), g a unit vector of ℤ^d,
  have the same cardinality a_N.
* Theorem 2.7: c_N = 2d · a_N.

Modelling notes. A walk is a function `Fin (N + 1) → Fin d → ℤ`; a step has Euclidean length 1
exactly when the sum of the squares of its integer coordinates is 1; distinctness of the points is
injectivity. The vector e_1 is `Pi.single ⟨0, _⟩ 1`, and since N ≥ 1 the index `1 : Fin (N + 1)`
is the first point after the origin. All sets involved are finite, so `Set.ncard` is their number
of elements. The partition statement of Theorem 2.6 for general M and its probabilistic
reformulation (each K_(0,g) has uniform probability 1/(2d)) are not restated separately; the paper's
main subject, the pivot+ algorithm and its convergence, is not what is stated here.
-/

namespace OMA.S_arxiv_2310_07564

/-- `w` is an `N`-step self-avoiding walk on `ℤ^d`: it starts at the origin, every step has
Euclidean length 1 (the squares of the coordinates of the step sum to 1), and its points are
pairwise distinct. -/
def IsSAW (d N : ℕ) (w : Fin (N + 1) → Fin d → ℤ) : Prop :=
  w 0 = 0 ∧ (∀ i : Fin N, ∑ j, (w i.succ j - w i.castSucc j) ^ 2 = 1) ∧ Function.Injective w

/-- The set `K_(0,g)` of `N`-step self-avoiding walks on `ℤ^d` whose first step is `g`. -/
def firstStepWalks (d N : ℕ) (g : Fin d → ℤ) : Set (Fin (N + 1) → Fin d → ℤ) :=
  {w | IsSAW d N w ∧ w 1 = g}

theorem main : ∀ (d N : ℕ) (hd : 1 ≤ d), 1 ≤ N →
    (∀ g : Fin d → ℤ, ∑ j, g j ^ 2 = 1 →
      (firstStepWalks d N g).ncard = (firstStepWalks d N (Pi.single ⟨0, hd⟩ 1)).ncard) ∧
    {w : Fin (N + 1) → Fin d → ℤ | IsSAW d N w}.ncard =
      2 * d * (firstStepWalks d N (Pi.single ⟨0, hd⟩ 1)).ncard := by
  sorry

end OMA.S_arxiv_2310_07564
