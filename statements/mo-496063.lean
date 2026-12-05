import Mathlib

/-!
# Mean distance and mean sphere hitting times in a Cayley graph

Source: https://mathoverflow.net/questions/496063
Credit: @harryxo

The question proposes that if the expected distance after n steps grows
on the order of n to the power β, then the expected time to first hit
the sphere of radius r is bounded above on the order of r to the power 1/β.

Formalization notes
* The walk takes independent uniform steps in a finite symmetric generating
  set without the identity, as in the simple undirected Cayley graph.
  Word length is the least length of a list of generators with a given product.
* The finite-horizon mean distance is computed by averaging over the next
  step and recursing on the remaining steps, starting at the identity.
* Unit graph steps cannot jump over an integer sphere. For a walk started
  inside the ball, stopping when the word length reaches or exceeds the
  radius therefore gives the first sphere hitting time. The expectation
  is the supremum of the expectations with a finite time cutoff, in
  nonnegative extended reals so that an infinite mean is represented.
* The two growth comparisons assert eventual bounds with positive real
  constants. A disproof would give a walk satisfying the mean-distance
  comparison for which every such eventual hitting-time bound fails.
-/

open scoped BigOperators

namespace OMA.S_mo_496063

variable {G : Type*} [Group G]

noncomputable def wordLength (s : Finset G) (x : G) : ℕ :=
  sInf {n | ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x ∧ w.length = n}

noncomputable def average (s : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ a ∈ s, f (x * a)) / (s.card : ℝ)

noncomputable def meanDistance (s : Finset G) : ℕ → G → ℝ
  | 0 => fun x => (wordLength s x : ℝ)
  | n + 1 => average s (meanDistance s n)

noncomputable def truncatedTime (s : Finset G) (r : ℕ) : ℕ → G → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x =>
      if wordLength s x < r then 1 + average s (truncatedTime s r n) x else 0

noncomputable def meanHittingTime (s : Finset G) (r : ℕ) : ENNReal :=
  ⨆ n, ENNReal.ofReal (truncatedTime s r n 1)

theorem main :
    ∀ (G : Type) [Group G] [Infinite G] (s : Finset G),
      s.Nonempty →
      (1 : G) ∉ s →
      (∀ a ∈ s, a⁻¹ ∈ s) →
      (∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) →
      ∀ β : ℝ, 0 < β →
        (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
          c * (n : ℝ) ^ β ≤ meanDistance s n 1 ∧
          meanDistance s n 1 ≤ C * (n : ℝ) ^ β) →
        ∃ K : ℝ, 0 < K ∧ ∃ R : ℕ, ∀ r ≥ R,
          meanHittingTime s r ≤ ENNReal.ofReal (K * (r : ℝ) ^ (1 / β)) := by
  sorry

end OMA.S_mo_496063
