import Mathlib

/-!
# Cake-cutting and amenable groups

Source: https://mathoverflow.net/questions/97773
Credit: @lucataco

The question (asked by Jon Bannon) first asks, broadly, for fruitful modifications of cake-cutting
fair division problems in which the cake is an amenable group and the preferences are invariant
means, and then gives one precise attempt, which was the body of the original question:

  Let `G` be an infinite discrete amenable group with `n` given distinct left-invariant means
  `μ_1, ..., μ_n`. Is it possible to partition `G` into `n` parts `{K_i}_{i=1}^n` so that
  `μ_j(K_l) ≤ μ_j(K_j)` for all `l, j ∈ {1, 2, ..., n}` and `l ≠ j`?

(An envy-free division: each participant `j` values the own part `K_j` at least as much as any
other part. The inequality is the one displayed in the body of the question; it agrees with the
form proposed in the comment of Pietro Majer.)

Status on the page: not settled. The only answer, by Matthew Daws (answer 97835, not accepted),
proposes to apply the Lyapunov convexity theorem on the Stone-Cech compactification `βG`; after a
remark of Valerio Capraro it concludes only that the vectors `(μ_1(A), ..., μ_n(A))`, `A ⊆ G`, form
a dense subset of a convex set, and ends with the sentence that the author does not see why this
set of vectors need be convex. The proof submitted with this statement is ours; it shows that the
answer is yes, and that one can even make `μ_j(K_i) = 1/n` for all `i` and `j`.

What `main` states: exactly the displayed question, read as the claim that such a partition always
exists. For every infinite discrete group `G`, every `n ≥ 1` and every family `μ_1, ..., μ_n` of
pairwise distinct left-invariant means on `G`, there are sets `K_1, ..., K_n ⊆ G`, nonempty,
pairwise disjoint, with union `G`, such that `μ_j(K_l) ≤ μ_j(K_j)` for all `l ≠ j`.

Encoding.
* A mean is a mean on `ℓ^∞(G)`: `LeftInvariantMean G` is a real linear functional on the space
  `G →ᵇ ℝ` of bounded real functions on `G` (Mathlib's bounded continuous functions; `G` carries the
  discrete topology, so every function is continuous) which is positive (`m f ≥ 0` if `f ≥ 0`
  pointwise), normalised (`m 1 = 1`) and left-invariant: `m (x ↦ f (g⁻¹ x)) = m f` for all `g` and
  `f`. Real scalars are used; a mean on the complex `ℓ^∞(G)` is determined by its restriction to
  real functions.
* `μ_j(K)` is the value of the mean on the indicator function of `K`
  (`LeftInvariantMean.onSet`).
* `Distinct` is `Function.Injective μ`. `Infinite` is `[Infinite G]`. `Discrete` is
  `[DiscreteTopology G]`.
* `Amenable` is not a separate hypothesis: a group is amenable exactly when it has a left-invariant
  mean, so for `n ≥ 1` the means `μ_j` themselves witness it (and Mathlib has no definition of an
  amenable group).
* `n ≥ 1` (`0 < n`): the question lists means `μ_1, ..., μ_n` and asks for a partition of `G` into
  `n` parts, which is impossible for `n = 0` because `G` is not empty.
* A partition into `n` parts is a family `K : Fin n → Set G` of nonempty, pairwise disjoint sets
  with union `G`.

Not stated here: the broad opening question (which modifications of fair division problems are
fruitful), which is not a mathematical claim.
-/

namespace OMA.S_mo_97773

universe u

open scoped BoundedContinuousFunction

/-- A left-invariant mean on the discrete group `G`: a positive, normalised linear functional on
the bounded real functions on `G` that is invariant under left translation. -/
structure LeftInvariantMean (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] where
  /-- The functional on `ℓ^∞(G)`. -/
  toFun : (G →ᵇ ℝ) →ₗ[ℝ] ℝ
  /-- Positivity. -/
  nonneg' : ∀ f : G →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ toFun f
  /-- Normalisation: the constant function `1` has mean `1`. -/
  map_one' : toFun 1 = 1
  /-- Left invariance: the left translate `x ↦ f (g⁻¹ x)` has the same mean as `f`. -/
  map_translate' : ∀ (g : G) (f : G →ᵇ ℝ),
    toFun (f.compContinuous ⟨fun x => g⁻¹ * x, continuous_of_discreteTopology⟩) = toFun f

/-- The value `μ(K)` of a mean on a subset `K` of `G`: the mean of the indicator function of
`K`. -/
noncomputable def LeftInvariantMean.onSet {G : Type u} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (m : LeftInvariantMean G) (K : Set G) : ℝ :=
  m.toFun (BoundedContinuousFunction.indicator K (isClopen_discrete K))

theorem main : ∀ (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Infinite G]
    (n : ℕ), 0 < n → ∀ μ : Fin n → LeftInvariantMean G, Function.Injective μ →
    ∃ K : Fin n → Set G,
      (∀ i, (K i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧ (⋃ i, K i) = Set.univ ∧
      ∀ j l, l ≠ j → (μ j).onSet (K l) ≤ (μ j).onSet (K j) := by
  sorry

end OMA.S_mo_97773
