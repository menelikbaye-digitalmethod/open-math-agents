import Mathlib

/-!
# Can a laser hit all the mirrors out of order?

Source: https://mathoverflow.net/questions/435493 (felipeh, 29 November 2022)
Credit: @sobrien032

Question (MathOverflow 435493, felipeh, 29 November 2022). A "cycle" is a sequence of distinct
points `X = (x_1, ..., x_k)` in `ℝ^3` with cyclic indexing `x_{k+1} = x_1` and `x_0 = x_k`,
unit velocity vectors `v_j = (x_{j+1} - x_j) / |x_{j+1} - x_j|`, normal vectors
`n_j = (v_j - v_{j-1}) / |v_j - v_{j-1}|`, and reflection angles
`θ_j = arccos(-v_j · v_{j-1})`. "The question is as follows: can there exist a nontrivial
permutation of the cycle which keeps the normal vectors `n_j` and the angles `θ_j` fixed? In other
words, is it possible to set up a finite set of mirrors that admits two distinct periodic
trajectories that each hit all of the mirrors with the same angles of reflection?"

`main` states the affirmative answer.

Conventions:
* Points lie in `EuclideanSpace ℝ (Fin 3)` and a cycle of length `k` is indexed by `Fin k`
  (`0, ..., k - 1`) with cyclic successor `next` and predecessor `prev` wrapping modulo `k`,
  matching the post's explicit cyclic indexing `x_{k+1} = x_1` and `x_0 = x_k` (fixing the
  first paragraph's slip "returning to `x_k`", which the third paragraph states as "returning to
  `x_1`").
* `velocity`, `normal`, and `reflectionAngle` transcribe the post's formulas verbatim using the
  Euclidean norm and inner product on `EuclideanSpace ℝ (Fin 3)` and `Real.arccos`.
* `IsValidCycle` requires the points `X j` to be pairwise distinct (`Function.Injective X`),
  every turn to be nonzero (`velocity X j ≠ velocity X (prev j)`) so that the denominator
  `‖v_j - v_{j-1}‖` of `n_j` does not vanish, and no mirror `X m` to lie on the open line
  segment `openSegment ℝ (X j) (X (next j))` between consecutive mirrors (capturing the physical
  mirror interpretation that the beam bounces off each mirror in order without passing straight
  through an intervening mirror; without this condition, collinear mirrors in a plane allow a
  degenerate solution where rays pass through other mirrors without changing velocity).
* `IsTrivialPerm σ` holds when `σ` is a cyclic shift (`∀ j, σ (next j) = next (σ j)`) or a
  cyclic reversal (`∀ j, σ (next j) = prev (σ j)`), which trace the exact same geometric
  periodic trajectory and preserve `n_j` and `θ_j` for every cycle. Requiring `¬ IsTrivialPerm σ`
  excludes these trivial permutations (and automatically implies `4 ≤ k`).
* Normals and angles are compared at the same physical mirror: at step `i` of the permuted cycle
  `X ∘ σ`, the beam visits mirror `X (σ i)`, so we require `normal (X ∘ σ) i = normal X (σ i)`
  and `reflectionAngle (X ∘ σ) i = reflectionAngle X (σ i)` for all `i : Fin k`.
-/

namespace OMA.S_mo_435493

/-- Cyclic successor on `Fin k`, representing `j + 1` with `k + 1 = 1`. -/
def next {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- Cyclic predecessor on `Fin k`, representing `j - 1` with `0 = k`. -/
def prev {k : ℕ} (j : Fin k) : Fin k :=
  ⟨(j.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- The unit velocity vector `v_j = (x_{j+1} - x_j) / |x_{j+1} - x_j|`. -/
noncomputable def velocity {k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin 3)) (j : Fin k) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖X (next j) - X j‖⁻¹ • (X (next j) - X j)

/-- The mirror normal vector `n_j = (v_j - v_{j-1}) / |v_j - v_{j-1}|`. -/
noncomputable def normal {k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin 3)) (j : Fin k) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖velocity X j - velocity X (prev j)‖⁻¹ • (velocity X j - velocity X (prev j))

/-- The reflection angle `θ_j = arccos(-v_j · v_{j-1})`. -/
noncomputable def reflectionAngle {k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin 3)) (j : Fin k) : ℝ :=
  Real.arccos (-inner ℝ (velocity X j) (velocity X (prev j)))

/-- A cycle is valid when its mirrors are pairwise distinct, every turn has `v_j ≠ v_{j-1}`
(so `n_j` is well-defined), and no mirror lies on the open segment between consecutive mirrors. -/
def IsValidCycle {k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective X ∧
    (∀ j : Fin k, velocity X j ≠ velocity X (prev j)) ∧
    (∀ j m : Fin k, X m ∉ openSegment ℝ (X j) (X (next j)))

/-- A permutation of `Fin k` is trivial for a cycle if it is a cyclic shift or cyclic reversal,
preserving the undirected periodic trajectory. -/
def IsTrivialPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Prop :=
  (∀ j : Fin k, σ (next j) = next (σ j)) ∨ (∀ j : Fin k, σ (next j) = prev (σ j))

/-- There exists a finite mirror cycle in `ℝ^3` admitting a nontrivial permutation that defines
a valid periodic trajectory preserving every mirror's normal vector and reflection angle. -/
theorem main :
    ∃ (k : ℕ) (X : Fin k → EuclideanSpace ℝ (Fin 3)) (σ : Equiv.Perm (Fin k)),
      IsValidCycle X ∧
      IsValidCycle (X ∘ σ) ∧
      ¬ IsTrivialPerm σ ∧
      (∀ i : Fin k, normal (X ∘ σ) i = normal X (σ i)) ∧
      (∀ i : Fin k, reflectionAngle (X ∘ σ) i = reflectionAngle X (σ i)) := by
  sorry

end OMA.S_mo_435493
