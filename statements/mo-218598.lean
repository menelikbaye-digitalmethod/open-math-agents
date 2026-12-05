import Mathlib

/-!
# Symmetric points on symmetric spaces

Source: https://mathoverflow.net/questions/218598 (Shi Q., 18 September 2015).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Let `M` by an `m`-dimensional symmetric space (or a general Riemannian manifold). The finite
> distinct points `p_1, p_2, ⋯, p_n ∈ M` are said symmetric, if for any permutation `σ` on
> `1, 2, ⋯, n`, there exists an isometry `f` of `M` such that `f(p_i) = p_{σ(i)}` for all
> `i = 1, 2, ⋯, n`.
>
> Question 1: Given `M`, for example, `M` is the `m`-sphere, what is the largest integer `n` such
> that there exists symmetric points `p_1, ⋯, p_n ∈ M`?
>
> Question 2: Given `n`, how to determine all possible positions of symmetric `n`-points on `M`?
>
> Question 3: Are there any backgrounds, motivations & related references for symmetric points on
> symmetric spaces?

Reading choices (for the reviewer):

* We formalize Question 1 for the example the asker names, `M` = the round `m`-sphere, for every
  `m : ℕ`: `S^m = Metric.sphere (0 : EuclideanSpace ℝ (Fin (m+1))) 1`, the unit sphere of
  `ℝ^{m+1}`, an `m`-dimensional manifold.
* The metric on `S^m` is the chordal (restricted Euclidean) metric that Mathlib puts on the
  subtype. The isometries of `S^m` for this metric are exactly the isometries for the Riemannian
  (geodesic) metric, since geodesic distance `= 2 arcsin (chord / 2)` is a strictly increasing
  function of the chordal distance; so `S^m ≃ᵢ S^m` is the isometry group the question means.
* An `n`-tuple `p : Fin n → S^m` is symmetric iff its points are distinct (`p` injective) and
  every permutation `σ` of the indices is realized by an isometry `f` with `f (p i) = p (σ i)`.
* "The largest integer `n`" is stated as `IsGreatest` of the set of `n` admitting a symmetric
  `n`-tuple; the claimed value is `m + 2` (the vertices of a regular simplex, as guessed in the
  thread's comments). The statement asserts both that `m + 2` is attained and that it bounds
  every symmetric tuple.
* Questions 2 (classify all symmetric positions) and 3 (background and references) are not
  formalized.
-/

namespace OMA.S_mo_218598

/-- The round `m`-sphere: the unit sphere of `ℝ^{m+1}` with the induced (chordal) metric. -/
abbrev Sphere (m : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1

/-- `p_1, …, p_n` are symmetric: they are distinct, and every permutation of the indices is
induced by an isometry of the sphere. -/
def IsSymmetricTuple {m n : ℕ} (p : Fin n → Sphere m) : Prop :=
  Function.Injective p ∧
    ∀ σ : Equiv.Perm (Fin n), ∃ f : Sphere m ≃ᵢ Sphere m, ∀ i, f (p i) = p (σ i)

/-- Question 1 for the `m`-sphere: the largest number of symmetric points on `S^m` is `m + 2`. -/
theorem main : ∀ m : ℕ,
    IsGreatest {n : ℕ | ∃ p : Fin n → Sphere m, IsSymmetricTuple p} (m + 2) := by
  sorry

end OMA.S_mo_218598
