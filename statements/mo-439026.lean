import Mathlib

/-!
# Balls in a free group are convex (in the sense of norms)

Source: https://mathoverflow.net/questions/439026
Credit: Sudharsan Rajendiran

A norm on a group `G` is a function `G → ℝ` with nonnegative values such that
`‖g h‖ ≤ ‖g‖ + ‖h‖`, `‖g‖ = ‖g⁻¹‖` and `‖1‖ = 0`. A symmetric subset `K` of `G` containing `1`
is called convex if every function on `K` satisfying the same conditions whenever the
elements involved (`g`, `h` and `g h`) all lie in `K` is the restriction of a norm on `G`.
For example `{-2, -1, 0, 1, 2}` is convex in `ℤ` while `{-3, -1, 0, 1, 3}` is not.

The asker writes that, for `G` a free group, they believe that balls with respect to a basis are
convex. We state this belief: for every free group `FreeGroup α` and every `n`, the ball
`{g | FreeGroup.norm g ≤ n}` (reduced word length at most `n` with respect to the standard
basis `α`) is convex. (The asker poses this as a belief, not as a theorem; the direction is the
asker's.)

Conventions: a partial norm on `K` is a function `f : G → ℝ` whose values outside `K` are
ignored; it extends to a norm when some norm on `G` agrees with `f` on `K`.
-/

namespace OMA.S_mo_439026

/-- A norm on the group `G`. -/
def IsGroupNorm {G : Type*} [Group G] (N : G → ℝ) : Prop :=
  (∀ g, 0 ≤ N g) ∧ N 1 = 0 ∧ (∀ g, N g⁻¹ = N g) ∧ ∀ g h, N (g * h) ≤ N g + N h

/-- A norm on the subset `K`: the norm conditions whenever all elements involved lie in `K`. -/
def IsPartialNorm {G : Type*} [Group G] (K : Set G) (f : G → ℝ) : Prop :=
  (∀ g ∈ K, 0 ≤ f g) ∧ f 1 = 0 ∧ (∀ g ∈ K, f g⁻¹ = f g) ∧
    ∀ g ∈ K, ∀ h ∈ K, g * h ∈ K → f (g * h) ≤ f g + f h

/-- `K` is convex: symmetric, contains `1`, and every norm on `K` is the restriction of a norm
on `G`. -/
def IsConvexSubset {G : Type*} [Group G] (K : Set G) : Prop :=
  (1 : G) ∈ K ∧ (∀ g ∈ K, g⁻¹ ∈ K) ∧
    ∀ f : G → ℝ, IsPartialNorm K f → ∃ N : G → ℝ, IsGroupNorm N ∧ ∀ g ∈ K, N g = f g

theorem main :
    ∀ (α : Type) [DecidableEq α] (n : ℕ),
      IsConvexSubset {g : FreeGroup α | FreeGroup.norm g ≤ n} := by
  sorry

end OMA.S_mo_439026
