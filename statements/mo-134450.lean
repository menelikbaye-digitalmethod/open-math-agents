import Mathlib

/-!
Source: https://mathoverflow.net/questions/134450
Credit: @joaonevess

The edit assumes a homeomorphism F from the open n-cube onto A whose
coordinate slices have arc length uniformly bounded by K, and asks,
“Does this imply that A is uniformly homeomorphic to Bₙ?”

The ambient unit cube and open unit ball use the Euclidean metric.
A is a subset of the open m-cube, with n ≤ m. Each slice fixes all but
one coordinate of a point of the n-cube and lets that coordinate vary
over (0,1). The other coordinates of such points range over exactly the
parameters in the edit. Arc length is eVariationOn on the open parameter
interval, the supremum of polygonal lengths. Uniform homeomorphism
requires uniform continuity in both directions.

The posted answer discusses the earlier finite-volume suggestion and
proposes a helix. For the coordinate-length question in the edit, the
proof constructs a graph over the open square with equal-height tents
on disjoint squares accumulating at a corner. Each coordinate slice
meets at most one tent. In any homeomorphism from the ball, preimages
of distinct peaks can be arbitrarily close. A connected neighborhood
containing two such preimages has an image that crosses a height gap,
contradicting uniform continuity of the forward map.
-/

namespace OMA.S_mo_134450

open Set

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) : Set (E n) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

abbrev ball (n : ℕ) := Metric.ball (0 : E n) 1

def replaceCoordinate {n : ℕ} (x : cube n) (i : Fin n) (t : Ioo (0 : ℝ) 1) :
    cube n :=
  ⟨WithLp.toLp 2 (Function.update (fun j => x.1 j) i t), by
    intro j
    by_cases h : j = i
    · subst j
      change Function.update (fun j => x.1 j) i (t : ℝ) i ∈ Ioo (0 : ℝ) 1
      rw [Function.update_self]
      exact t.2
    · simpa [Function.update_of_ne h] using x.2 j⟩

def BoundedSlices {n m : ℕ} {A : Set (E m)} (F : cube n ≃ₜ A) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i : Fin n, ∀ x : cube n,
    eVariationOn (fun t : Ioo (0 : ℝ) 1 => (F (replaceCoordinate x i t) : E m)) univ
      < ENNReal.ofReal K

def Claim : Prop :=
  ∀ (n m : ℕ) (A : Set (E m)), n ≤ m → A ⊆ cube m →
    (∃ F : cube n ≃ₜ A, BoundedSlices F) →
    ∃ G : ball n ≃ₜ A, UniformContinuous G ∧ UniformContinuous G.symm

theorem main : Claim := by
  sorry

end OMA.S_mo_134450
