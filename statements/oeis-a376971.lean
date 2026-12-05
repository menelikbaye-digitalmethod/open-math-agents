import Mathlib

/-!
# OEIS A376971: polycubes of size n with full symmetry

Source: https://oeis.org/A376971
Credit: Sudharsan Rajendiran

A376971(n) is the number of (free) polycubes of size `n` whose symmetry group is the full
symmetry group of the cube (all 48 isometries, class G). Pontus von Brömssen conjectured
(Oct 2024) that for `n ≥ 62`, `a(n) > a(n-1)` if and only if `n` is a multiple of 6. We state
exactly this.

Conventions: a unit cube is indexed by a point of `ℤ³` (written `Fin 3 → ℤ`), and two cubes are
face-adjacent when their indices are at L1 distance 1. A polycube is a finite, nonempty set of
cubes that is connected under face adjacency. The 48 symmetries of the cube act on `ℤ³` as
signed permutations of the coordinates, `v ↦ (i ↦ s i * v (σ i))` with `s i = ±1`. A polycube
has full symmetry when its image under each of them is a translate of itself; such a polycube
is then equal up to translation to all of its images, so free polycubes with full symmetry are
counted as translation classes, each represented by its unique translate whose coordinates are
all nonnegative and each attain the value `0`.
-/

namespace OMA.S_oeis_a376971

/-- Face adjacency of unit cubes indexed by `ℤ³`. -/
def adj : SimpleGraph (Fin 3 → ℤ) :=
  SimpleGraph.fromRel fun u v => ∑ i, |u i - v i| = 1

/-- The signed coordinate permutation `v ↦ (i ↦ s i * v (σ i))`. -/
def act (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => s i * v (σ i)

/-- `S` is a normalized polycube of size `n` with full symmetry. -/
def IsFull (n : ℕ) (S : Finset (Fin 3 → ℤ)) : Prop :=
  S.card = n ∧ (adj.induce (S : Set (Fin 3 → ℤ))).Connected ∧
    (∀ v ∈ S, ∀ i, 0 ≤ v i) ∧ (∀ i, ∃ v ∈ S, v i = 0) ∧
    ∀ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ), (∀ i, s i = 1 ∨ s i = -1) →
      ∃ t : Fin 3 → ℤ, S.image (act σ s) = S.image (fun v => v + t)

/-- A376971(n): the number of polycubes of size `n` with full symmetry. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull n S}

theorem main : ∀ n : ℕ, 62 ≤ n → (a (n - 1) < a n ↔ 6 ∣ n) := by
  sorry

end OMA.S_oeis_a376971
