import Mathlib

/-!
# OEIS A377335: fully symmetric polycubes with 8n cells centered at a cube corner

Source: https://oeis.org/A377335
Credit: Sudharsan Rajendiran

A377335(n) is the number of polycubes with `8n` cells that have full symmetry (all 48
isometries of the cube, class G) and whose rotation point of the symmetries is the common corner
of 8 cells (cells that may or may not belong to the polycube). Pontus von Brömssen conjectured
that `a(n) < a(n-1)` if and only if `n ≡ 2 (mod 3)`. We state this for every `n ≥ 2` (the
range where `a(n-1)` is defined, offset 1).

Conventions: a unit cube is indexed by its lowest corner, a point of `ℤ³` (written
`Fin 3 → ℤ`), and two cubes are face-adjacent when their indices are at L1 distance 1. A
polycube is a finite, nonempty set of cubes that is connected under face adjacency. The 48
symmetries of the cube act on indices as signed permutations of the coordinates,
`v ↦ (i ↦ s i * v (σ i))` with `s i = ±1`. A polycube has full symmetry when its image under
each of them is a translate of itself; such a polycube equals up to translation all of its
images, so these are counted as translation classes, each represented by its unique translate
whose coordinates are all nonnegative and each attain the value `0`. The center of symmetry is
a cube corner exactly when the point reflection `v ↦ -v` maps the polycube to its translate by
a vector `t` with all coordinates odd (the reflection through a corner `p` sends cube `v` to cube
`2p - 1 - v`, while the reflection through a cube center sends it to `2p - v`).
-/

namespace OMA.S_oeis_a377335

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

/-- The center of symmetry of `S` is a cube corner. -/
def CornerCentered (S : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ t : Fin 3 → ℤ, (∀ i, Odd (t i)) ∧
    S.image (act 1 (fun _ => -1)) = S.image (fun v => v + t)

/-- A377335(n): the number of fully symmetric polycubes with `8n` cells centered at a corner. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {S : Finset (Fin 3 → ℤ) | IsFull (8 * n) S ∧ CornerCentered S}

theorem main : ∀ n : ℕ, 2 ≤ n → (a n < a (n - 1) ↔ n % 3 = 2) := by
  sorry

end OMA.S_oeis_a377335
