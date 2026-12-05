import Mathlib

/-!
# Maximum number of subsets of the same size intersecting in at most one point

Source: https://mathoverflow.net/questions/408513
Question by user462634 (MathOverflow, 2021).

Let `1 < m < n`. We consider families `F` of `m`-element subsets of `Fin n` such that any
two distinct sets `A ≠ B` in `F` satisfy `(A ∩ B).card ≤ 1` (linear hypergraphs /
`{0, 1}`-intersecting `m`-uniform families).

Formalized here as a conjunction of:
1. The tight Johnson/packing upper bound: `F.card * (m * (m - 1)) ≤ n * (n - 1)` for every
   such family `F` (equality holds whenever a `2-(n, m, 1)` Steiner system exists).
2. Explicit affine-plane lower bound: for any prime `q ≥ m` with `m * q ≤ n`, there exists
   a valid family `F` of cardinality `q ^ 2` (graphs of affine lines over `ZMod q`).
3. General quadratic lower bound (via Bertrand's postulate): for all `1 < m` and
   `2 * m ^ 2 ≤ n`, there exists a valid family `F` with `n ^ 2 < 4 * m ^ 2 * F.card`.
-/

namespace OMA.S_mo_408513

/-- A family `F` of subsets of `Fin n` is `m`-uniform with pairwise intersections of size at
most `1`. -/
def IsLinearUniformFamily (n m : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card = m) ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)

/-- Tight upper bound and explicit affine-plane / Bertrand lower bounds for the maximum size
of an `m`-uniform family of subsets of `Fin n` intersecting pairwise in at most one point. -/
theorem main :
    (∀ m n : ℕ, 1 < m → m < n →
      ∀ F : Finset (Finset (Fin n)), IsLinearUniformFamily n m F →
        F.card * (m * (m - 1)) ≤ n * (n - 1)) ∧
    (∀ m n q : ℕ, 1 < m → Nat.Prime q → m ≤ q → m * q ≤ n →
      ∃ F : Finset (Finset (Fin n)), IsLinearUniformFamily n m F ∧ F.card = q ^ 2) ∧
    (∀ m n : ℕ, 1 < m → 2 * m ^ 2 ≤ n →
      ∃ F : Finset (Finset (Fin n)), IsLinearUniformFamily n m F ∧ n ^ 2 < 4 * m ^ 2 * F.card) := by
  sorry

end OMA.S_mo_408513
