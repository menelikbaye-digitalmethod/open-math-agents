import Mathlib

/-!
# OEIS A288247: Minimum area of lattice polygons with distinct edge directions

Source: https://oeis.org/A288247

Both coordinate lists independently permute 1 through n. Distinct
edges cannot be parallel, and nonadjacent segments are disjoint.
Adjacent edges already share a vertex and their nonparallel lines
ensure that it is their sole intersection. The shoelace sum computes
twice the area. The conjecture says its minimum is n-2 for n>15.
-/

open scoped BigOperators

namespace OMA.S_oeis_a288247

def nextVertex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def point {n : ℕ} (x y : Equiv.Perm (Fin n)) (i : Fin n) : ℤ × ℤ :=
  ((x i).val + 1, (y i).val + 1)

def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

def overReals (u : ℤ × ℤ) : ℝ × ℝ := (u.1, u.2)

def Valid {n : ℕ} (v : Fin n → ℤ × ℤ) : Prop :=
  (∀ i j, i ≠ j →
    det (v (nextVertex i) - v i) (v (nextVertex j) - v j) ≠ 0) ∧
  ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
    Disjoint (segment ℝ (overReals (v i)) (overReals (v (nextVertex i))))
      (segment ℝ (overReals (v j)) (overReals (v (nextVertex j))))

def twiceArea {n : ℕ} (v : Fin n → ℤ × ℤ) : ℕ :=
  (∑ i : Fin n, det (v i) (v (nextVertex i))).natAbs

theorem main : ∀ n : ℕ, 15 < n →
    IsLeast {a : ℕ | ∃ x y : Equiv.Perm (Fin n),
      Valid (point x y) ∧ twiceArea (point x y) = a} (n - 2) := by
  sorry

end OMA.S_oeis_a288247
