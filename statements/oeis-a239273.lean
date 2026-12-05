import Mathlib

/-!
# Surface correction to the count of square domicule tilings

Sources: https://oeis.org/A239273 and https://oeis.org/A401669.
A tiling is represented by a fixed-point-free involution of the cells
whose pairs have row and column displacements at most one. The entropy
per cell is s, so the factor d in the source equals exp(4s).
-/

namespace OMA.S_oeis_a239273

open Filter
open scoped Topology

abbrev Cell (n : ℕ) := Fin (2 * n) × Fin (2 * n)

noncomputable def tilingCount (n : ℕ) : ℕ :=
  Nat.card {mate : Cell n → Cell n // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧
      Nat.dist (mate u).1.val u.1.val ≤ 1 ∧ Nat.dist (mate u).2.val u.2.val ≤ 1}

theorem main :
    ∃ c f s : ℝ, 0 < c ∧ 1 < f ∧ 0 < s ∧
      Tendsto (fun n : ℕ => Real.log (tilingCount n : ℝ) / (4 * (n : ℝ)^2))
        atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ => (tilingCount n : ℝ) /
        (c * (Real.exp (4 * s)) ^ (n ^ 2) / f ^ n)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a239273
