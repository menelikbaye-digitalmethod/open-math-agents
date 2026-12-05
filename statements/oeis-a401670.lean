import Mathlib

/-!
# Asymptotic count of domicule tilings on a torus

Sources: https://oeis.org/A401670 and https://oeis.org/A401669.
A tiling is a fixed-point-free involution sending each cell to a
king-move neighbor. The two diagonals of a square may both be used.
For torus sizes at least four this is the simple king's graph. The two
smaller sizes have no effect on the limit. The entropy s is defined
by the limit of the free-square log count per cell.
-/

namespace OMA.S_oeis_a401670

open Filter
open scoped Topology

abbrev Cell (n : ℕ) := Fin (2 * n) × Fin (2 * n)

def Near (wrap : Bool) (n : ℕ) (x y : Fin (2 * n)) : Prop :=
  Nat.dist x.val y.val ≤ 1 ∨ (wrap = true ∧ Nat.dist x.val y.val + 1 = 2 * n)

noncomputable def tilingCount (wrap : Bool) (n : ℕ) : ℕ :=
  Nat.card {mate : Cell n → Cell n // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Near wrap n (mate u).1 u.1 ∧ Near wrap n (mate u).2 u.2}

theorem main :
    ∃ s : ℝ,
      Tendsto (fun n : ℕ => Real.log (tilingCount false n : ℝ) / (4 * (n : ℝ)^2))
        atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ => (tilingCount true n : ℝ) /
        (2 * Real.exp (4 * s * (n : ℝ)^2))) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a401670
