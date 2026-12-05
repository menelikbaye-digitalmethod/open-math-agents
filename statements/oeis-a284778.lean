import Mathlib

/-!
Equality of two counts. Walks use the five allowed steps, stay in the first quadrant and obey the diagonal restrictions. Ordered rooted trees are encoded by their preorder outdegrees and the nonempty queue of remaining child positions at each proper prefix.

Source: https://oeis.org/A284778 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a284778

open Filter Topology
open scoped Classical

abbrev Point := ℤ × ℤ

def move (v : Fin 5) : Point :=
  ![(0,1),(1,0),(1,1),(-1,1),(1,-1)] v

noncomputable def walks (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin (n+1) → Fin 5 =>
    let steps := List.ofFn fun i => move (f i)
    let pts := steps.scanl (· + ·) (0 : Point)
    pts.Nodup ∧ pts.getLast? = some ((n:ℤ),0) ∧
    (∀ p ∈ pts, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
    ∀ q ∈ pts.zip steps,
      (q.2 = (0,1) → q.1.1 ≤ q.1.2) ∧ (q.2 = (1,0) → q.1.2 ≤ q.1.1)).card

noncomputable def trees (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin (n+3) → Fin (n+3) =>
    let degrees := List.ofFn fun i => (f i).val
    3 ≤ (f 0).val ∧ (∀ i, i ≠ 0 → (f i).val ≠ 1) ∧ degrees.sum = n+2 ∧
      ∀ j < n+3, j ≤ (degrees.take j).sum).card

theorem main : ∀ n : ℕ, walks n = trees n := by sorry

end OMA.S_oeis_a284778
