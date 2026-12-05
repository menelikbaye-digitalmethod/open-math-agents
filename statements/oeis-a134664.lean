import Mathlib

namespace OMA.S_oeis_a134664

open Filter Topology

/-- West's stack-sorting map. At each input, pop smaller entries from
the top of the stack before pushing the new entry. -/
def stackSort (w : List ℕ) : List ℕ :=
  let (output, stack) := w.foldl
    (fun (state : List ℕ × List ℕ) x =>
      (state.1 ++ state.2.takeWhile (fun y => y < x),
        x :: state.2.dropWhile (fun y => y < x))) ([], [])
  output ++ stack

def asWord {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map fun i => (p i).val

noncomputable def countThreeStackSortable (n : ℕ) : ℕ :=
  {p : Equiv.Perm (Fin n) |
    stackSort (stackSort (stackSort (asWord p))) = List.range n}.ncard

/-- The conjectured growth constant of A134664. The bounds express the
estimate `9.69963634535(30)` from Defant, Elvey Price and Guttmann.
Sources: https://oeis.org/A134664 and https://arxiv.org/abs/2009.10439 -/
theorem main :
    ∃ μ : ℝ, 9.69963634505 ≤ μ ∧ μ ≤ 9.69963634565 ∧
      Tendsto (fun n : ℕ =>
        (countThreeStackSortable n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 μ) := by
  sorry

end OMA.S_oeis_a134664
