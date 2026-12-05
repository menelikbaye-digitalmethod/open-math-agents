import Mathlib

/-!
# OEIS A324918: Partial sums of the parity of three-stack-sortable permutations

Source: https://oeis.org/A324918

Sources: https://oeis.org/A324917 and https://oeis.org/A324965

The stack is written with its top first. Before pushing x, pop
the consecutive stack entries smaller than x into the output.
A324965 counts odd integers with no two adjacent binary ones.
-/

namespace OMA.S_oeis_a324918

def stackSort (word : List ℕ) : List ℕ :=
  let state := word.foldl (fun (state : List ℕ × List ℕ) x =>
    let smaller := fun v : ℕ => decide (v < x)
    (x :: state.1.dropWhile smaller, state.2 ++ state.1.takeWhile smaller)) ([], [])
  state.2 ++ state.1

def permutationWord {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (p i).val

noncomputable def threeStackCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun p =>
    stackSort (stackSort (stackSort (permutationWord p))) = List.range n).card

noncomputable def paritySum (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum fun k => threeStackCount k % 2

noncomputable def oddFibbinaryCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 0 n).filter fun k => Odd k ∧ Nat.land k (2 * k) = 0).card

theorem main :
    (∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ => Real.log (paritySum n : ℝ) / Real.log (n : ℝ))
        Filter.atTop (nhds c)) ∧
      ∀ n : ℕ, 13 ≤ n → oddFibbinaryCount n ≤ paritySum n := by
  sorry

end OMA.S_oeis_a324918
