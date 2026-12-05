import Mathlib

/-!
# OEIS A345453: Unimodality of the optimist sorting distribution

Source: https://oeis.org/A345453

Leave the fixed positions alone. In increasing order of the remaining positions,
rotate their letters right just far enough to put the first remaining letter in
its destination. Count the permutations that first reach the identity at step k.
-/

namespace OMA.S_oeis_a345453

def step {n : ℕ} (p : Fin n → Fin n) : Fin n → Fin n :=
  let positions := (List.finRange n).filter fun i => p i != i
  match positions.head? with
  | none => p
  | some first =>
    let letters := positions.map p
    let shift := positions.idxOf (p first)
    fun i =>
      if p i = i then i
      else letters.getD ((positions.idxOf i + positions.length - shift) % positions.length) (p i)

noncomputable def count (n k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun p =>
    IsLeast {j : ℕ | (step^[j]) (fun i => p i) = id} k).card

theorem main :
    ∀ n : ℕ, 0 < n → ∃ peak < n,
      (∀ k < peak, count n k ≤ count n (k + 1)) ∧
      (∀ k, peak ≤ k → k + 1 < n → count n (k + 1) ≤ count n k) := by
  sorry

end OMA.S_oeis_a345453

