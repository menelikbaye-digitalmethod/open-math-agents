import Mathlib

/-!
# OEIS A397619

Source: https://oeis.org/A397619

The conjecture is that there is a permutation of `1, …, n` for every `n`
whose adjacent entries have prime product plus one. A permutation of `Fin n`
represents these entries by adding one to each value. The adjacency
condition is vacuous when the permutation has fewer than two entries.
-/

namespace OMA.S_oeis_a397619

theorem main :
    ∀ n : ℕ, ∃ p : Equiv.Perm (Fin n),
      ∀ j k : Fin n, k.val = j.val + 1 →
        Nat.Prime ((p j).val.succ * (p k).val.succ + 1) := by
  sorry

end OMA.S_oeis_a397619
