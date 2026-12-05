import Mathlib

/-!
# The pigeonhole principle

The question asks about the reverse mathematics of Siegel's lemma, whose proof is a counting argument
by the pigeonhole principle. Formalized here: that principle: a map from `m` objects to `n < m` boxes
sends two different objects to the same box.

Source: https://mathoverflow.net/questions/420032
-/

namespace OMA.S_mo_420032

theorem main : ∀ (m n : ℕ) (f : Fin m → Fin n), n < m → ∃ i j, i ≠ j ∧ f i = f j := by
  sorry

end OMA.S_mo_420032
