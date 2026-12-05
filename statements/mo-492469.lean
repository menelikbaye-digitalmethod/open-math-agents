import Mathlib

/-!
# Fermat's little theorem

The question asks whether witnessing theorems of bounded arithmetic extract programs from proofs, with
Fermat's little theorem among its examples. Formalized here: that theorem: for a prime `p`, every nonzero
residue `a` mod `p` satisfies `a^(p - 1) = 1`.

Source: https://mathoverflow.net/questions/492469
-/

namespace OMA.S_mo_492469

theorem main : ∀ p : ℕ, p.Prime → ∀ a : ZMod p, a ≠ 0 → a ^ (p - 1) = 1 := by
  sorry

end OMA.S_mo_492469
