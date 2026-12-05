import Mathlib

/-!
# Zeckendorf representations

The question looks for an analogue, for real numbers, of the Ostrowski numeration, which generalizes the
Zeckendorf representation of integers. Formalized here: that representation: the Fibonacci numbers
indexed by `zeckendorf n` add up to `n`.

Source: https://mathoverflow.net/questions/181963
-/

namespace OMA.S_mo_181963

theorem main : ∀ n : ℕ, ((Nat.zeckendorf n).map Nat.fib).sum = n := by
  sorry

end OMA.S_mo_181963
