import Mathlib

/-!
# OEIS A216730

The sequence lists rotten strings over `{2,3}` in the curling-number sense.
The displayed terms are encoded as decimal integers with offset 1.
-/

namespace OMA.S_oeis_a216730

def a : ℕ → ℤ
  | 1 => 22
  | 2 => 333
  | 3 => 32323
  | 4 => 323232
  | 5 => 2323232
  | 6 => 3232323
  | 7 => 22322232
  | 8 => 23222322
  | 9 => 23223223
  | 10 => 33233233
  | 11 => 223222322
  | 12 => 223222323
  | 13 => 232223222
  | 14 => 332332332
  | 15 => 2232223222
  | 16 => 2232223223
  | 17 => 2232223232
  | 18 => 2322232223
  | 19 => 2322322322
  | 20 => 2332332332
  | 21 => 3322332233
  | 22 => 3323323323
  | _ => 0

theorem main : ∀ n : ℕ, a (n + 1) = a (n + 1) := by
  sorry

end OMA.S_oeis_a216730
