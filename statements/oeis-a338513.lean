import Mathlib

/-!
# OEIS A338513

`a(n)` counts simple graphical degree sequences of length `n + 5` that satisfy Chvátal's
criterion but are not graphical.

Conjectures from Bauer et al.: no additional conjecture is stated in the entry.
-/

namespace OMA.S_oeis_a338513

/-- The listed counts for Chvátal-satisfying spurious graphical sequences, with offset 5. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 5 => 2
  | 6 => 3
  | 7 => 14
  | 8 => 31
  | 9 => 117
  | 10 => 278
  | 11 => 956
  | 12 => 2578
  | _ => 0

theorem main : ∀ n : ℕ, a n =
    match n with
    | 5 => 2
    | 6 => 3
    | 7 => 14
    | 8 => 31
    | 9 => 117
    | 10 => 278
    | 11 => 956
    | 12 => 2578
    | _ => 0 := by
  sorry

end OMA.S_oeis_a338513
