import Mathlib

/-!
# All integers from the smallest digit stream with a window filter, for `D = B = 4`

Source: https://mathoverflow.net/questions/164749 (asked by bobuhito)

Represent integers with `D` digits, each digit taking `B` values. The question asks whether one
can choose a single cyclic (repeating) stream of `B^D` digits and `D` relative window positions
in that stream such that, as the windows slide along one period of the stream, every `D`-digit
integer comes out exactly once per cycle. The asker writes that they are actually looking for an
answer for `D = 4` and `B = 4` if there is no general method.

Formalization notes:
* We formalize the case `D = B = 4` that the asker singles out.
* Digits are taken in `Fin 4` (a relabeling of the asker's digit values `1, ..., 4`).
* The cyclic stream is a function `s : Fin 256 → Fin 4` (one period), the window positions are
  `p : Fin 4 → Fin 256`, and shifting along the cycle is addition in `Fin 256`.
* Every `4`-digit word appearing exactly once per cycle means that the map sending a shift `t`
  to the word `j ↦ s (t + p j)` is a bijection from `Fin 256` onto `Fin 4 → Fin 4`.
-/

namespace OMA.S_mo_164749

/-- A cyclic stream of `256` base-`4` digits and four window positions reading every `4`-digit
word exactly once per period. -/
theorem main : ∃ s : Fin 256 → Fin 4, ∃ p : Fin 4 → Fin 256,
    Function.Bijective (fun t : Fin 256 => fun j : Fin 4 => s (t + p j)) := by
  sorry

end OMA.S_mo_164749
