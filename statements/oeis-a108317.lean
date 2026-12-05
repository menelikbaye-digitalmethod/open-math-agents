import Mathlib

/-!
# A108317: Smallest a(n) such that a(n) n's plus a(n) is prime, or 0 if no such a(n) exists

Source: https://oeis.org/A108317
Credit: @Cameron-Lyons

Definition (OEIS, verbatim): "Smallest a(n) such that a(n) n's plus a(n) is prime, or 0 if no
such a(n) exists." Offset 1. Example (verbatim): "a(13)=4: 4 13s plus 4 = 13131313+4 = 13131317,
which is prime." So "k n's" is the number whose decimal expansion is `k` copies of the decimal
expansion of `n`, written one after the other (`repeatDigits n k` below).

Comment (verbatim in the entry): "Some or all of the zero values are merely conjectures."
- N. J. A. Sloane.

The listed data `a(1), ..., a(78)` has `a(n) = 0` exactly at
`n = 5, 8, 11, 14, 17, 20, 21, 23, 26, 29, 32, 35, 38, 41, 43, 44, 47, 50, 53, 54, 56, 59, 62,
65, 68, 71, 74, 76, 77`. By the definition, `a(n) = 0` means that `k n's + k` is prime for no
`k ≥ 1`, so `main` states that all these zeros are correct.

## Encoding

* `Nat.digits 10 n` is the little-endian digit list of `n`; concatenating `k` copies of it and
  reading the result back with `Nat.ofDigits 10` gives the decimal concatenation of `k` copies of
  `n` (all blocks are equal, so the order of the blocks does not matter).
-/

namespace OMA.S_oeis_a108317

/-- The number written with `k` copies of the decimal expansion of `n` ("k n's"). -/
def repeatDigits (n k : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.replicate k (Nat.digits 10 n)).flatten

/-- The zero values of A108317 in the listed data are correct: for each listed `n` with
`a(n) = 0` there is no `k ≥ 1` such that `k` copies of `n` followed by adding `k` is prime. -/
theorem main :
    ∀ n ∈ ({5, 8, 11, 14, 17, 20, 21, 23, 26, 29, 32, 35, 38, 41, 43, 44, 47, 50, 53, 54, 56,
        59, 62, 65, 68, 71, 74, 76, 77} : Finset ℕ),
      ∀ k : ℕ, 0 < k → ¬ (repeatDigits n k + k).Prime := by
  sorry

end OMA.S_oeis_a108317
