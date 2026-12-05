import Mathlib

/-!
# OEIS A351386: balanced multiplicative binary words (Rejmer)

Source: https://oeis.org/A351386
Credit: Sudharsan Rajendiran

A binary word is multiplicative if for all `b, c > 1` the digit at position `b * c` is `1` exactly
when the digits at positions `b` and `c` are equal, and balanced if its numbers of `0`s and `1`s
differ by at most one. Start with `a(1) = 1`, `a(2) = 10`; for `j > 2`, if `j` is prime, `a(j)` is
`a(j-1)` with `0` appended; otherwise a digit is appended so that the word stays multiplicative, and if
the resulting `a(j)` is not balanced, the digit at the rightmost possible prime position is changed
(together with the digits at later nonprime positions, to keep multiplicativity) so that `a(j)`
becomes balanced. Krzysztof Rejmer conjectures (see Grytczuk, 2021) that this process never
terminates, i.e. a suitable prime position always exists.

Conventions:
* A multiplicative word of length `j` with first digit `1` is determined by its digits at the primes
  `p ≤ j`: reading `1` as `+1` and `0` as `-1`, the digit at position `i` is the product of the signs
  of the prime factors of `i` counted with multiplicity. We store the prime digits as `f : ℕ → Bool`
  (`true` for `1`); `digit f i` is `1` iff an even number of the prime factors of `i` (with
  multiplicity) have digit `0`.
* `state k` is the prime-digit assignment of `a(k + 1)`, or `none` once the process has terminated.
  For `j = k + 2`: a prime `j` gets digit `0`; if the word of length `j` is then not balanced, the
  largest prime `p ≤ j` whose digit change makes it balanced is changed, and if there is no such
  prime the process terminates. (For prime `j > 2` the word has odd length after a balanced word of
  even length, so it is automatically balanced, as the entry remarks.)
* This definition reproduces the 21 listed terms; the process does not terminate for `j ≤ 300`.
-/

namespace OMA.S_oeis_a351386

/-- The digit at position `i` of the multiplicative word with prime digits `f`. -/
def digit (f : ℕ → Bool) (i : ℕ) : Bool :=
  decide (Even ((i.primeFactorsList.filter (fun p => f p = false)).length))

/-- The number of digits `1` among positions `1, ..., j`. -/
def ones (f : ℕ → Bool) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 j).filter (fun i => digit f i = true)).card

/-- The word of length `j` is balanced: its numbers of `1`s and `0`s differ by at most one. -/
def Balanced (f : ℕ → Bool) (j : ℕ) : Prop :=
  |(2 * ones f j : ℤ) - j| ≤ 1

/-- Change the digit at the prime position `p`. -/
def flip (f : ℕ → Bool) (p : ℕ) : ℕ → Bool :=
  Function.update f p (!f p)

open Classical in
/-- The prime digits of `a(k + 1)`, or `none` if the process has terminated by then. -/
noncomputable def state : ℕ → Option (ℕ → Bool)
  | 0 => some (fun _ => true)
  | k + 1 =>
    match state k with
    | none => none
    | some f =>
      let j := k + 2
      let g := if j.Prime then Function.update f j false else f
      if Balanced g j then some g
      else if ∃ p, p.Prime ∧ p ≤ j ∧ Balanced (flip g p) j then
        some (flip g (Nat.findGreatest (fun p => p.Prime ∧ Balanced (flip g p) j) j))
      else none

theorem main : ∀ k : ℕ, state k ≠ none := by
  sorry

end OMA.S_oeis_a351386
