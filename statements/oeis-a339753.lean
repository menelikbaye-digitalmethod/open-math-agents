import Mathlib

/-!
# The 494th term of OEIS A339753

Source: https://oeis.org/A339753 (Claudio Meller and Hans Havermann).
Credit: @darylmartis

Use American short-scale English, with "one hundred eight" as in the
entry. Only letters count. Spaces and hyphens can therefore be omitted.
Six groups of three decimal digits suffice for every number in the claim.

If a letter has occurred fewer than n times through the preceding name,
and at least n times through the current name, its nth occurrence is in
the current name. Membership is counted once even if several letters qualify.
The rank is one-based and number names start at one.
-/

namespace OMA.S_oeis_a339753

def small : List (List Char) := [[], ['o', 'n', 'e'], ['t', 'w', 'o'], ['t', 'h', 'r', 'e', 'e'], ['f', 'o', 'u', 'r'], ['f', 'i', 'v', 'e'], ['s', 'i', 'x'],
  ['s', 'e', 'v', 'e', 'n'], ['e', 'i', 'g', 'h', 't'], ['n', 'i', 'n', 'e'], ['t', 'e', 'n'], ['e', 'l', 'e', 'v', 'e', 'n'], ['t', 'w', 'e', 'l', 'v', 'e'], ['t', 'h', 'i', 'r', 't', 'e', 'e', 'n'], ['f', 'o', 'u', 'r', 't', 'e', 'e', 'n'],
  ['f', 'i', 'f', 't', 'e', 'e', 'n'], ['s', 'i', 'x', 't', 'e', 'e', 'n'], ['s', 'e', 'v', 'e', 'n', 't', 'e', 'e', 'n'], ['e', 'i', 'g', 'h', 't', 'e', 'e', 'n'], ['n', 'i', 'n', 'e', 't', 'e', 'e', 'n']]

def tens : List (List Char) := [[], [], ['t', 'w', 'e', 'n', 't', 'y'], ['t', 'h', 'i', 'r', 't', 'y'], ['f', 'o', 'r', 't', 'y'], ['f', 'i', 'f', 't', 'y'],
  ['s', 'i', 'x', 't', 'y'], ['s', 'e', 'v', 'e', 'n', 't', 'y'], ['e', 'i', 'g', 'h', 't', 'y'], ['n', 'i', 'n', 'e', 't', 'y']]

def scales : List (List Char) := [[], ['t', 'h', 'o', 'u', 's', 'a', 'n', 'd'], ['m', 'i', 'l', 'l', 'i', 'o', 'n'], ['b', 'i', 'l', 'l', 'i', 'o', 'n'], ['t', 'r', 'i', 'l', 'l', 'i', 'o', 'n'], ['q', 'u', 'a', 'd', 'r', 'i', 'l', 'l', 'i', 'o', 'n']]

def groupWord (pos digit : ℕ) : List Char :=
  if digit = 0 then [] else
    let r := digit % 100
    let h := if digit / 100 = 0 then [] else small[digit / 100]! ++ ['h', 'u', 'n', 'd', 'r', 'e', 'd']
    let t := if r < 20 then small[r]! else tens[r / 10]! ++ small[r % 10]!
    h ++ t ++ scales.getD pos []

/-- Read the specified number of groups from most to least significant. -/
def spell : ℕ → ℕ → List Char
  | 0, _ => []
  | j+1, n => groupWord j (n / 1000 ^ j % 1000) ++ spell j (n % 1000 ^ j)

def name (n : ℕ) : List Char := spell 6 n

def cumulative (letter : Char) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n+1), (name k).count letter

def letterHit (n : ℕ) (letter : Char) : Prop :=
  cumulative letter (n-1) < n ∧ n ≤ cumulative letter n

def alphabet : List Char := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z']

def hits (n : ℕ) : Prop :=
  ∃ letter ∈ alphabet, letterHit n letter

instance (n : ℕ) : Decidable (hits n) := by
  unfold hits letterHit
  infer_instance

/-- The indicated number contains the target occurrence of a, and exactly
494 distinct positive integers through it contain any target occurrence. -/
theorem main :
    let t := 1001001001001998
    letterHit t 'a' ∧ ((Finset.Icc 1 t).filter hits).card = 494 := by
  sorry

end OMA.S_oeis_a339753
