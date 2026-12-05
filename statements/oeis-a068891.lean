import Mathlib

/-!
# A068891: Greedy powers with alternating digit parity

Source: https://oeis.org/A068891
-- Credit: @julianibarz

Statement:
Conjecture: the sequence is finite.
The source also comments that a(10) does not exist; the statement here is the
conjecture as stated, without specifying a final index.

Conventions:
- The offset is 1: a(1) = 1. Index 0 has no term.
- Digits are ordinary base-ten digits, most significant first, without padding.
- Nontrivial n-th powers have natural-number base greater than 1. For n >= 2,
  the least such base gives the smallest such power.
- At each step, adjacent digits have opposite parity throughout the concatenation
  of all terms so far, including the new term. This also enforces alternation
  within each term and across every boundary between successive terms.
- If no eligible power exists, the sequence ends and all later terms are absent.
- Finiteness means that only finitely many indices have a term.
-/

namespace OMA.S_oeis_a068891

def decimalDigits (v : ℕ) : List ℕ :=
  (Nat.digits 10 v).reverse

def alternatingParity (digits : List ℕ) : Prop :=
  digits.IsChain (fun x y => x % 2 ≠ y % 2)

def eligibleBase (n : ℕ) (previous : List ℕ) (b : ℕ) : Prop :=
  1 < b ∧ alternatingParity
    (previous.flatMap decimalDigits ++ decimalDigits (b ^ n))

noncomputable def nextTerm (n : ℕ) (previous : List ℕ) : Option ℕ := by
  classical
  exact if h : ∃ b, eligibleBase n previous b then
    some ((Nat.find h) ^ n)
  else none

noncomputable def initialTerms : ℕ → Option (List ℕ)
  | 0 => some []
  | 1 => some [1]
  | n + 2 => (initialTerms (n + 1)).bind fun previous =>
      (nextTerm (n + 2) previous).map fun v => previous ++ [v]

noncomputable def a (n : ℕ) : Option ℕ :=
  (initialTerms n).bind List.getLast?

theorem main : {n : ℕ | (a n).isSome}.Finite := by
  sorry

end OMA.S_oeis_a068891
