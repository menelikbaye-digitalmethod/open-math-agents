import Mathlib.Data.Nat.Digits.Defs

/-!
# A072218: palindromes reached by the most delayed decimal starts

Source: https://oeis.org/A072218
Credit: @speech115

We test for a palindrome after at least one addition, as the one-digit record
5 → 10 → 11 illustrates (A072216, A072217). Among starts of a fixed digit
length having a finite first hit, the longest delay wins, with ties going to
the smallest start. OEIS lists nine endpoints; entries from length 3 onward
are conjectural. Competing delays have no search cutoff.
-/

namespace OMA.S_oeis_a072218

def reverseDecimal (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- Return the delay and endpoint of the first positive-time hit within the budget. -/
def firstWithin : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => none
  | fuel + 1, n =>
    let next := n + reverseDecimal n
    if next = reverseDecimal next then some (1, next)
    else (firstWithin fuel next).map fun (t, p) => (t+1, p)

def hasLength (d n : ℕ) : Prop := 10^(d-1) ≤ n ∧ n < 10^d

def recordEndpoint (d p : ℕ) : Prop :=
  ∃ n t, hasLength d n ∧ firstWithin t n = some (t, p) ∧
    ∀ m u q, hasLength d m → firstWithin u m = some (u, q) →
      u ≤ t ∧ (u = t → n ≤ m)

def endpoints : List ℕ :=
  [11, 8813200023188, 8813200023188, 8813200023188,
   4668731596684224866951378664, 682049569465550121055564965940286,
   555458774083726674580862268085476627380477854555,
   555458774083726674580862268085476627380477854555,
   1345428953367763125675365555635765213677633598245431]

theorem main : ∀ i : Fin endpoints.length, recordEndpoint (i.val+1) endpoints[i] := by
  sorry

end OMA.S_oeis_a072218
