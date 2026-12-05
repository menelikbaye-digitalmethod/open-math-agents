import Mathlib

/-!
# A059363: Greedy increasing sequence with additive prime-factor counts on pair sums

Source: https://oeis.org/A059363
Credit: @jsnider3

`The values of A001222(a(n)) are 0,1,2,2,2,... and are conjectured to be 2 for all n > 2.`
The entry credits Naohiro Nomoto, Jan 28 2001, and gives no separate attribution for this comment.

Conventions:
* A001222 is the number of prime factors with multiplicity, given by
  `ArithmeticFunction.cardFactors`. In particular the count for 1 is zero.
* Candidates are scanned in increasing order starting at 1. Each candidate must satisfy
  the pair-sum condition with every earlier accepted term. Pairs use distinct indices.
* A059363 has offset 1. The zero-based enumeration `Nat.nth accepted` at n - 1 gives
  the n-th accepted value for the OEIS index n.
-/

namespace OMA.S_oeis_a059363

open scoped ArithmeticFunction.Omega

/-- Accepted numbers up to the bound, stored newest first. -/
def acceptedThrough : ℕ → List ℕ
  | 0 => []
  | b + 1 =>
    let xs := acceptedThrough b
    let k := b + 1
    if xs.all (fun x => Ω (x + k) == Ω x + Ω k) then k :: xs else xs

def accepted (k : ℕ) : Prop := k ∈ acceptedThrough k

noncomputable def a (n : ℕ) : ℕ := Nat.nth accepted (n - 1)

theorem main : ∀ n : ℕ, 2 < n → Ω (a n) = 2 := by
  sorry

end OMA.S_oeis_a059363
