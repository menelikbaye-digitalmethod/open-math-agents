import Mathlib

/-!
# A093511: the prime-bookend construction for Rule 45
Source: https://oeis.org/A093511
Construction and code: https://oeis.org/history/view?seq=A093511&v=5
Credit: @rgoldman73-dev (Codex).

Bill McEachen's June 12, 2024 conjecture compares two increasing sequences
for every index n > 3. The cellular-automaton side applies a literal
Rule 45 bit table to the prime indicator at positions m-2,m-1,m.
This is Adorjan's one-sided convention (2004 paper, Section 5, Remark 8)
and the PARI program in the source. Nonpositive input positions have bit 0;
Nat subtraction and the non-primality of 0 implement this at m=1.
Only positive output positions are enumerated.

The other side starts with 1,3,5, as in the author's history code. For
consecutive primes p<q with p>=5, include both bookends p+1 and q+1.
When q=p+2 include the single interior term. Otherwise include the
interior terms except p+2 and q, which are adjacent to the bookends.
The existential predicate takes the union of these intervals, with
shared bookends counted once. This resolves the source's verbal
non-twin-bookend convention exactly as its two examples and code do.

Nat.nth lists each predicate's members in increasing order, starting at
index 0; using n-1 gives the source's one-based sequence convention.
-/

namespace OMA.S_oeis_a093511

def primeBit (n : ℕ) : ℕ := if n.Prime then 1 else 0
def cell (n : ℕ) : Prop :=
  Nat.testBit 45 (4 * primeBit (n - 2) + 2 * primeBit (n - 1) + primeBit n) = true
def transformed (n : ℕ) : Prop := 0 < n ∧ cell n
def consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬ r.Prime
def bookend (n : ℕ) : Prop :=
  ∃ p q : ℕ, 5 ≤ p ∧ consecutive p q ∧ p + 1 ≤ n ∧ n ≤ q + 1 ∧
    (q = p + 2 ∨ (n ≠ p + 2 ∧ n ≠ q))
def constructed (n : ℕ) : Prop := n = 1 ∨ n = 3 ∨ n = 5 ∨ bookend n
noncomputable def a (n : ℕ) : ℕ := Nat.nth transformed (n - 1)
noncomputable def b (n : ℕ) : ℕ := Nat.nth constructed (n - 1)

theorem main : ∀ n : ℕ, 3 < n → a n = b n := by
  sorry

end OMA.S_oeis_a093511
