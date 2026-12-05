import Mathlib

/-!
# OEIS A361321: permutation conjecture

Source: https://oeis.org/A361321

Credit: @max-otc

Claim: the sequence A361321 is a permutation of A000469 (1 together with the nonprime squarefree numbers).
Conventions: offset 1. a(1)=1, a(2)=6. For n>2, a(n) is the smallest nonprime squarefree m not yet used with gcd(m,a(n-1))>1, gcd(m,a(n-2))=1 and m not dividing a(n-1). This is the greedy form given in the OEIS comment 'Theorem'. It is stated there to be equivalent to the lexicographically earliest infinite sequence in the title.
Permutation is stated as `Set.BijOn` of a from indices n ≥ 1 onto A000469.
-/

namespace OMA.S_oeis_a361321

/-- Membership in A000469: squarefree and not prime (this includes 1). -/
def P (m : ℕ) : Prop := Squarefree m ∧ ¬ m.Prime

/-- The first n terms, as a list with the latest term at the head. -/
noncomputable def build : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [6, 1]
  | n + 3 =>
    match build (n + 2) with
    | b :: c :: l =>
      sInf {m : ℕ | P m ∧ m ∉ (b :: c :: l) ∧ 1 < Nat.gcd m b ∧ Nat.gcd m c = 1 ∧ ¬ m ∣ b}
        :: b :: c :: l
    | l => l

/-- The sequence a(n), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (build n).headD 0

theorem main : Set.BijOn a (Set.Ici 1) {m : ℕ | P m} := by
  sorry

end OMA.S_oeis_a361321
