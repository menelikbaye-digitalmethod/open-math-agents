import Mathlib

/-!
# OEIS A361129: odd middle parts in A360519

Source: https://oeis.org/A361129

Credit: @max-otc

Claim: every term of A361129 is odd, and every odd number appears as a term.
Conventions: A360519 is built greedily, which equals the lexicographically earliest sequence because the greedy choice never dead-ends. b(1)=1, b(2)=6, and for n>2 b(n) is the least unused element of C (1 or a number with at least two distinct prime factors) that shares a factor with b(n-1) and is coprime to b(n-2). A361129 is indexed from n = 2, and M(n) = b(n)/(L(n)*R(n)) as in the OEIS name.
-/

namespace OMA.S_oeis_a361129

/-- Admissibility of `m` as the next term, given the reversed history `l`. -/
def cond (l : List ℕ) (m : ℕ) : Prop :=
  (m = 1 ∨ 2 ≤ m.primeFactors.card) ∧ m ∉ l ∧
  (match l with
   | x :: y :: _ => 1 < Nat.gcd m x ∧ Nat.gcd m y = 1
   | _ => True)

open Classical in
/-- The next term of A360519 given the reversed history. -/
noncomputable def next (l : List ℕ) : ℕ := sInf {m | cond l m}

/-- Reversed history of the first n terms of A360519. -/
noncomputable def hist : ℕ → List ℕ
  | 0 => []
  | n + 1 => next (hist n) :: hist n

/-- A360519 with offset 1. -/
noncomputable def b (n : ℕ) : ℕ := (hist n).headD 0

/-- A361129 with offset 2. -/
noncomputable def a (n : ℕ) : ℕ :=
  b n / ((∏ p ∈ (Nat.gcd (b (n - 1)) (b n)).primeFactors, p ^ (b n).factorization p) *
         (∏ p ∈ (Nat.gcd (b n) (b (n + 1))).primeFactors, p ^ (b n).factorization p))

theorem main : (∀ n, 2 ≤ n → Odd (a n)) ∧ (∀ k, Odd k → ∃ n, 2 ≤ n ∧ a n = k) := by
  sorry

end OMA.S_oeis_a361129
