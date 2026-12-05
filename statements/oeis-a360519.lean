import Mathlib

/-!
# OEIS A360519: permutation conjecture

Source: https://oeis.org/A360519
Credit: @max-otc

Claim: the sequence a (a(1)=1, a(2)=6, then the greedy rule of the OEIS Theorem) is a permutation of C,
where C = {1} together with all numbers having at least two distinct prime factors.
Conventions: offset 1. For n > 2, a(n) is the least m in C not yet used such that m shares a prime with a(n-1),
is coprime to a(n-2), and has a prime not dividing a(n-1) (conditions (i)-(iii) of the OEIS comment).
The sequence is encoded by a reversed list of terms. Permutation means: injective on n ≥ 1 and with range exactly C.
-/

namespace OMA.S_oeis_a360519

/-- Membership in C: 1, or at least two distinct prime factors. -/
def InC (m : ℕ) : Prop := m = 1 ∨ 2 ≤ m.primeFactors.card

/-- Next term given the reversed list of terms so far (head is the latest term). -/
noncomputable def next : List ℕ → ℕ
  | x :: y :: l => sInf {m : ℕ | InC m ∧ m ∉ (x :: y :: l) ∧ 1 < Nat.gcd m x ∧
      Nat.Coprime m y ∧ ¬ (m.primeFactors ⊆ x.primeFactors)}
  | _ => 0

/-- Reversed list of the first n+2 terms. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [6, 1]
  | n + 1 => next (build n) :: build n

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build n).reverse.getD (n - 1) 0

theorem main : (∀ m, InC m ↔ ∃ n, 1 ≤ n ∧ a n = m) ∧
    (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j) := by
  sorry

end OMA.S_oeis_a360519
