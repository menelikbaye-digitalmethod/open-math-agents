import Mathlib

/-!
# OEIS A352098 is a permutation of A024619

Source: https://oeis.org/A352098
Credit: @max-otc

Claim: the sequence a(1)=6, a(2)=15, and for n ≥ 3, with i = a(n-2) and j = a(n-1),
a(n) is the least k not already in the sequence such that gcd(j,k)=1, m = gcd(i,k) > 1,
and omega(i), omega(k) both exceed omega(m). The conjecture is that a is a permutation of
A024619, the integers greater than 1 that are not prime powers.
Conventions: offset 1; omega is the card of Nat.primeFactors; 'least k' is taken with sInf
(the conjecture itself implies the set is nonempty at each step).
The permutation claim is stated as injectivity on n ≥ 1 plus range equal to A024619.
-/

namespace OMA.S_oeis_a352098

/-- omega: number of distinct prime factors. -/
def om (n : ℕ) : ℕ := n.primeFactors.card

/-- Next term given the list of terms so far (in order). -/
noncomputable def next (l : List ℕ) : ℕ :=
  match l.reverse with
  | j :: i :: _ =>
    sInf {k : ℕ | k ∉ l ∧ Nat.gcd j k = 1 ∧ 1 < Nat.gcd i k ∧
      om (Nat.gcd i k) < om i ∧ om (Nat.gcd i k) < om k}
  | _ => 0

/-- The list of the first n+2 terms. -/
noncomputable def prefixList : ℕ → List ℕ
  | 0 => [6, 15]
  | n + 1 => prefixList n ++ [next (prefixList n)]

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (prefixList n).getD (n - 1) 0

/-- a is a permutation of A024619 (integers > 1 that are not prime powers). -/
theorem main :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n) ∧
    (∀ k : ℕ, (∃ n : ℕ, 1 ≤ n ∧ a n = k) ↔ (1 < k ∧ ¬ IsPrimePow k)) := by
  sorry

end OMA.S_oeis_a352098
