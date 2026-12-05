import Mathlib

/-!
# OEIS A353917: permutation of composite numbers

Source: https://oeis.org/A353917
Credit: @max-otc

Claim: the sequence a (a(1)=4, then least unused k with gcd(j,k)>1, m = omega(gcd(j,k)),
min(omega j, omega k) = m < max(omega j, omega k), and neither j | k nor k | j, where j = a(n-1))
is a permutation of the composite numbers.
Conventions: offset 1; 'k not already in the sequence' is implicit in the OEIS data
(e.g. a(3)=8, since 4 is already used). The conjecture is stated as: a is a bijection from
{n : n ≥ 1} onto the composite numbers (k ≥ 2, not prime).
-/

namespace OMA.S_oeis_a353917

/-- Condition on the previous term j and candidate k. -/
def Cond (j k : ℕ) : Prop :=
  1 < Nat.gcd j k ∧
  min j.primeFactors.card k.primeFactors.card = (Nat.gcd j k).primeFactors.card ∧
  (Nat.gcd j k).primeFactors.card < max j.primeFactors.card k.primeFactors.card ∧
  ¬ j ∣ k ∧ ¬ k ∣ j

/-- Next term given the previous term j and the list l of used terms. -/
noncomputable def nextTerm (j : ℕ) (l : List ℕ) : ℕ :=
  sInf {k : ℕ | k ∉ l ∧ Cond j k}

/-- Reverse history: L n holds a(n+1), ..., a(1) with the latest first. -/
noncomputable def L : ℕ → List ℕ
  | 0 => [4]
  | n + 1 => nextTerm ((L n).headD 0) (L n) :: L n

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (L (n - 1)).headD 0

theorem main : Set.BijOn a (Set.Ici 1) {k : ℕ | 2 ≤ k ∧ ¬ k.Prime} := by
  sorry

end OMA.S_oeis_a353917
