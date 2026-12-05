import Mathlib

/-!
# OEIS A352097: Yellowstone-like sequence on composites

Source: https://oeis.org/A352097
Credit: @max-otc

Claim (conjecture): a is a permutation of the composite numbers, i.e. n ↦ a n is a bijection from {n ≥ 1} onto the composites.
Conventions: offset 1, a 1 = 4, a 2 = 9. For n ≥ 3 with i = a(n-2), j = a(n-1), a(n) is the least k not already used with gcd(j,k) = 1 and 1 < gcd(i,k), gcd(i,k) ≠ i, gcd(i,k) ≠ k.
The condition '1 < gcd(i,k) != i != k' is read as in the comments (i and k neither coprime nor one dividing the other). The data (a 3 = 10, not 2) confirms this reading.
-/

namespace OMA.S_oeis_a352097

/-- The next term given the list of terms so far (in order). -/
noncomputable def next (l : List ℕ) : ℕ :=
  match l.reverse with
  | j :: i :: _ => sInf {k | k ∉ l ∧ Nat.Coprime j k ∧ 1 < Nat.gcd i k ∧
      Nat.gcd i k ≠ i ∧ Nat.gcd i k ≠ k}
  | _ => 0

/-- `build m` is the list of the first m+2 terms. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [4, 9]
  | m + 1 => build m ++ [next (build m)]

/-- The sequence, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).getD (n - 1) 0

theorem main : Set.BijOn a (Set.Ici 1) {m : ℕ | 1 < m ∧ ¬ m.Prime} := by
  sorry

end OMA.S_oeis_a352097
