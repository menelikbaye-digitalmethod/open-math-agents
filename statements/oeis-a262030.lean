import Mathlib

/-!
# A262030: sum of squares of row entries equals binomial(n^2+n-1, n)

Source: https://oeis.org/A262030

Credit: @max-otc

Claim: for n ≥ 1, the sum over partitions λ of n of (s_λ(1^n))^2 equals Nat.choose (n^2+n-1) n (A054688).
Here s_λ(1^n) is the number of semistandard Young tableaux of shape λ with entries in {1..n}
(rows weakly increasing, columns strictly increasing), as in the OEIS comment. The sum is
independent of the order of partitions, so the A-St order is not needed.
Tableaux are encoded as maps Fin n → Fin n → ℕ, with entries outside the shape forced to 0
and entries inside the shape in 1..n.
-/

namespace OMA.S_oeis_a262030

/-- Row lengths of a partition in nonincreasing order; row i has length `rowLen p i` (0 if absent). -/
noncomputable def rowLen {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  (p.parts.toList.mergeSort (fun a b => decide (b ≤ a))).getD i 0

/-- Number of semistandard Young tableaux of shape p with entries in {1..n}. -/
noncomputable def ssyt (n : ℕ) (p : Nat.Partition n) : ℕ :=
  Nat.card
    {T : Fin n → Fin n → ℕ //
      (∀ i j, ¬ (j.val < rowLen p i.val) → T i j = 0) ∧
      (∀ i j, j.val < rowLen p i.val → 1 ≤ T i j ∧ T i j ≤ n) ∧
      (∀ i j j', j < j' → j'.val < rowLen p i.val → T i j ≤ T i j') ∧
      (∀ i i' j, i < i' → j.val < rowLen p i'.val → T i j < T i' j)}

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ p : Nat.Partition n, (ssyt n p) ^ 2 = Nat.choose (n ^ 2 + n - 1) n := by
  sorry

end OMA.S_oeis_a262030
