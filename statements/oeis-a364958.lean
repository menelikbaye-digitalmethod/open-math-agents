import Mathlib

/-!
# A364958: fixed points of A356867 are of the form k*3^n

Source: https://oeis.org/A364958

Credit: @max-otc

Claim (Sycamore's conjecture): every fixed point n of A356867 (n ≥ 1, A356867(n) = n) has the form k*3^m with k in {1,2,8,91} and m ≥ 0.
Conventions: offset 1. A356867 is built term by term. For n = 3^e + k with 0 ≤ k < 2*3^e, a(n) = n if k = 0, and otherwise a(n) is the least p*a(k) with p prime, p ≠ 3, not among a(1..n-1).
Only the stated direction (every term has this form) is claimed, as in the conjecture.
-/

namespace OMA.S_oeis_a364958

/-- Next term of A356867, given the list of previous terms (the new index is length + 1). -/
noncomputable def step (l : List ℕ) : ℕ :=
  if l.length + 1 - 3 ^ Nat.log 3 (l.length + 1) = 0 then l.length + 1
  else sInf {x : ℕ | ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
    x = p * l.getD (l.length + 1 - 3 ^ Nat.log 3 (l.length + 1) - 1) 0 ∧ x ∉ l}

/-- The list of the first n terms of A356867. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | n + 1 => seqList n ++ [step (seqList n)]

/-- A356867(n) for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (seqList n).getD (n - 1) 0

/-- Every fixed point of A356867 is k*3^m with k in {1,2,8,91}. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = n →
    ∃ k ∈ ({1, 2, 8, 91} : Finset ℕ), ∃ m : ℕ, n = k * 3 ^ m := by
  sorry

end OMA.S_oeis_a364958
