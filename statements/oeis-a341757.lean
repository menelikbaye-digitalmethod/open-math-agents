import Mathlib

/-!
# OEIS A341757: indices of records in A341755

Source: https://oeis.org/A341757
Credit: @max-otc

Conjecture: for n ≥ 1, |a(3n+3)/10 - a(3n)| ≤ 1; specifically a(3n+1) = 9*10^n + 4*(10^n-1)/9 (94...4 with n fours) and a(3n+3) = 48...86 with n eights.
Conventions: A341755 has offset 0. A341755(n) is 0 if the pair (n, n+1) already fails, otherwise the number of consecutive integers n, n+1, ..., in the longest chain where every consecutive pair (k, k+1) shares a decimal digit with 2k+1 (digits of k and of k+1 pooled). This reading matches the listed data. A341757 has offset 1 and lists the indices of strict records (first record at index 0), so a(1) = 0.
Not stated here: the terms a(3n+2) are not covered by the conjecture.
-/

namespace OMA.S_oeis_a341757

/-- The pair (k, k+1) shares a digit with their sum 2k+1. -/
def good (k : ℕ) : Prop :=
  ∃ d, (d ∈ Nat.digits 10 k ∨ d ∈ Nat.digits 10 (k + 1)) ∧ d ∈ Nat.digits 10 (2 * k + 1)

open Classical in
/-- A341755: chain length starting at n (0 if the first pair fails). -/
noncomputable def f (n : ℕ) : ℕ :=
  if sInf {j : ℕ | ¬ good (n + j)} = 0 then 0 else sInf {j : ℕ | ¬ good (n + j)} + 1

/-- n is a strict record position of f. -/
def IsRec (n : ℕ) : Prop := ∀ m < n, f m < f n

/-- A341757 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRec (n - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      |(a (3 * n + 3) : ℝ) / 10 - (a (3 * n) : ℝ)| ≤ 1 ∧
      a (3 * n + 1) = 9 * 10 ^ n + 4 * ((10 ^ n - 1) / 9) ∧
      a (3 * n + 3) = Nat.ofDigits 10 (6 :: (List.replicate n 8 ++ [4])) := by
  sorry

end OMA.S_oeis_a341757
