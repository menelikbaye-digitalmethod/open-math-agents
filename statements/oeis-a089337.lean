import Mathlib

/-!
# OEIS A089337: palindromes via divisor-or-multiple chain

Source: https://oeis.org/A089337
Credit: @max-otc

a(1) = 1; for n > 1, a(n) is the smallest palindrome not used earlier that divides a(n-1); if there is none, it is the smallest unused palindrome that is a multiple of a(n-1).
Offset 1. The sequence is encoded by a history list (most recent term first). If no multiple existed, sInf of the empty set would give 0, but the conjecture would then fail.
Conjecture stated: every positive palindrome occurs as a term.
-/

namespace OMA.S_oeis_a089337

/-- Base-10 palindrome test. -/
abbrev isPal (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- Next term given history (most recent first). Prefer the smallest unused palindromic divisor, else the smallest unused palindromic positive multiple. -/
noncomputable def next (l : List ℕ) : ℕ :=
  match l with
  | [] => 1
  | x :: _ =>
    if h : (x.divisors.filter (fun d => isPal d ∧ d ∉ l)).Nonempty then
      (x.divisors.filter (fun d => isPal d ∧ d ∉ l)).min' h
    else sInf {m : ℕ | x ∣ m ∧ 0 < m ∧ isPal m ∧ m ∉ l}

/-- History of terms, most recent first; hist n has n+1 entries. -/
noncomputable def hist : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (hist n) :: hist n

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (hist (n - 1)).headD 0

/-- Every positive palindrome is a term of the sequence. -/
theorem main : ∀ m : ℕ, 0 < m → isPal m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a089337
