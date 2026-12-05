import Mathlib

/-!
# OEIS A257314: EKG-like sequence on numbers of the form prime + 16

Source: https://oeis.org/A257314

Credit: @max-otc

Claim: the sequence a(n) - 16 is a permutation of the primes (A000040), where a(1) = 18, a(2) = 19, and for n > 2, a(n) is the smallest unused number of the form prime + 16 sharing a factor with a(n-1).
Conventions: offset 1; the permutation claim means n ↦ a(n) - 16 for n ≥ 1 takes only prime values, is injective, and hits every prime.
The state is a list of used terms with the latest term at the head.
-/

namespace OMA.S_oeis_a257314

/-- State list: head is the latest term, the list holds all terms so far (a(2) first, then a(1)). -/
noncomputable def f : ℕ → List ℕ
  | 0 => [19, 18]
  | k + 1 =>
    sInf {m : ℕ | Nat.Prime (m - 16) ∧ m ∉ f k ∧ 1 < Nat.gcd m ((f k).headD 0)} :: f k

/-- The sequence A257314 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 18 else (f (n - 2)).headD 0

theorem main :
    (∀ n ≥ 1, Nat.Prime (a n - 16)) ∧
    Set.InjOn (fun n => a n - 16) (Set.Ici 1) ∧
    (∀ p, Nat.Prime p → ∃ n ≥ 1, a n = p + 16) := by
  sorry

end OMA.S_oeis_a257314
