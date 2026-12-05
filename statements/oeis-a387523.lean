import Mathlib

/-!
# OEIS A387523 conjecture on A386482

Source: https://oeis.org/A387523
Credit: @max-otc

Claim: if c is the first term of A386482 divisible by a prime p > 2, then c = 2*p.
Conventions: A386482 has offset 1 with a(1)=1, a(2)=2. Each later term is the greatest unused k < previous term with gcd(k, previous) > 1, or, if none exists, the smallest unused k > previous term with gcd > 1. The history is kept as a list, newest first.
The statement is conditional: for every prime p > 2 and every index n such that a(n) is the first term divisible by p, a(n) = 2*p.
-/

namespace OMA.S_oeis_a387523

/-- One step of A386482: given used terms and previous term p, the next term. -/
noncomputable def step (used : List ℕ) (p : ℕ) : ℕ :=
  if ((Finset.range p).filter (fun k => 0 < k ∧ k ∉ used ∧ 1 < Nat.gcd k p)) = ∅
  then sInf {k | p < k ∧ k ∉ used ∧ 1 < Nat.gcd k p}
  else ((Finset.range p).filter (fun k => 0 < k ∧ k ∉ used ∧ 1 < Nat.gcd k p)).sup id

/-- History of the sequence, newest first, starting from [2, 1]. -/
noncomputable def hist : ℕ → List ℕ
  | 0 => [2, 1]
  | n + 1 => step (hist n) ((hist n).headD 1) :: hist n

/-- A386482 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 1 then 1 else (hist (n - 2)).headD 0

theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∀ n : ℕ, 1 ≤ n → p ∣ a n →
    (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ a m) → a n = 2 * p := by
  sorry

end OMA.S_oeis_a387523
