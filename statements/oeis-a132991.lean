import Mathlib

/-!
# OEIS A132991: retrograde trajectory of 11 under n -> A132988(n)

Source: https://oeis.org/A132991
Credit: @max-otc

Claim: the sequence a(0)=11, a(n+1) = the index m with A132988(m) = a(n), is not periodic.
A132988(n) (offset 1) is the smallest k not occurring earlier such that k divides prime(n)+1.
Conventions: offset 0 for a; prime(n) is Nat.nth Nat.Prime (n-1). 'Periodic' means
there is p > 0 with a(n+p) = a(n) for all n >= 0 (equivalent to eventual periodicity since the map is injective).
-/

namespace OMA.S_oeis_a132991

/-- List of the first m terms of A132988. -/
noncomputable def L : ℕ → List ℕ
  | 0 => []
  | m + 1 => L m ++ [sInf {k : ℕ | 0 < k ∧ k ∉ L m ∧ k ∣ Nat.nth Nat.Prime m + 1}]

/-- A132988(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ := (L n).getD (n - 1) 0

/-- A132991: a(0)=11, a(n+1) is the index m >= 1 with b m = a n. -/
noncomputable def a : ℕ → ℕ
  | 0 => 11
  | n + 1 => sInf {m : ℕ | 0 < m ∧ b m = a n}

theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℕ, a (n + p) = a n := by
  sorry

end OMA.S_oeis_a132991
