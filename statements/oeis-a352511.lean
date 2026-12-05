import Mathlib

/-!
# A352511: no run of 5 consecutive Catalan-Niven numbers

Source: https://oeis.org/A352511

Credit: @max-otc

Claim: there are no 5 consecutive Catalan-Niven numbers (A352508), i.e. no n ≥ 1 with n, n+1, ..., n+4 all Catalan-Niven.
Conventions: the Catalan-base representation (A014418) is the greedy one, using the bases 1, 2, 5, 14, 42, ... with unbounded digits. Its digit sum is computed by repeatedly taking n / C and then n % C, where C is the largest Catalan number ≤ n. A Catalan-Niven number is a positive n divisible by this digit sum.
Not stated here: the 'checked up to 10^9' remark is only evidence and is not part of the statement.
-/

namespace OMA.S_oeis_a352511

/-- Greedy Catalan-base digit sum with fuel (fuel n suffices since n % c < n). -/
def csAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n =>
    if n = 0 then 0
    else
      let c := catalan (Nat.findGreatest (fun k => catalan k ≤ n) n)
      n / c + csAux f (n % c)

/-- Digit sum of n in the greedy Catalan-base representation. -/
def catSum (n : ℕ) : ℕ := csAux n n

/-- Catalan-Niven numbers (A352508): positive n divisible by its Catalan-base digit sum. -/
def IsCatalanNiven (n : ℕ) : Prop := 0 < n ∧ catSum n ∣ n

/-- There are no five consecutive Catalan-Niven numbers. -/
theorem main : ¬ ∃ n : ℕ, ∀ i : ℕ, i < 5 → IsCatalanNiven (n + i) := by
  sorry

end OMA.S_oeis_a352511
