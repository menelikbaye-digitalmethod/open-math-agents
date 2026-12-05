import Mathlib

/-!
# OEIS A177768: positions of decreases in A061712

Source: https://oeis.org/A177768

Credit: @max-otc

Claim (Chai Wah Wu's conjecture): for every k > 2, the number 2^k - 1 is a term of A177768. That is, A061712(2^k - 1) < A061712(2^k - 2).
Conventions: A061712(n) is the smallest prime with exactly n ones in binary, with offset 1. It is defined via sInf, so it would be 0 if no such prime existed. The terms of A177768 are the n ≥ 2 with A061712(n) < A061712(n-1).
Not stated here: the open questions (is the sequence infinite, why all listed terms are 7 mod 8).
-/

namespace OMA.S_oeis_a177768

/-- A061712 n: smallest prime whose binary expansion has exactly n ones. -/
noncomputable def A061712 (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ((Nat.digits 2 p).sum = n)}

/-- A177768 membership: n ≥ 2 and A061712 decreases at n. -/
def IsTerm (n : ℕ) : Prop :=
  2 ≤ n ∧ A061712 n < A061712 (n - 1)

theorem main : ∀ k : ℕ, 2 < k → IsTerm (2 ^ k - 1) := by
  sorry

end OMA.S_oeis_a177768
