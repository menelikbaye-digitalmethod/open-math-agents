import Mathlib

/-!
# OEIS A087357: exponents of the differences of successive terms of A087356

Source: https://oeis.org/A087357

Credit: @max-otc

Claim: every natural number m occurs in A087357, i.e. there is n with A087356(n+1) - A087356(n) = 2^m.
Conventions: offset 0. A087356 starts at 2, and each next term is the smallest prime above the
previous one whose difference from it is a power of 2 not used before. The state records the
current term and the set of used exponents. The next exponent is the least unused e with
cur + 2^e prime. Since cur + 2^e increases with e, this gives the smallest such prime.
If no such e existed, sInf would return 0, but the OEIS sequence is assumed to be defined.
Not stated here: nothing; the whole conjecture is stated.
-/

namespace OMA.S_oeis_a087357

/-- Next exponent from a state (current term, set of used exponents): the least unused e with
cur + 2^e prime. -/
noncomputable def nextExp (s : ℕ × Finset ℕ) : ℕ :=
  sInf {e : ℕ | e ∉ s.2 ∧ (s.1 + 2 ^ e).Prime}

/-- State of the construction of A087356: (current term, used exponents). -/
noncomputable def state : ℕ → ℕ × Finset ℕ
  | 0 => (2, ∅)
  | n + 1 => ((state n).1 + 2 ^ nextExp (state n), insert (nextExp (state n)) (state n).2)

/-- A087356, offset 0. -/
noncomputable def A087356 (n : ℕ) : ℕ := (state n).1

/-- A087357, offset 0: log base 2 of A087356(n+1) - A087356(n). -/
noncomputable def a (n : ℕ) : ℕ := nextExp (state n)

theorem main : ∀ m : ℕ, ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a087357
