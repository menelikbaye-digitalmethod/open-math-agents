import Mathlib

namespace OMA.S_mo_214846

/-- G_n = sum over 1 ≤ i, j ≤ n of gcd(i, j). -/
def G (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, Nat.gcd i j

-- READING CHOICES
-- 1. The asker asks for the asymptotics of G_n. The exact claim stated in the comments, on which every
--    asymptotic answer there is built, is the identity G_n = sum over d ≤ n of phi(d) * floor(n/d)^2,
--    obtained from gcd(i, j) = sum over d dividing gcd(i, j) of phi(d). That identity is stated here.
-- 2. n ranges over all natural numbers (n = 0 gives 0 = 0). phi is Nat.totient, floor(n/d) is n / d in ℕ.
theorem main : ∀ n : ℕ,
    G n = ∑ d ∈ Finset.Icc 1 n, Nat.totient d * (n / d) ^ 2 := by
  sorry

end OMA.S_mo_214846
