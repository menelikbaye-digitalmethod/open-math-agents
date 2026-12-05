import Mathlib

/-!
# A329417: Carmichael numbers m that have at least 3 prime factors p such that (p-1)*p^2 divides m-p.

Source: https://oeis.org/A329417
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A329417 (Amiram Eldar and Daniel Suteu, Nov 29 2019),
first comment: In 1950, Giuga conjectured that there are no composite numbers n for which 1^(n-1)
+ 2^(n-1) + ... + (n-1)^(n-1) == -1 (mod n).

Conventions:
* The sequence has offset 1 (data 12876480001, 102293818705, 162303632569, 639554081761,
  783962120161, 3224063844001, 4553777859841, 10276904735461, 40867660260505, 51496980091921,
  51641004415105, 52412615611201, ...).
* Composite means n > 1 and not prime. The sum is over `Finset.Ico 1 n`; congruence to -1 modulo n
  is stated as the remainder being n - 1.
-/

namespace OMA.S_oeis_a329417

/-- The conjecture recorded in A329417. -/
theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime → (∑ i ∈ Finset.Ico 1 n, i ^ (n - 1)) % n ≠ n - 1 := by
  sorry

end OMA.S_oeis_a329417
