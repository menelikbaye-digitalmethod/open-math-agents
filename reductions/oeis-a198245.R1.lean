import OMAStatements.S_oeis_a198245

-- Reduction oeis-a198245.R1 of the infinitude of Euler primes
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a198245_R1

open OMA.S_oeis_a198245
open scoped BigOperators

/-- Cosgrave and Dilcher, Corollary 2(a): an odd modulus above 45
with vanishing coprime quarter sum has an Euler prime divisor.
https://doi.org/10.4064/aa161-1-4 -/
def H1 : Prop :=
  ∀ n : ℕ, 45 < n → Odd n →
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0 →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n ∧ (p : ℤ) ∣ eulerE ((p - 3) / 2)

/-- Find odd moduli, allowing composite moduli, with a vanishing coprime
quarter sum and no prime factor below a prescribed bound. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 45 < n ∧ Odd n ∧ n.Coprime B.factorial ∧
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198245.main := by
  intro hExtract hModuli
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hSize, hOdd, hCoprime, hSum⟩ := hModuli B
  obtain ⟨p, hPrime, hThree, hDiv, hEuler⟩ := hExtract n hSize hOdd hSum
  refine ⟨p, ⟨hPrime, hThree, hEuler⟩, ?_⟩
  by_contra! hSmall
  have hCommon := Nat.dvd_gcd hDiv (Nat.dvd_factorial hPrime.pos hSmall)
  rw [hCoprime.gcd_eq_one] at hCommon
  exact hPrime.not_dvd_one hCommon

end OMA.R_oeis_a198245_R1
