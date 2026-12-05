import OMAStatements.S_oeis_a260080

-- Reduction oeis-a260080.R1 of A260080: Least positive integer k such that prime(k*n)^2 - 2 = prime(i*n)*prime(j*n) for some integers 0 < i < j.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a260080_R1

open OMA.S_oeis_a260080

-- Some prime of rank divisible by n admits a square root of 2.
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ i : ℕ, 0 < i ∧
    let q := prime (i * n)
    2 < q ∧ ∃ a : ℕ, a < q ∧ a ^ 2 % q = 2

-- For a fixed splitting prime, find the linear and quadratic values at the required ranks.
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, 0 < i →
    let q := prime (i * n)
    2 < q → ∀ a : ℕ, a < q → a ^ 2 % q = 2 →
    ∃ t k j : ℕ, 1 ≤ k ∧ i < j ∧
      prime (k * n) = a + q * t ∧
      prime (j * n) = q * t ^ 2 + 2 * a * t + a ^ 2 / q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260080.main := by
  intro splitting values n hn
  obtain ⟨i, hi, hq, a, ha, hroot⟩ := splitting n hn
  obtain ⟨t, k, j, hk, hij, hp, hquot⟩ := values n hn i hi hq a ha hroot
  let q := prime (i * n)
  change a ^ 2 % q = 2 at hroot
  have hdiv : a ^ 2 = 2 + q * (a ^ 2 / q) := by
    calc
      a ^ 2 = a ^ 2 % q + q * (a ^ 2 / q) := (Nat.mod_add_div (a ^ 2) q).symm
      _ = _ := congrArg (fun r => r + q * (a ^ 2 / q)) hroot
  have hsquare : (a + q * t) ^ 2 = q * (q * t ^ 2 + 2 * a * t + a ^ 2 / q) + 2 := by
    calc
      (a + q * t) ^ 2 = a ^ 2 + q * (q * t ^ 2 + 2 * a * t) := by ring
      _ = (2 + q * (a ^ 2 / q)) + q * (q * t ^ 2 + 2 * a * t) :=
        congrArg (fun u => u + q * (q * t ^ 2 + 2 * a * t)) hdiv
      _ = q * (q * t ^ 2 + 2 * a * t + a ^ 2 / q) + 2 := by ring
  refine ⟨k, i, j, hk, hi, hij, ?_⟩
  change prime (k * n) ^ 2 - 2 = q * prime (j * n)
  change prime (k * n) = a + q * t at hp
  change prime (j * n) = q * t ^ 2 + 2 * a * t + a ^ 2 / q at hquot
  rw [hp, hquot, hsquare]
  omega

end OMA.R_oeis_a260080_R1
