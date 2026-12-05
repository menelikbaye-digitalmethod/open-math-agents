import OMAReductions.R_oeis_a317357_R1

/-!
# Prime factors of power-sum discrepancies

The local test allows the exponent to vary independently of the modulus. At the
exponent m−1 the remaining obstruction combines the Giuga and Korselt conditions.
-/
namespace OMA.R_oeis_a317357_R1_H2_R1

open Finset

/-- The primes dividing the discrepancy at an arbitrary positive exponent. -/
def H1 : Prop :=
  ∀ m e p : ℕ, 0 < e → p.Prime → p ∣ m →
    ((p ∣ 1 + ∑ i ∈ range m, i ^ e) ↔ (p - 1) ∣ e ∧ m / p ≡ 1 [MOD p])

/-- A squarefree composite satisfying all Giuga cofactor congruences must fail the joint Korselt test. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 < m → ¬ m.Prime → Squarefree m →
    (∀ p ∈ m.primeFactors, m / p ≡ 1 [MOD p]) → ¬ m.primeFactors.lcm (fun p => p - 1) ∣ m - 1

theorem main : H1 → H2 → OMA.R_oeis_a317357_R1.H2 := by
  intro localTest exclude n hn composite sq h
  have interval : range (n + 1) = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hit : n + 1 ∣ 1 + ∑ i ∈ range (n + 1), i ^ n := by
    rw [interval, sum_insert (by simp), zero_pow (by omega : n ≠ 0), zero_add]
    apply Nat.modEq_zero_iff_dvd.mp
    apply (h.add_left 1).trans
    rw [Nat.add_comm 1 n]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have atPrime (p : ℕ) (hp : p ∈ (n + 1).primeFactors) :=
    (localTest (n + 1) n p (by omega) (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)).mp ((Nat.dvd_of_mem_primeFactors hp).trans hit)
  apply exclude (n + 1) (by omega) composite sq (fun p hp => (atPrime p hp).2)
  rw [Nat.add_sub_cancel]
  exact Finset.lcm_dvd fun p hp => (atPrime p hp).1

end OMA.R_oeis_a317357_R1_H2_R1
