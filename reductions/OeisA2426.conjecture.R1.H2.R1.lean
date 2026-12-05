import OMAReductions.R_OeisA2426_conjecture_R1
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.BigOperators.ModEq

-- Reduction of the composite direction of the A002426 primality criterion.
-- Credit: @arod19
namespace OMA.R_OeisA2426_conjecture_R1_H2_R1

open OeisA2426

/-- Odd prime powers can be studied via prime-power supercongruences. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → p ≠ 2 → 2 ≤ k → ¬ a (p ^ k) ≡ 1 [MOD (p ^ k) ^ 2]

/-- The remaining composites have at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n.primeFactors.Nontrivial → ¬ a n ≡ 1 [MOD n ^ 2]

lemma middle_mod_four (k : ℕ) :
    (2 ^ (k + 1) : ℕ).choose (2 ^ k) ≡ 2 [MOD 4] := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hle : (2 : ℕ)^k ≤ 2^(k+1) := by rw [pow_succ]; omega
  have hmul := hp.emultiplicity_choose_prime_pow hle (by positivity : (2 : ℕ)^k ≠ 0)
  rw [multiplicity_pow_self_of_prime hp.prime, show k + 1 - k = 1 by omega] at hmul
  have heven : 2 ∣ (2^(k+1) : ℕ).choose (2^k) :=
    hp.dvd_choose_pow (by positivity) (by rw [pow_succ]; have := pow_pos (by decide : 0 < (2 : ℕ)) k; omega)
  have hnot : ¬4 ∣ (2^(k+1) : ℕ).choose (2^k) := by
    change ¬ (2 : ℕ)^2 ∣ _
    rw [pow_dvd_iff_le_emultiplicity, hmul]
    decide
  change (2^(k+1) : ℕ).choose (2^k) % 4 = 2
  omega

lemma power_two_mod_four (k : ℕ) : a (2^(k+1)) ≡ 3 [MOD 4] := by
  let m : ℕ := 2^k
  have hm : 0 < m := by dsimp [m]; positivity
  have hd : (2 : ℕ) ^ (k + 1) = 2*m := by rw [pow_succ]; exact Nat.mul_comm _ _
  let f := fun i : ℕ => (2*m).choose (2*i) * (2*i).choose i
  let g := fun i : ℕ => (if i = 0 then 1 else 0) + (if i = m then 2 else 0)
  have hsum : ∑ i ∈ Finset.range (m+1), g i = 3 := by
    simp [g, Finset.sum_add_distrib, Finset.mem_range]
  rw [hd, a, show 2*m/2+1 = m+1 by omega, ← hsum]
  change (∑ i ∈ Finset.range (m+1), f i) ≡ (∑ i ∈ Finset.range (m+1), g i) [MOD 4]
  apply Nat.ModEq.sum
  intro i hi
  by_cases h0 : i = 0
  · subst i
    simp [f, g, hm.ne, Nat.ModEq]
  by_cases hlast : i = m
  · subst i
    simpa [f,g,hm.ne', ← hd, m] using middle_mod_four k
  have hlt : i < m := by have := Finset.mem_range.mp hi; omega
  have hd1 : 2 ∣ (2*m).choose (2*i) := by
    rw [← hd]
    exact Nat.prime_two.dvd_choose_pow (by omega) (by omega)
  have hd2 : 2 ∣ (2*i).choose i := Nat.two_dvd_centralBinom_of_one_le (by omega)
  have hdiv : 4 ∣ f i := mul_dvd_mul hd1 hd2
  simpa [g, h0, hlast] using (Nat.modEq_zero_iff_dvd.mpr hdiv)

lemma no_power_two_congruence (k : ℕ) : ¬ a (2^(k+1)) ≡ 1 [MOD (2^(k+1))^2] := by
  intro h
  have hdiv : 4 ∣ (2^(k+1) : ℕ)^2 := by
    refine ⟨(2^k : ℕ)^2, ?_⟩
    rw [pow_succ]
    ring
  have hbad := (power_two_mod_four k).symm.trans (h.of_dvd hdiv)
  norm_num [Nat.ModEq] at hbad

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1.H2 := by
  intro hpowers hmultiple n hn hnonprime
  by_cases hpower : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_def n).mp hpower
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have hk2 : 2 ≤ k := by
      by_contra! hlt
      have hk1 : k = 1 := by omega
      exact hnonprime (by simpa [hk1] using hp')
    by_cases htwo : p = 2
    · subst p
      cases k with
      | zero => omega
      | succ k => exact no_power_two_congruence k
    · exact hpowers p k hp' htwo hk2
  · exact hmultiple n hn ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hpower)

end OMA.R_OeisA2426_conjecture_R1_H2_R1
