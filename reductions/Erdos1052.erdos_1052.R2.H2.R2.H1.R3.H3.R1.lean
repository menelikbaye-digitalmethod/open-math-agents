import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3
-- Credit: @PetrouilFan

/-!
# The zero-modulo-four exponent case of the seed prime-pair bound

The target is H3 of the merged reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3: a uniform
bound on min p r for two distinct primes p, r in the simple support S that both divide
the seed 2 ^ a + 1, in the branch where 4 divides the exponent a. The general seed bound
already follows from the mod-4 split in that parent; the branch itself stays open.

H1 is the target with two further premises: every prime divisor of the seed is congruent
to 1 modulo 4, applied to p and to r. Dropping those two implications recovers H3
verbatim, so H1 is a genuine open weakening, not a restatement; it asks for no answer and
mentions no bound value. The restriction is not vacuous and is not a bookkeeping split:
it is a real congruence obstruction on the two seed primes.

H2 proves exactly that congruence. For a positive exponent a with 4 | a, a prime q dividing
2 ^ a + 1 is odd, and the square of 2 ^ (a / 2) has order four in the units of ZMod q;
hence four divides the order of the unit group, i.e. q % 4 = 1. This is the same proved
upstream argument as the merged sibling reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2
(lemma mod_four_and_val_two_of_dvd_two_pow_even_add_one), reproduced here because a
reduction may import only its parent module and Mathlib. main passes the two instances
of H2 to H1; both hypotheses are load-bearing.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3 hiding H1 H2 H3 main

/-- Open core: the seed prime-pair bound with the extra modulo-four premise on both primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      4 ∣ a →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      p % 4 = 1 → r % 4 = 1 → min p r ≤ B

/-- Upstream-proved bridge: every seed prime in the zero-modulo-four branch is 1 modulo 4. -/
def H2 : Prop :=
  ∀ a : ℕ, 5 ≤ a → 4 ∣ a →
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 4 = 1

/-- The order-four argument gives the congruence outright. -/
lemma bridge : H2 := by
  intro a ha ha4 p hp hdiv
  have heven : Even a := even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 4) ha4)
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    have hodd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by omega : a ≠ 0)).add_odd odd_one
    have hnot : ¬ 2 ∣ 2 ^ a + 1 := by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hodd
    exact hnot hdiv
  obtain ⟨k, hk⟩ := heven
  have ha2k : a = 2 * k := by omega
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) h2dvd
    have htwo := hp.two_le
    omega
  let y : (ZMod p)ˣ := Units.mk0 ((2 : ZMod p) ^ k) (pow_ne_zero k h2ne)
  have hy2 : (y ^ 2 : ZMod p) = -1 := by
    change ((2 : ZMod p) ^ k) ^ 2 = -1
    rw [← pow_mul, mul_comm k 2, ← ha2k]
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hy4 : y ^ 4 = 1 := by
    apply Units.ext
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
    change ((y ^ 2 : ZMod p)) ^ 2 = 1
    rw [hy2]
    norm_num
  have hy2ne : y ^ 2 ≠ 1 := by
    intro h1
    have hcontra : (1 : ZMod p) = -1 := by
      have hv := congrArg Units.val h1
      rw [Units.val_one] at hv
      exact hv.symm.trans hy2
    have hzero : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination hcontra
      simpa [one_add_one_eq_two] using this
    exact h2ne hzero
  have hord4 : orderOf y = 4 := by
    have hd4 : orderOf y ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hy4
    have hne1 : orderOf y ≠ 1 := fun h => hy2ne (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have hne2 : orderOf y ≠ 2 := fun h => hy2ne (h ▸ pow_orderOf_eq_one y)
    have hle4 : orderOf y ≤ 4 := Nat.le_of_dvd (by decide) hd4
    have hpos : 0 < orderOf y := orderOf_pos y
    have hcases : orderOf y = 1 ∨ orderOf y = 2 ∨ orderOf y = 3 ∨ orderOf y = 4 := by omega
    rcases hcases with h | h | h | h
    · exact False.elim (hne1 h)
    · exact False.elim (hne2 h)
    · rw [h] at hd4
      omega
    · exact h
  have hdvd_card : orderOf y ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord4, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd_card
  have hp3 : 3 ≤ p := by
    have htwo := hp.two_le
    omega
  omega

/-- Compose the weakening with the proved congruence. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H3 := by
  intro h1 h2 c hc hpow
  obtain ⟨B, hB⟩ := h1 c hc hpow
  refine ⟨B, fun a S ha hcard hsub hS heq ha4 p r hp hr hpr hpS hrS hne => ?_⟩
  exact hB a S ha hcard hsub hS heq ha4 p r hp hr hpr hpS hrS hne
    (h2 a ha ha4 p hp ((dvd_mul_right p r).trans hpr))
    (h2 a ha ha4 r hr ((dvd_mul_left r p).trans hpr))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R1
