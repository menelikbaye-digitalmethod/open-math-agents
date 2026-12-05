import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1

open Finset

/-- Uniform bound for odd prime divisors common to the exponent and its binary shift. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let a := n.factorization 2
    (((Nat.gcd a (1 + 2 ^ a)).primeFactors).filter (fun p => p ≠ 2)).card ≤ K

/-- Uniform bound for the base-two Wieferich divisors of the shift coprime to the exponent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    let a := n.factorization 2
    ((1 + 2 ^ a).primeFactors.filter
      (fun p => p ≠ 2 ∧ ¬ p ∣ a ∧ 2 ^ (p - 1) % (p ^ 2) = 1)).card ≤ K

-- This order argument also appears in intellicoins1's exponent_of_square in
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R3.
lemma shift_wieferich {p a : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hsq : p ^ 2 ∣ 1 + 2 ^ a) (hpa : ¬ p ∣ a) :
    2 ^ (p - 1) % (p ^ 2) = 1 := by
  have hcop : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hodd
  have hn2 : ¬ p ∣ 2 := hp.coprime_iff_not_dvd.mp hcop
  have hz : (1 : ZMod (p ^ 2)) + 2 ^ a = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff (1 + 2 ^ a) (p ^ 2)).mpr hsq
  have hn : (2 : ZMod (p ^ 2)) ^ a = -1 := eq_neg_of_add_eq_zero_left ((add_comm ((2 : ZMod (p ^ 2)) ^ a) 1).trans hz)
  have ha : orderOf (2 : ZMod (p ^ 2)) ∣ a * 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hn]
    simp
  have hpord : (orderOf (2 : ZMod (p ^ 2))).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    exact fun h => hp.not_dvd_mul hpa hn2 (h.trans ha)
  have heuler := Nat.ModEq.pow_totient (hcop.symm.pow_right 2)
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at heuler
  have hzEuler := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heuler
  have he : (2 : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hzEuler
  have hresult := orderOf_dvd_iff_pow_eq_one.mp
    (hpord.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one he))
  have hout : 2 ^ (p - 1) % p ^ 2 = 1 % p ^ 2 := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hresult
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  simpa only [Nat.mod_eq_of_lt hp2] using hout

/-- An odd prime dividing both the exponent and the shifted power lifts to a square divisor. -/
lemma common_factor_lifts {p a : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hpa : p ∣ a) (hm : p ∣ 1 + 2^a) : p^2 ∣ 1 + 2^a := by
  obtain ⟨b,rfl⟩ := hpa
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.mul_comm p b, pow_mul] at hm ⊢
  let x : ℕ := 2^b
  change p ∣ 1 + x^p at hm
  change p^2 ∣ 1 + x^p
  have hx : p ∣ x+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hm
    push_cast at hz ⊢
    simpa [ZMod.pow_card,add_comm] using hz
  have hnx : ¬p ∣ x := by
    intro h
    have h1 := (Nat.dvd_add_right h).mp hx
    exact hp.not_dvd_one h1
  have hval := padicValNat.pow_add_pow (hp.odd_of_ne_two hodd) hx hnx (hp.odd_of_ne_two hodd)
  have hpos : 1 ≤ padicValNat p (x + 1) :=
    one_le_padicValNat_of_dvd (Nat.succ_ne_zero x) hx
  have hval' : padicValNat p (x ^ p + 1) = padicValNat p (x + 1) + 1 := by
    simpa only [one_pow, padicValNat_self] using hval
  rw [Nat.add_comm, padicValNat_dvd_iff_le (Nat.succ_ne_zero _)]
  change 2 ≤ padicValNat p (x ^ p + 1)
  rw [hval']
  exact Nat.succ_le_succ hpos

lemma mac_square_zero_power {R : Type*} [CommRing R] (u : R) (hu : u ^ 2 = 0)
    (n : ℕ) : (1 + u) ^ n = 1 + (n : R) * u := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      linear_combination (n : R) * hu

-- Every root of minus one modulo an odd Wieferich prime lifts at the same exponent.
lemma mac_square_of_wieferich {p a : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hdiv : p ∣ 1 + 2 ^ a) (hw : 2 ^ (p - 1) % p ^ 2 = 1) :
    p ^ 2 ∣ 1 + 2 ^ a := by
  let x : ZMod (p ^ 2) := 2 ^ a
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hF : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have hmod : 2 ^ (p - 1) % p ^ 2 = 1 % p ^ 2 := by
      simpa only [Nat.mod_eq_of_lt hp2] using hw
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
  have hxF : x ^ (p - 1) = 1 := by
    change ((2 : ZMod (p ^ 2)) ^ a) ^ (p - 1) = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hF, one_pow]
  have heven : Even (p - 1) := hp.even_sub_one hodd
  have hxneg : (-x) ^ (p - 1) = 1 := by rw [heven.neg_pow, hxF]
  have hsquare : (1 + x) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff ((1 + 2 ^ a)^2) (p^2)).mpr
      (pow_dvd_pow_of_dvd hdiv 2)
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, x] using h
  have hkill : (p : ZMod (p ^ 2)) * (1 + x) = 0 := by
    have hd : p ^ 2 ∣ p * (1 + 2 ^ a) := by
      simpa only [sq] using Nat.mul_dvd_mul_left p hdiv
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, x] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hcast : ((p - 1 : ℕ) : ZMod (p^2)) = p - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hn := mac_square_zero_power (-(1 + x)) (by simpa only [neg_sq] using hsquare) (p - 1)
  rw [show 1 + -(1 + x) = -x by ring, hxneg, hcast] at hn
  have hz : 1 + x = 0 := by linear_combination hkill - hn
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, x] using hz

/-- The two sources of repeated odd prime factors give a disjoint and exhaustive count. -/
theorem square_shift_card_eq (a : ℕ) :
    ((1 + 2 ^ a).primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + 2 ^ a)).card =
      (((Nat.gcd a (1 + 2 ^ a)).primeFactors).filter (fun p => p ≠ 2)).card +
      ((1 + 2 ^ a).primeFactors.filter
        (fun p => p ≠ 2 ∧ ¬ p ∣ a ∧ 2 ^ (p - 1) % (p ^ 2) = 1)).card := by
  classical
  let A := (Nat.gcd a (1 + 2 ^ a)).primeFactors.filter (fun p => p ≠ 2)
  let B := (1 + 2 ^ a).primeFactors.filter
    (fun p => p ≠ 2 ∧ ¬ p ∣ a ∧ 2 ^ (p - 1) % (p ^ 2) = 1)
  have covered : (1 + 2 ^ a).primeFactors.filter
      (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + 2 ^ a) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hmem, hodd, hsquare⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    by_cases ha : p ∣ a
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hprime.mem_primeFactors ?_ ?_, hodd⟩
      · exact Nat.dvd_gcd ha (Nat.dvd_of_mem_primeFactors hmem)
      · exact Nat.gcd_ne_zero_right (Nat.mem_primeFactors.mp hmem).2.2
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hmem, hodd, ha,
        shift_wieferich hprime hodd hsquare ha⟩
  have exact_support : (1 + 2 ^ a).primeFactors.filter
      (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + 2 ^ a) = A ∪ B := by
    apply Finset.Subset.antisymm covered
    intro p hp
    rcases Finset.mem_union.mp hp with hA | hB
    · obtain ⟨hmem, hodd⟩ := Finset.mem_filter.mp hA
      have hprime := Nat.prime_of_mem_primeFactors hmem
      have hd := Nat.dvd_of_mem_primeFactors hmem
      have hpa : p ∣ a := hd.trans (Nat.gcd_dvd_left _ _)
      have hm : p ∣ 1 + 2 ^ a := hd.trans (Nat.gcd_dvd_right _ _)
      exact Finset.mem_filter.mpr ⟨hprime.mem_primeFactors hm (by simp), hodd,
        common_factor_lifts hprime hodd hpa hm⟩
    · obtain ⟨hmem, hodd, hpa, hw⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨hmem, hodd, mac_square_of_wieferich
        (Nat.prime_of_mem_primeFactors hmem) hodd (Nat.dvd_of_mem_primeFactors hmem) hw⟩
  have disj : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro p hpA hpB
    have hd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpA).1
    exact (Finset.mem_filter.mp hpB).2.2.1 (hd.trans (Nat.gcd_dvd_left _ _))
  exact (congrArg Finset.card exact_support).trans (Finset.card_union_of_disjoint disj)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K + L, ?_⟩
  intro n hn hfree S hS hexception
  rw [square_shift_card_eq]
  exact Nat.add_le_add (hK n hn hfree S hS hexception) (hL n hn hfree S hS hexception)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1
