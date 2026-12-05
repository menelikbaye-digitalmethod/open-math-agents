import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H4.R1.H1: a prime p = 5 (mod 24) divides both
-- 1 + 2^a and 1 + 3^e. Since p = 5 (mod 8), 2 is a quadratic non-residue, and since p = 1 (mod 4) and
-- p = 2 (mod 3), quadratic reciprocity makes 3 a non-residue too; Euler's criterion gives
-- 2^((p-1)/2) = 3^((p-1)/2) = -1 (mod p). The exponents a and e are odd multiples of (p-1)/2, so
-- 2^a = 3^e = -1 (mod p). Both 1 + 2^a and 1 + 3^e are factors of the unitary divisor sum
-- 2 n = prod (1 + q^(v_q(n))), so p^2 divides 2 n, hence n.

namespace OMAStepE1052Euler

theorem two_pow_half (p : ℕ) [Fact p.Prime] (h8 : p % 8 = 5) :
    (2 : ZMod p) ^ (p / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega),
    if_neg (by omega)] at h
  push_cast at h
  exact h.symm

theorem three_pow_half (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (h3 : p % 3 = 2) :
    (3 : ZMod p) ^ (p / 2) = -1 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by norm_num)
  have hrec' : legendreSym p 3 = legendreSym 3 p := by
    push_cast at hrec
    exact hrec.symm
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      push_cast
      omega
    rw [hm, legendreSym.at_two (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have h := legendreSym.eq_pow p 3
  rw [hrec', h3p] at h
  push_cast at h
  exact h.symm

theorem main (n p : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h3n : 3 ∣ n) (hp : p.Prime)
    (h24 : p % 24 = 5) (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 3 % 4 = 2)
    (hda : p / 4 ∣ padicValNat 2 n / 2) (hde : p / 4 ∣ n.factorization 3 / 2) :
    p ^ 2 ∣ n := by
  haveI := Fact.mk hp
  have hn0 : n ≠ 0 := hn.2.ne'
  have hhalf : p / 2 = 2 * (p / 4) := by omega
  have h2 : (2 : ZMod p) ^ padicValNat 2 n = -1 := by
    obtain ⟨α, hα⟩ := hda
    have hodd : Odd α := by
      have h1 : (padicValNat 2 n / 2) % 2 = 1 := by omega
      rw [hα] at h1
      exact (Nat.odd_mul.mp (Nat.odd_iff.mpr h1)).2
    have hae : padicValNat 2 n = (p / 2) * α := by
      have h2a : padicValNat 2 n = 2 * (padicValNat 2 n / 2) := by omega
      rw [h2a, hα, hhalf]
      ring
    rw [hae, pow_mul, two_pow_half p (by omega), hodd.neg_one_pow]
  have h3 : (3 : ZMod p) ^ n.factorization 3 = -1 := by
    obtain ⟨β, hβ⟩ := hde
    have hodd : Odd β := by
      have h1 : (n.factorization 3 / 2) % 2 = 1 := by omega
      rw [hβ] at h1
      exact (Nat.odd_mul.mp (Nat.odd_iff.mpr h1)).2
    have hbe : n.factorization 3 = (p / 2) * β := by
      have h2e : n.factorization 3 = 2 * (n.factorization 3 / 2) := by omega
      rw [h2e, hβ, hhalf]
      ring
    rw [hbe, pow_mul, three_pow_half p (by omega) (by omega), hodd.neg_one_pow]
  have hd2 : p ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2]
    ring
  have hd3 : p ∣ 1 + 3 ^ n.factorization 3 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h3]
    ring
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have hsub : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h2mem
    · rw [Finset.mem_singleton.mp hx]
      exact h3mem
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) hsub
  rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3), hbal,
    Nat.factorization_def n Nat.prime_two] at hdvd
  have hp2 : p ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hd2 hd3).trans hdvd
  have hcop : Nat.Coprime (p ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega))
  exact hcop.dvd_of_dvd_mul_left hp2

end OMAStepE1052Euler

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1.H1 :=
  fun n p hn h3n hp h24 ha he hda hde =>
    OMAStepE1052Euler.main n p hn h3n hp h24 ha he hda hde
