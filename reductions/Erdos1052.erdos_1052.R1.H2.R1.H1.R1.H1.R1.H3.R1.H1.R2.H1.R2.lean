import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2
import Mathlib.NumberTheory.Fermat

-- Separate the primes supplied by the factor 3^e+1 from the other simple
-- odd primes in the unitary divisor product. When 4 divides e, each prime
-- in the first group is 1 modulo 8 and its successor has 2-adic valuation 1.
-- Thus the first contribution is a count, while the second is a weighted sum.
-- The bounds in H1 and H2 remain to be proved.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R2

def H1 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    500 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    n.factorization 3 % 4 = 0 →
    (((n.primeFactors.erase 2).erase 3).filter (fun q => q ∣ 3 ^ (n.factorization 3) + 1)).card ≤ A

def H2 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    500 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    n.factorization 3 % 4 = 0 →
    (∑ q ∈ ((n.primeFactors.erase 2).erase 3).filter (fun q => ¬ q ∣ 3 ^ (n.factorization 3) + 1),
      (q + 1).factorization 2) ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1



theorem two_weight_of_even_power (e : ℕ) (he : e % 2 = 0) :
    (1 + 3 ^ e).factorization 2 = 1 := by
  have hpow : 3 ^ e % 4 = 1 := by
    have heq : e = 2 * (e / 2) := by omega
    conv_lhs => rw [heq, pow_mul]
    have h9 (k : ℕ) : 9 ^ k % 4 = 1 := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih] <;> decide
    exact h9 (e / 2)
  have hn : 1 + 3 ^ e ≠ 0 := by omega
  have hd : 2 ∣ 1 + 3 ^ e := by omega
  have hnd : ¬ 2 ^ 2 ∣ 1 + 3 ^ e := by norm_num; omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ (1 + 3 ^ e).factorization 2 :=
    fun h => hnd ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  omega

theorem balance_two {a e : ℕ} {P : Finset ℕ} (ha : 0 < a) (he : e % 2 = 0)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p) :
    a = ∑ p ∈ P, (p + 1).factorization 2 := by
  have hp0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hsucc : ∀ p ∈ P, p + 1 ≠ 0 := fun p _ => by omega
  have hpz : ∀ p ∈ P, p.factorization 2 = 0 := by
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm
  have hzero : (2 ^ a + 1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd : 2 ∣ 2 ^ a := dvd_pow_self _ (by omega)
    omega
  have hthree : (3 ^ e).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
  have hh := congrArg (fun x : ℕ => x.factorization 2) bal
  change ((2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1)).factorization 2 =
      (2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p).factorization 2 at hh
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hsucc),
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Finsupp.add_apply, Nat.factorization_prod_apply hsucc,
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hp0),
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Finsupp.add_apply, Nat.factorization_prod_apply hp0, Finset.sum_eq_zero hpz,
      hzero, two_weight_of_even_power e he, hthree,
      Nat.factorization_pow_self Nat.prime_two] at hh
  omega

theorem unitary_two_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 2 = 0) :
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (p + 1).factorization 2 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have h2n : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect h)
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by decide) hs
  have hsum := balance_two h2n he hP E
  rw [← Nat.factorization_def n Nat.prime_two]
  have hset : (n.primeFactors.erase 2).erase 3 =
      (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
    tauto
  rw [hset]
  exact hsum

lemma seed_weight_one {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (he : e % 4 = 0) (hd : q ∣ 3 ^ e + 1) : (q + 1).factorization 2 = 1 := by
  have he' : e / 4 * 4 = e := by omega
  have hd' : q ∣ (3 ^ (e / 4)) ^ (2 ^ 2) + 1 := by
    change q ∣ (3 ^ (e / 4)) ^ 4 + 1
    rwa [← pow_mul, he']
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd'
  change q = k * 8 + 1 at hk
  have ht : 2 ∣ q + 1 := by omega
  have hf : ¬ (2 : ℕ) ^ 2 ∣ q + 1 := by change ¬ 4 ∣ q + 1; omega
  have hpos : 1 ≤ (q + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) ht
  have hsmall : ¬ 2 ≤ (q + 1).factorization 2 :=
    fun h => hf ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr h)
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hsmall)) hpos

lemma split_weight {n e : ℕ} (he : e % 4 = 0) :
    (∑ q ∈ (n.primeFactors.erase 2).erase 3, (q + 1).factorization 2) =
      (((n.primeFactors.erase 2).erase 3).filter (fun q => q ∣ 3 ^ e + 1)).card +
      ∑ q ∈ ((n.primeFactors.erase 2).erase 3).filter (fun q => ¬ q ∣ 3 ^ e + 1),
        (q + 1).factorization 2 := by
  let s := (n.primeFactors.erase 2).erase 3
  let P : ℕ → Prop := fun q => q ∣ 3 ^ e + 1
  have hcount : (∑ q ∈ s.filter P, (q + 1).factorization 2) = (s.filter P).card := by
    calc
      _ = ∑ q ∈ s.filter P, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro q hq
        obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hs'⟩ := Finset.mem_erase.mp hs
        obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hs'
        exact seed_weight_one (Nat.prime_of_mem_primeFactors hqn) hq2 he hd
      _ = _ := by simp
  change _ = (s.filter P).card + _
  rw [← hcount]
  exact (Finset.sum_filter_add_sum_filter_not s P (fun q => (q + 1).factorization 2)).symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, ?_⟩
  intro n hn hthree hlarge hesieve hasieve he
  have hcount := hB n hn hthree hlarge hesieve hasieve he
  have hrest := hC n hn hthree hlarge hesieve hasieve he
  rw [unitary_two_budget hn hthree (by omega), split_weight he]
  exact Nat.add_le_add hcount hrest

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R2
