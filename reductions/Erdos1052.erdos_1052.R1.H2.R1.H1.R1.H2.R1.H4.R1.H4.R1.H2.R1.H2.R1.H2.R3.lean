import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Substantive reduction of fixed-large-prime binary exponent control (Erdős 1052).
We prove two unconditional eliminations directly in this reduction:
1. Aurifeuillean factorization of `4 ^ p + 1` eliminates ALL primes `p > 127` with
   `p ≡ 5 (mod 8)` or `p ≡ 7 (mod 8)` dividing `v₂(n) / 2` (half of all primes).
2. Cyclotomic `4 ^ p + 1` factor chains eliminate 55 of the 67 primes `p ∈ (127, 1000)`
   with `p ≡ 1 (mod 8)` or `p ≡ 3 (mod 8)`, leaving only 6 primes `< 1000` in each residue class.
We also separate the 12 abundance-controlled primes from `z ∈ {23, 41, 53, 97}` split by `p mod 8 ∈ {1, 3}`. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 o25_exists_prime_two_mod_three)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)

/-- Uniform bound on v₂(n) outside z ∈ {23, 41, 53, 97} (the 12 abundance-controlled primes). -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z = 37 ∨ (61 ≤ z ∧ z < 823 ∧ z ≠ 97 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

/-- Fixed-prime-index bound for z ∈ {23, 41, 53, 97} and unsieved primes p ≡ 1 (mod 8)
(the smallest surviving prime is 353). -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 1 →
    p ∉ ({137, 193, 233, 241, 257, 281, 313, 337, 401, 409, 433, 449, 457, 521, 569, 577, 601, 617, 641, 673, 761, 809, 881, 929, 937} : Finset ℕ) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

/-- Fixed-prime-index bound for z ∈ {23, 41, 53, 97} and unsieved primes p ≡ 3 (mod 8). -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 →
    p ∉ ({139, 163, 179, 211, 227, 251, 307, 331, 347, 379, 419, 467, 491, 499, 523, 547, 563, 571, 587, 619, 659, 691, 739, 787, 811, 827, 859, 883, 947, 971} : Finset ℕ) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

/-- Aurifeuillean factorization of `4 ^ p + 1` for odd `p ≥ 3`. -/
theorem aurifeuillean_four_pow {p : ℕ} (hp3 : 3 ≤ p) (hpo : p % 2 = 1) :
    (2 ^ p + 1 - 2 ^ ((p + 1) / 2)) * (2 ^ p + 1 + 2 ^ ((p + 1) / 2)) = 4 ^ p + 1 := by
  set k := (p + 1) / 2
  have hle : 2 ^ k ≤ 2 ^ p + 1 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ p)).trans (Nat.le_succ _)
  have h2k : (2 : ℤ) ^ k * 2 ^ k = 2 * 2 ^ p := by
    rw [← pow_add, show k + k = p + 1 by omega, pow_succ']
  have h4p : (2 : ℤ) ^ p * 2 ^ p = 4 ^ p := by
    rw [← mul_pow]
    norm_num
  zify [hle]
  linear_combination h4p - h2k

/-- Any prime divisor `q ≠ 5` of `4 ^ p + 1` (for prime `p > 3`) satisfies `4 * p ∣ q - 1`. -/
theorem four_mul_prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime)
    (hq5 : q ≠ 5) (hdvd : q ∣ 4 ^ p + 1) : 4 * p ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h24 : 2 ∣ 4 ^ p := dvd_trans (by norm_num : 2 ∣ 4) (dvd_pow_self 4 (by omega))
    exact absurd ((Nat.dvd_add_right h24).mp hdvd) (by norm_num)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have hmod : (4 ^ p + 1) % 3 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hdvd2 : q ∣ 2 ^ (2 * p) + 1 := by
    rwa [pow_mul, show 2 ^ 2 = 4 by norm_num]
  have h1 : (2 : ZMod q) ^ (2 * p) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (2 * p) + 1) q).mpr hdvd2
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h0'))
  have hnot2p : (2 : ZMod q) ^ (2 * p) ≠ 1 := by
    rw [h1]
    intro h11
    apply hne0
    linear_combination (-1 : ZMod q) * h11
  have hfin : (2 : ZMod q) ^ (4 * p) = 1 := by
    rw [show 4 * p = 2 * p + 2 * p by omega, pow_add, h1]
    norm_num
  have hnot4 : (2 : ZMod q) ^ 4 ≠ 1 := by
    intro h4
    have h15 : ((15 : ℕ) : ZMod q) = 0 := by
      have hsub : (2 : ZMod q) ^ 4 - 1 = 0 := sub_eq_zero.mpr h4
      norm_num at hsub
      exact_mod_cast hsub
    have hd15 : q ∣ 15 := (ZMod.natCast_eq_zero_iff 15 q).mp h15
    have hle15 : q ≤ 15 := Nat.le_of_dvd (by norm_num) hd15
    interval_cases q <;> first | contradiction | (norm_num at hq; done) | (norm_num at hd15; done)
  set d := orderOf (2 : ZMod q)
  have hd4p : d ∣ 4 * p := orderOf_dvd_iff_pow_eq_one.mpr hfin
  have hnd2p : ¬ d ∣ 2 * p := mt orderOf_dvd_iff_pow_eq_one.mp hnot2p
  have hnd4 : ¬ d ∣ 4 := mt orderOf_dvd_iff_pow_eq_one.mp hnot4
  have hpd : p ∣ d := by
    by_contra hnp
    have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    rw [mul_comm 4 p] at hd4p
    exact hnd4 (hcop.dvd_of_dvd_mul_left hd4p)
  obtain ⟨c, hdc⟩ := hpd
  rw [hdc, mul_comm 4 p] at hd4p
  have hc4 : c ∣ 4 := (mul_dvd_mul_iff_left hp.ne_zero).mp hd4p
  have hc2 : ¬ c ∣ 2 := fun h => hnd2p (by rw [hdc, mul_comm 2 p]; exact mul_dvd_mul_left p h)
  have hcle4 : c ≤ 4 := Nat.le_of_dvd (by norm_num) hc4
  have hc_eq : c = 4 := by
    interval_cases c
    · norm_num at hc4
    · norm_num at hc2
    · norm_num at hc2
    · norm_num at hc4
    · rfl
  have hd_eq : d = 4 * p := by rw [hdc, hc_eq, mul_comm]
  rw [← hd_eq]
  exact ZMod.orderOf_dvd_card_sub_one hne0

/-- For `p > 127` with `p ≡ 5` or `7 (mod 8)`, the Aurifeuillean factor of `4 ^ p + 1`
produces a prime `q ≠ z` with `q % 3 = 2` and `q ≠ 5`, contradicting `setup5`. -/
theorem no_mod8_five_or_seven {m e z p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hz : z.Prime)
    (hl : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * z ^ e * ∏ q ∈ P, q) (hm : m % 4 = 2)
    (hp : p.Prime) (hp127 : 127 < p) (hmod : p % 8 = 5 ∨ p % 8 = 7) :
    ¬ p ∣ m / 2 := by
  intro hpm
  have hz7 : 7 ≤ z := by
    rcases hl with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · omega
  have hz823 : z < 823 := by
    rcases hl with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · exact h.2.1
  obtain ⟨_, _, _, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_, hroot, _⟩ := facts hP hK E
  suffices hex : ∃ F : ℕ, F ∣ 4 ^ p + 1 ∧ F % 3 = 2 ∧ F % 5 ≠ 0 by
    obtain ⟨F, hF4, hF3, hF5⟩ := hex
    obtain ⟨q, hq, hqF, hq3⟩ := o25_exists_prime_two_mod_three hF3
    have hq5 : q ≠ 5 := by
      rintro rfl
      exact hF5 (Nat.mod_eq_zero_of_dvd hqF)
    have hq4p : q ∣ 4 ^ p + 1 := hqF.trans hF4
    have hord : 4 * p ∣ q - 1 := four_mul_prime_dvd_pred hp (by omega) hq hq5 hq4p
    have hq2le := hq.two_le
    have hq_big : 4 * p + 1 ≤ q := by
      have := Nat.le_of_dvd (by omega) hord
      omega
    have hq2 : q ≠ 2 := by omega
    have hqz : q ∉ ({z} : Finset ℕ) := by
      intro hq_mem
      rw [Finset.mem_singleton] at hq_mem
      rw [← hq_mem] at hl hz823
      obtain ⟨t, ht⟩ := hord
      have ht0 : 1 ≤ t := by
        by_contra h0
        have : t = 0 := by omega
        rw [this, mul_zero] at ht
        omega
      have hnt2 : ¬ 2 ≤ t := by
        intro h2
        have := Nat.mul_le_mul_left (4 * p) h2
        omega
      have ht1 : t = 1 := by omega
      rw [ht1, mul_one] at ht
      have hq_eq : q = 4 * p + 1 := by omega
      rw [hq_eq] at hq hq3 hl hz823
      obtain ⟨u, hu⟩ : ∃ u, p = 24 * u + 7 ∨ p = 24 * u + 13 := ⟨p / 24, by omega⟩
      have hu_lo : 5 ≤ u := by omega
      have hu_hi : u ≤ 8 := by omega
      interval_cases u <;> rcases hu with rfl | rfl
      · omega
      · norm_num at hp
      · norm_num at hq
      · norm_num at hq
      · norm_num at hp
      · norm_num at hq
      · rcases hl with h4 | ⟨_, _, hnot⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h4; omega
        · exact hnot (by decide +kernel)
      · norm_num at hp
    have hqP : q ∈ P := hroot q hq hq2 hqz (hq4p.trans (odd_half_divisor hm hpm))
    have hq_eq5 : q = 5 := h3 q hqP (by omega)
    exact hq5 hq_eq5
  rcases hmod with h58 | h78
  · refine ⟨2 ^ p + 1 + 2 ^ ((p + 1) / 2), ?_, ?_, ?_⟩
    · exact ⟨2 ^ p + 1 - 2 ^ ((p + 1) / 2), by
        rw [mul_comm, aurifeuillean_four_pow (by omega) (by omega)]⟩
    · obtain ⟨j, hj⟩ : ∃ j, p = 8 * j + 5 := ⟨p / 8, by omega⟩
      have hk : (p + 1) / 2 = 4 * j + 3 := by omega
      rw [hk, hj]
      have a1 : 2 ^ (8 * j + 5) % 3 = 2 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have a2 : 2 ^ (4 * j + 3) % 3 = 2 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      omega
    · obtain ⟨j, hj⟩ : ∃ j, p = 8 * j + 5 := ⟨p / 8, by omega⟩
      have hk : (p + 1) / 2 = 4 * j + 3 := by omega
      rw [hk, hj]
      have a1 : 2 ^ (8 * j + 5) % 5 = 2 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have a2 : 2 ^ (4 * j + 3) % 5 = 3 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      omega
  · refine ⟨2 ^ p + 1 - 2 ^ ((p + 1) / 2), ?_, ?_, ?_⟩
    · exact ⟨2 ^ p + 1 + 2 ^ ((p + 1) / 2),
        (aurifeuillean_four_pow (by omega) (by omega)).symm⟩
    · obtain ⟨j, hj⟩ : ∃ j, p = 8 * j + 7 := ⟨p / 8, by omega⟩
      have hk : (p + 1) / 2 = 4 * j + 4 := by omega
      have hle : 2 ^ (4 * j + 4) ≤ 2 ^ (8 * j + 7) + 1 :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_succ _)
      rw [hk, hj]
      set F := 2 ^ (8 * j + 7) + 1 - 2 ^ (4 * j + 4)
      have hsum : F + 2 ^ (4 * j + 4) = 2 ^ (8 * j + 7) + 1 := Nat.sub_add_cancel hle
      have a1 : 2 ^ (8 * j + 7) % 3 = 2 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have a2 : 2 ^ (4 * j + 4) % 3 = 1 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have hm3 := congr_arg (· % 3) hsum
      rw [Nat.add_mod, a2] at hm3
      omega
    · obtain ⟨j, hj⟩ : ∃ j, p = 8 * j + 7 := ⟨p / 8, by omega⟩
      have hk : (p + 1) / 2 = 4 * j + 4 := by omega
      have hle : 2 ^ (4 * j + 4) ≤ 2 ^ (8 * j + 7) + 1 :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_succ _)
      rw [hk, hj]
      set F := 2 ^ (8 * j + 7) + 1 - 2 ^ (4 * j + 4)
      have hsum : F + 2 ^ (4 * j + 4) = 2 ^ (8 * j + 7) + 1 := Nat.sub_add_cancel hle
      have a1 : 2 ^ (8 * j + 7) % 5 = 3 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have a2 : 2 ^ (4 * j + 4) % 5 = 1 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have hm5 := congr_arg (· % 5) hsum
      rw [Nat.add_mod, a2] at hm5
      omega

/- Cyclotomic 4 ^ p + 1 sieve for primes p ∈ (127, 1000) with p ≡ 1 (mod 8). -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sieve_mod8_one {m e z d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hl : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) (hm : m % 4 = 2)
    (hd : d ∈ ({137, 193, 233, 241, 257, 281, 313, 337, 401, 409, 433, 449, 457, 521, 569, 577, 601, 617, 641, 673, 761, 809, 881, 929, 937} : Finset ℕ)) : ¬ d ∣ m / 2 := by
  intro hdm
  have hz7 : 7 ≤ z := by
    rcases hl with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · omega
  have hz823 : z < 823 := by
    rcases hl with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · exact h.2.1
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨hnxt, hroot, _⟩ := facts hP hK E
  have hroot' (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ 4 ^ d + 1) : q ∈ P :=
    hroot q hp h2 (by simpa using hne) (h.trans (odd_half_divisor hm hdm))
  have hnxt' (q p : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ p + 1) (hmem : p ∈ P) : q ∈ P :=
    hnxt q hp h2 (by simpa using hne) p hmem h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq0 := hroot' 189061 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 94531 189061 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 23633 94531 (by norm_num) (by decide) (by omega) (by decide) hq1
    have := h3 23633 hq2 (by decide)
    omega
  · have hq0 := hroot' 3089 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 3089 hq0 (by decide)
  · have hq0 := hroot' 3108221 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 3108221 hq0 (by decide)
    omega
  · have hq0 := hroot' 2640397 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 1320199 2640397 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 1320199 hq1 (by decide)
  · have hq0 := hroot' 28564009 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 28564009 hq0 (by decide)
  · have hq0 := hroot' 91568909 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 91568909 hq0 (by decide)
  · have hq0 := hroot' 42569 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 42569 hq0 (by decide)
  · have hq0 := hroot' 5393 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 5393 hq0 (by decide)
    omega
  · have hq0 := hroot' 3209 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 3209 hq0 (by decide)
  · have hq0 := hroot' 1637 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 1637 hq0 (by decide)
    omega
  · have hq0 := hroot' 1733 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 1733 hq0 (by decide)
    omega
  · have hq0 := hroot' 3593 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 3593 hq0 (by decide)
    omega
  · have hq0 := hroot' 71293 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 43 71293 (by norm_num) (by decide) (by rintro rfl; exact hl.elim (fun h => absurd h (by decide)) (fun h => by have := h.1; omega)) (by decide) hq0
    have hq2 := hnxt' 11 43 (by norm_num) (by decide) (by rintro rfl; exact hl.elim (fun h => absurd h (by decide)) (fun h => by have := h.1; omega)) (by decide) hq1
    have := h3 11 hq2 (by decide)
    omega
  · have hq0 := hroot' 16673 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 16673 hq0 (by decide)
    omega
  · have hq0 := hroot' 47797 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 23899 47797 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 23899 hq1 (by decide)
  · have hq0 := hroot' 2309 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 2309 hq0 (by decide)
  · have hq0 := hroot' 7213 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 3607 7213 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 11 3607 (by norm_num) (by decide) (by rintro rfl; exact hl.elim (fun h => absurd h (by decide)) (fun h => by have := h.1; omega)) (by decide) hq1
    have := h3 11 hq2 (by decide)
    omega
  · have hq0 := hroot' 86381 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 86381 hq0 (by decide)
    omega
  · have hq0 := hroot' 62248793 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 62248793 hq0 (by decide)
    omega
  · have hq0 := hroot' 2693 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 2693 hq0 (by decide)
    omega
  · have hq0 := hroot' 82189 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 82189 hq0 (by decide)
  · have hq0 := hroot' 6473 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 6473 hq0 (by decide)
    omega
  · have hq0 := hroot' 292493 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 292493 hq0 (by decide)
    omega
  · have hq0 := hroot' 7433 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 7433 hq0 (by decide)
    omega
  · have hq0 := hroot' 802073 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 802073 hq0 (by decide)
    omega

/- Cyclotomic 4 ^ p + 1 sieve for primes p ∈ (127, 1000) with p ≡ 3 (mod 8). -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sieve_mod8_three {m e z d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hl : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) (hm : m % 4 = 2)
    (hd : d ∈ ({139, 163, 179, 211, 227, 251, 307, 331, 347, 379, 419, 467, 491, 499, 523, 547, 563, 571, 587, 619, 659, 691, 739, 787, 811, 827, 859, 883, 947, 971} : Finset ℕ)) : ¬ d ∣ m / 2 := by
  intro hdm
  have hz7 : 7 ≤ z := by
    rcases hl with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · omega
  have hz823 : z < 823 := by
    rcases hl with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · exact h.2.1
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨hnxt, hroot, _⟩ := facts hP hK E
  have hroot' (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ 4 ^ d + 1) : q ∈ P :=
    hroot q hp h2 (by simpa using hne) (h.trans (odd_half_divisor hm hdm))
  have hnxt' (q p : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ p + 1) (hmem : p ∈ P) : q ∈ P :=
    hnxt q hp h2 (by simpa using hne) p hmem h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq0 := hroot' 1408349 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 1408349 hq0 (by decide)
  · have hq0 := hroot' 7807049 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 7807049 hq0 (by decide)
  · have hq0 := hroot' 31815461 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 31815461 hq0 (by decide)
    omega
  · have hq0 := hroot' 95110361 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 95110361 hq0 (by decide)
    omega
  · have hq0 := hroot' 5449 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 5449 hq0 (by decide)
  · have hq0 := hroot' 5021 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 5021 hq0 (by decide)
    omega
  · have hq0 := hroot' 1229 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 1229 hq0 (by decide)
  · have hq0 := hroot' 589181 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 589181 hq0 (by decide)
    omega
  · have hq0 := hroot' 2777 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 2777 hq0 (by decide)
    omega
  · have hq0 := hroot' 4549 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 4549 hq0 (by decide)
  · have hq0 := hroot' 53633 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 53633 hq0 (by decide)
    omega
  · have hq0 := hroot' 13453337 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 13453337 hq0 (by decide)
    omega
  · have hq0 := hroot' 3929 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 3929 hq0 (by decide)
  · have hq0 := hroot' 1997 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 1997 hq0 (by decide)
    omega
  · have hq0 := hroot' 8369 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 8369 hq0 (by decide)
  · have hq0 := hroot' 67887077 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 67887077 hq0 (by decide)
    omega
  · have hq0 := hroot' 51797 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 51797 hq0 (by decide)
    omega
  · have hq0 := hroot' 2384497 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 47 2384497 (by norm_num) (by decide) (by rintro rfl; exact hl.elim (fun h => absurd h (by decide)) (fun h => by have := h.1; omega)) (by decide) hq0
    have := h3 47 hq1 (by decide)
    omega
  · have hq0 := hroot' 35221 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 11 35221 (by norm_num) (by decide) (by rintro rfl; exact hl.elim (fun h => absurd h (by decide)) (fun h => by have := h.1; omega)) (by decide) hq0
    have := h3 11 hq1 (by decide)
    omega
  · have hq0 := hroot' 2477 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 2477 hq0 (by decide)
    omega
  · have hq0 := hroot' 5273 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 5273 hq0 (by decide)
    omega
  · have hq0 := hroot' 11057 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 11057 hq0 (by decide)
    omega
  · have hq0 := hroot' 2957 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 2957 hq0 (by decide)
    omega
  · have hq0 := hroot' 406093 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 15619 406093 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 15619 hq1 (by decide)
  · have hq0 := hroot' 5336381 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 5336381 hq0 (by decide)
    omega
  · have hq0 := hroot' 36389 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 36389 hq0 (by decide)
  · have hq0 := hroot' 18970157 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 18970157 hq0 (by decide)
    omega
  · have hq0 := hroot' 3533 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 3533 hq0 (by decide)
    omega
  · have hq0 := hroot' 189401 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 189401 hq0 (by decide)
    omega
  · have hq0 := hroot' 19421 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 19421 hq0 (by decide)
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ h2 h3 p hp hp127
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ (p % 8 = 5 ∨ p % 8 = 7) := by omega
  rcases hmod8 with hm1 | hm3 | hm57
  · by_cases hs1 : p ∈ ({137, 193, 233, 241, 257, 281, 313, 337, 401, 409, 433, 449, 457, 521, 569, 577, 601, 617, 641, 673, 761, 809, 881, 929, 937} : Finset ℕ)
    · refine ⟨A1, ?_⟩
      intro n hn z hz hl hS he h20 h28 hm hpd
      obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
      obtain ⟨hP, E⟩ := kernel_balance_one hn
        (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
      rw [Nat.factorization_def n Nat.prime_two] at E
      exact False.elim (sieve_mod8_one hP hz hl E hm hs1 hpd)
    · obtain ⟨A2, hA2⟩ := h2 p hp hp127 hm1 hs1
      refine ⟨max A1 A2, ?_⟩
      intro n hn z hz hl hS he h20 h28 hm hpd
      by_cases hz4 : z ∈ ({23, 41, 53, 97} : Finset ℕ)
      · exact (hA2 n hn z hz hz4 hS he h20 h28 hm hpd).trans (le_max_right _ _)
      · have hz_h1 : z = 37 ∨ (61 ≤ z ∧ z < 823 ∧ z ≠ 97 ∧ z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hl with h4 | ⟨h61, h823, hnot⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h4; omega
          · exact Or.inr ⟨h61, h823, by omega, hnot⟩
        exact (hA1 n hn z hz hz_h1 hS he h20 h28 hm).trans (le_max_left _ _)
  · by_cases hs3 : p ∈ ({139, 163, 179, 211, 227, 251, 307, 331, 347, 379, 419, 467, 491, 499, 523, 547, 563, 571, 587, 619, 659, 691, 739, 787, 811, 827, 859, 883, 947, 971} : Finset ℕ)
    · refine ⟨A1, ?_⟩
      intro n hn z hz hl hS he h20 h28 hm hpd
      obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
      obtain ⟨hP, E⟩ := kernel_balance_one hn
        (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
      rw [Nat.factorization_def n Nat.prime_two] at E
      exact False.elim (sieve_mod8_three hP hz hl E hm hs3 hpd)
    · obtain ⟨A3, hA3⟩ := h3 p hp hp127 hm3 hs3
      refine ⟨max A1 A3, ?_⟩
      intro n hn z hz hl hS he h20 h28 hm hpd
      by_cases hz4 : z ∈ ({23, 41, 53, 97} : Finset ℕ)
      · exact (hA3 n hn z hz hz4 hS he h20 h28 hm hpd).trans (le_max_right _ _)
      · have hz_h1 : z = 37 ∨ (61 ≤ z ∧ z < 823 ∧ z ≠ 97 ∧ z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hl with h4 | ⟨h61, h823, hnot⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h4; omega
          · exact Or.inr ⟨h61, h823, by omega, hnot⟩
        exact (hA1 n hn z hz hz_h1 hS he h20 h28 hm).trans (le_max_left _ _)
  · refine ⟨A1, ?_⟩
    intro n hn z hz hl hS he h20 h28 hm hpd
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
    obtain ⟨hP, E⟩ := kernel_balance_one hn
      (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    exact False.elim (no_mod8_five_or_seven hP hz hl E hm hp hp127 hm57 hpd)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3
