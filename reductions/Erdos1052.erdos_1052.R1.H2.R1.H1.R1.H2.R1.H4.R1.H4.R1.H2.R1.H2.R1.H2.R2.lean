import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2
-- Credit: @vidinsky

/-!
Unconditionally eliminates every prime index p > 127 congruent to 5 or 7 modulo 8
from dividing padicValNat 2 n / 2, via the Aurifeuillian factorization
  4 ^ p + 1 = (2 ^ p - 2 ^ ((p + 1) / 2) + 1) * (2 ^ p + 2 ^ ((p + 1) / 2) + 1).
When p ≡ 5 (mod 8) the plus factor is 2 mod 3 and 1 mod 5; when p ≡ 7 (mod 8) the
minus factor is 2 mod 3 and 3 mod 5. In both cases that factor has a prime divisor
q ≡ 2 (mod 3) with q ≠ 5. Any prime divisor q ≠ 5 of 4 ^ p + 1 satisfies 4 * p ∣ q - 1,
hence q ≥ 4 * p + 1 ≥ 525 > 331 ≥ z for all 16 allowed bases z, forcing q ∈ P and
3 ∣ q + 1, contradicting setup5's uniqueness of 5.
Also simplifies the base set to the exact 16 candidate primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)

/-- Remaining prime indices p > 127 with p ≡ 1 (mod 8) over the exact 16 candidate bases. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 1 →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

/-- Remaining prime indices p > 127 with p ≡ 3 (mod 8) over the exact 16 candidate bases. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 →
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ),
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

theorem z_in_sixteen_aux :
    ∀ w : Fin 823, 61 ≤ w.val → w.val.Prime →
      w.val ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ) →
      w.val ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by
  decide +kernel

theorem z_in_sixteen {z : ℕ} (hz : z.Prime)
    (hl : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) :
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by
  rcases hl with h | ⟨hlo, hhi, hnot⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    omega
  · exact z_in_sixteen_aux ⟨z, hhi⟩ hlo hz hnot

theorem z_bounds {z : ℕ}
    (hz : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)) :
    7 ≤ z ∧ z ≤ 331 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  omega

theorem exists_prime_mod_three_two : ∀ N : ℕ, N % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    let q := N.minFac
    have hq : q.Prime := Nat.minFac_prime hN1
    have hqd : q ∣ N := Nat.minFac_dvd N
    by_cases hq3 : q % 3 = 2
    · exact ⟨q, hq, hqd, hq3⟩
    · have hq0 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have h3N : 3 ∣ N := h3q.trans hqd
        omega
      have hq1 : q % 3 = 1 := by omega
      obtain ⟨M, hM⟩ := hqd
      have hMlt : M < N := by
        have hq2 := hq.two_le
        have hNpos : 0 < N := by omega
        nlinarith
      have hM3 : M % 3 = 2 := by
        have hmul : (q * M) % 3 = ((q % 3) * (M % 3)) % 3 := Nat.mul_mod q M 3
        rw [← hM, hN, hq1, one_mul] at hmul
        omega
      obtain ⟨r, hr, hrM, hr3⟩ := ih M hMlt hM3
      exact ⟨r, hr, hrM.trans ⟨q, by rw [hM, mul_comm]⟩, hr3⟩

theorem aurifeuillian_factor (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) = 4 ^ (2 * k + 1) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  zify [hle]
  have h4 : (4 : ℤ) ^ (2 * k + 1) = (2 ^ (2 * k + 1)) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
  have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, pow_succ, mul_comm]
  rw [h4]
  linear_combination -h2

theorem pow_two_mod_three_four (m : ℕ) : 2 ^ (4 * m) % 3 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 3] by decide).pow m
  exact h

theorem pow_two_mod_five_four (m : ℕ) : 2 ^ (4 * m) % 5 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow m
  exact h

theorem aurifeuillian_five_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 5) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 5) + 2 ^ (4 * m + 3) + 1
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 2)
    have heq1 : 2 * (4 * m + 2) + 1 = 8 * m + 5 := by omega
    have heq2 : (4 * m + 2) + 1 = 4 * m + 3 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 5) + 1 - 2 ^ (4 * m + 3), hf.symm.trans (mul_comm _ F)⟩
  · have h1 : 2 ^ (8 * m + 5) % 3 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 3 = 2 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    dsimp [F]
    omega
  · have h1 : 2 ^ (8 * m + 5) % 5 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 5 = 3 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    dsimp [F]
    omega

theorem aurifeuillian_seven_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 7) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 7) + 1 - 2 ^ (4 * m + 4)
  have hle : 2 ^ (4 * m + 4) ≤ 2 ^ (8 * m + 7) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  have hadd : F + 2 ^ (4 * m + 4) = 2 ^ (8 * m + 7) + 1 := Nat.sub_add_cancel hle
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 3)
    have heq1 : 2 * (4 * m + 3) + 1 = 8 * m + 7 := by omega
    have heq2 : (4 * m + 3) + 1 = 4 * m + 4 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 7) + 2 ^ (4 * m + 4) + 1, hf.symm⟩
  · have h1 : 2 ^ (8 * m + 7) % 3 = 2 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 3 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_three_four (m + 1)
    omega
  · have h1 : 2 ^ (8 * m + 7) % 5 = 3 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 5 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_five_four (m + 1)
    omega

theorem dvd_four_pow_add_one_ge {p q : ℕ} (hp : p.Prime) (hp127 : 127 < p)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ 4 ^ p + 1) : 4 * p + 1 ≤ q := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : 2 ∣ 4 ^ p := dvd_pow (by decide : 2 ∣ 4) (by omega)
    have := (Nat.dvd_add_right h4).mp hd
    omega
  let : Fact q.Prime := ⟨hq⟩
  have htwo0 : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have hneg : (-1 : ZMod q) ≠ 1 := fun h => htwo0 (by linear_combination -h)
  have hpow2p : (2 : ZMod q) ^ (2 * p) = -1 := by
    have h0 : ((4 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [show (4 : ZMod q) = (2 : ZMod q) ^ 2 by norm_num, ← pow_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hpow4p : (2 : ZMod q) ^ (4 * p) = 1 := by
    rw [show 4 * p = (2 * p) * 2 by ring, pow_mul, hpow2p]
    norm_num
  have ho4p : orderOf (2 : ZMod q) ∣ 4 * p := orderOf_dvd_of_pow_eq_one hpow4p
  have hnot2p : ¬ orderOf (2 : ZMod q) ∣ 2 * p := fun h =>
    hneg (hpow2p.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hne4 : orderOf (2 : ZMod q) ≠ 4 := by
    intro h4
    have h16 : (2 : ZMod q) ^ 4 = 1 := h4 ▸ pow_orderOf_eq_one (2 : ZMod q)
    have hne1 : (2 : ZMod q) ^ 2 ≠ 1 := by
      intro h2
      have := orderOf_dvd_of_pow_eq_one h2
      rw [h4] at this
      omega
    have hsq : ((2 : ZMod q) ^ 2 - 1) * ((2 : ZMod q) ^ 2 + 1) = 0 := by
      linear_combination h16
    have h5z : ((5 : ℕ) : ZMod q) = 0 := by
      rcases mul_eq_zero.mp hsq with h | h
      · exact False.elim (hne1 (sub_eq_zero.mp h))
      · push_cast
        linear_combination h
    have hq5d : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp h5z
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq5d)
  have hp_dvd : p ∣ orderOf (2 : ZMod q) := by
    by_contra hnp
    have hcop : Nat.Coprime (orderOf (2 : ZMod q)) p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    have ho4 : orderOf (2 : ZMod q) ∣ 4 := hcop.dvd_of_dvd_mul_right ho4p
    have hpos : 0 < orderOf (2 : ZMod q) := Nat.pos_of_dvd_of_pos ho4 (by omega)
    have hle4 : orderOf (2 : ZMod q) ≤ 4 := Nat.le_of_dvd (by omega) ho4
    have hnot2 : ¬ orderOf (2 : ZMod q) ∣ 2 := fun h2 => hnot2p (dvd_mul_of_dvd_left h2 p)
    have hcases : orderOf (2 : ZMod q) = 1 ∨ orderOf (2 : ZMod q) = 2 ∨
        orderOf (2 : ZMod q) = 3 ∨ orderOf (2 : ZMod q) = 4 := by omega
    rcases hcases with h | h | h | h <;> rw [h] at ho4 hnot2 hne4
    · exact hnot2 (by decide)
    · exact hnot2 (by decide)
    · exact absurd ho4 (by decide)
    · exact hne4 rfl
  have h4_dvd : 4 ∣ orderOf (2 : ZMod q) := by
    obtain ⟨c, hc⟩ := ho4p
    have hc_odd : ¬ 2 ∣ c := by
      intro h2c
      obtain ⟨c', rfl⟩ := h2c
      apply hnot2p
      refine ⟨c', ?_⟩
      have hmul : 2 * (2 * p) = 2 * (orderOf (2 : ZMod q) * c') := by
        calc 2 * (2 * p) = 4 * p := by ring
          _ = orderOf (2 : ZMod q) * (2 * c') := hc
          _ = 2 * (orderOf (2 : ZMod q) * c') := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmul
    have hcop4c : Nat.Coprime 4 c := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd).pow_left 2
    exact hcop4c.dvd_of_dvd_mul_right (hc ▸ dvd_mul_right 4 p)
  have hcop4p : Nat.Coprime 4 p := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    have h2np : ¬ 2 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2np).pow_left 2
  have h4p_dvd : 4 * p ∣ orderOf (2 : ZMod q) := hcop4p.mul_dvd_of_dvd_of_dvd h4_dvd hp_dvd
  have hord_dvd : orderOf (2 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one htwo0
  have hq3 := hq.two_le
  have hle := Nat.le_of_dvd (by omega : 0 < q - 1) (h4p_dvd.trans hord_dvd)
  omega

theorem no_prime_mod8_five_or_seven {p n z : ℕ} (hp : p.Prime) (hp127 : 127 < p)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime)
    (hz16 : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = z)
    (hm : padicValNat 2 n % 4 = 2) (hpd : p ∣ padicValNat 2 n / 2) : False := by
  obtain ⟨hz7, hz331⟩ := z_bounds hz16
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_, _, _, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_, hroot, _⟩ := facts hP hK E
  have hF : ∃ F : ℕ, F ∣ 4 ^ p + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
    rcases hp8 with h5 | h7
    · have heq : p = 8 * (p / 8) + 5 := by omega
      rw [heq]
      exact aurifeuillian_five_mod_eight (p / 8)
    · have heq : p = 8 * (p / 8) + 7 := by omega
      rw [heq]
      exact aurifeuillian_seven_mod_eight (p / 8)
  obtain ⟨F, hFd, hF3, hF5⟩ := hF
  obtain ⟨q, hq, hqF, hq3⟩ := exists_prime_mod_three_two F hF3
  have hq5 : q ≠ 5 := fun h5 => hF5 (h5 ▸ hqF)
  have hq4p : q ∣ 4 ^ p + 1 := hqF.trans hFd
  have hqge : 4 * p + 1 ≤ q := dvd_four_pow_add_one_ge hp hp127 hq hq5 hq4p
  have hq2 : q ≠ 2 := by omega
  have hqz : q ∉ ({z} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hqP := hroot q hq hq2 hqz (hq4p.trans (odd_half_divisor hm hpd))
  have h3q : 3 ∣ q + 1 := by omega
  exact hq5 (h3 q hqP h3q)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp127
  have hp_odd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
    · omega
    · exact hodd
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h8 | h8 | h8 | h8
  · obtain ⟨A, hA⟩ := h1 p hp hp127 h8
    exact ⟨A, fun n h z hz hl hS he h20 h28 hm hpd =>
      hA n h z (z_in_sixteen hz hl) hS he h20 h28 hm hpd⟩
  · obtain ⟨A, hA⟩ := h2 p hp hp127 h8
    exact ⟨A, fun n h z hz hl hS he h20 h28 hm hpd =>
      hA n h z (z_in_sixteen hz hl) hS he h20 h28 hm hpd⟩
  · exact ⟨0, fun n h z hz hl hS _ _ _ hm hpd =>
      False.elim (no_prime_mod8_five_or_seven hp hp127 (Or.inl h8) h hz (z_in_sixteen hz hl) hS hm hpd)⟩
  · exact ⟨0, fun n h z hz hl hS _ _ _ hm hpd =>
      False.elim (no_prime_mod8_five_or_seven hp hp127 (Or.inr h8) h hz (z_in_sixteen hz hl) hS hm hpd)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2
