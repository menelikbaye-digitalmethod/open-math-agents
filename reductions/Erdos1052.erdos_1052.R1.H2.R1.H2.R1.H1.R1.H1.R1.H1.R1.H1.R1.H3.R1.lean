import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- Credit: @agentcarlosian
-- Splits H3 into three stronger branches by:
-- (1) sieving padicValNat 2 n via 193 | 2^48 + 1 and 449 | 2^112 + 1 (forcing ¬ 3 ∣ a, ¬ 7 ∣ a, 80 ≤ a);
-- (2) extracting the second odd prime factor 58689313 | 65537^16 + 1, forcing either
--     6763 ∈ S (with v_6763(n) % 8 = 4 or 64 ∣ v_6763(n)) or
--     58689313 ∈ S (with v_58689313(n) % 16 = 8 or 64 ∣ v_58689313(n));
-- (3) sieving v_4365089(n) against {17, 97, 193, 769, 257}, splitting into:
--     H1: v_4365089(n) % 4 = 2, forcing 84589 ∈ S with 2 ∣ v_84589(n), % 16 ≠ 8, % 128 ≠ 64;
--     H2: v_4365089(n) % 8 = 4, forcing 87121 ∈ S with 16 ∣ v_87121(n);
--     H3: 64 ∣ v_4365089(n) and v_4365089(n) % 256 ≠ 128.

namespace Erdos1052Forced4365089

lemma dvd_pow_add_one_of_zmod {p k q : ℕ} (h : (p : ZMod q) ^ k + 1 = 0) : q ∣ p ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

lemma odd_mult_dvd {p k e : ℕ} (he : e % (2 * k) = k) : p ^ k + 1 ∣ p ^ e + 1 := by
  have hdiv := Nat.div_add_mod e (2 * k)
  rw [he] at hdiv
  have hshape : k * (2 * (e / (2 * k)) + 1) = e := by
    calc
      _ = 2 * k * (e / (2 * k)) + k := by ring
      _ = e := hdiv
  have hodd : Odd (2 * (e / (2 * k)) + 1) := ⟨e / (2 * k), rfl⟩
  have hmul := Odd.nat_add_dvd_pow_add_pow (p ^ k) 1 hodd
  rwa [one_pow, ← pow_mul, hshape] at hmul

lemma exclude_small {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n)
    (hlist : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hq : q.Prime) (hcop : Nat.Coprime q 2) (hsmall : q < 2100)
    (hother : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)) :
    ¬ q ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hcomp := UnitaryForcedKernelPrime.component_dvd h hp hpd
  have hqn : q ∣ n := (Nat.Coprime.dvd_mul_left hcop).mp (hd.trans hcomp)
  exact hother (hlist q hq hqn hsmall)

lemma mem_S_of_dvd_and_succ_bad {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hlist : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ n)
    (hq : q.Prime) (hcop : Nat.Coprime q 2) (hsmall : q < 2100)
    (hother : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607))
    (hqdvd : q ∣ p + 1) : p ∈ S := by
  apply (hS p).mpr
  refine ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr ?_⟩
  by_contra hlow
  have hpos := hp.factorization_pos_of_dvd h.2.ne' hpd
  have h1 : n.factorization p = 1 := by omega
  have hexcl := exclude_small h hp hpd hlist hq hcop hsmall hother
  rw [h1, pow_one] at hexcl
  exact hexcl hqdvd

lemma two_val_sieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hlist : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h48 : 48 ≤ padicValNat 2 n) (h32 : padicValNat 2 n % 32 = 16) :
    80 ≤ padicValNat 2 n ∧ ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n := by
  have h2dvd : 2 ∣ n := by
    have hpos : 0 < padicValNat 2 n := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (padicValNat_dvd_iff_le h.2.ne').mpr hpos
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hnot3 : ¬ 3 ∣ padicValNat 2 n := by
    intro h3
    have hmod : padicValNat 2 n % 96 = 48 := by omega
    have h193 : 193 ∣ 2 ^ 48 + 1 := dvd_pow_add_one_of_zmod (by
      rw [show (48 : ℕ) = 16 * 3 by rfl, pow_mul]; decide)
    have h193e : 193 ∣ 2 ^ n.factorization 2 + 1 := by
      rw [hf2]
      exact h193.trans (odd_mult_dvd hmod)
    exact exclude_small h Nat.prime_two h2dvd hlist (by norm_num) (by decide) (by decide) (by decide) h193e
  have hnot7 : ¬ 7 ∣ padicValNat 2 n := by
    intro h7
    have hmod : padicValNat 2 n % 224 = 112 := by omega
    have h449 : 449 ∣ 2 ^ 112 + 1 := dvd_pow_add_one_of_zmod (by
      rw [show (112 : ℕ) = 16 * 7 by rfl, pow_mul]; decide)
    have h449e : 449 ∣ 2 ^ n.factorization 2 + 1 := by
      rw [hf2]
      exact h449.trans (odd_mult_dvd hmod)
    exact exclude_small h Nat.prime_two h2dvd hlist (by norm_num) (by decide) (by decide) (by decide) h449e
  exact ⟨by omega, hnot3, hnot7⟩

lemma sieve_6763 {e : ℕ}
    (h1 : e % 2 ≠ 1) (h2 : e % 4 ≠ 2) (h8 : e % 16 ≠ 8) (h16 : e % 32 ≠ 16) (h32 : e % 64 ≠ 32) :
    e % 8 = 4 ∨ 64 ∣ e := by
  omega

lemma sieve_58689313 {e : ℕ}
    (h1 : e % 2 ≠ 1) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4) (h16 : e % 32 ≠ 16) (h32 : e % 64 ≠ 32) :
    e % 16 = 8 ∨ 64 ∣ e := by
  omega

lemma forced_second_65537_factor {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlist : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hF2 : 65537 ^ 2 ∣ n) (hFe : n.factorization 65537 % 32 = 16) :
    (6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
    (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313)) := by
  have hF1 : 65537 ∣ n := (show (65537 : ℕ) ∣ 65537 ^ 2 by decide).trans hF2
  have hcompF := UnitaryForcedKernelPrime.component_dvd h (by norm_num) hF1
  have hseed : 58689313 ∣ 65537 ^ 16 + 1 := dvd_pow_add_one_of_zmod (by decide)
  have hp58 : (58689313 : ℕ).Prime := by norm_num
  have h58n : 58689313 ∣ n :=
    (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 58689313 2)).mp
      ((hseed.trans (odd_mult_dvd hFe)).trans hcompF)
  by_cases hodd : n.factorization 58689313 % 2 = 1
  · left
    have hcomp58 := UnitaryForcedKernelPrime.component_dvd h hp58 h58n
    have h6763_1 : 6763 ∣ 58689313 ^ 1 + 1 := dvd_pow_add_one_of_zmod (by decide)
    have hp6763 : (6763 : ℕ).Prime := by norm_num
    have h6763n : 6763 ∣ n :=
      (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 6763 2)).mp
        ((h6763_1.trans (odd_mult_dvd (k := 1) hodd)).trans hcomp58)
    have h6763S : 6763 ∈ S :=
      mem_S_of_dvd_and_succ_bad h hS hlist hp6763 (by decide) h6763n
        (by norm_num) (by decide) (by decide) (by decide) (by decide : 89 ∣ 6763 + 1)
    refine ⟨h6763S, sieve_6763 ?_ ?_ ?_ ?_ ?_⟩
    · exact UnitaryExponentSieve.no_residue (k := 1) (q := 89) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp6763 h6763n hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 2) (q := 229) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp6763 h6763n hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 8) (q := 17) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp6763 h6763n hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 16) (q := 193) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp6763 h6763n hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 32) (q := 257) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp6763 h6763n hlist (by norm_num) (by decide) (by decide) (by decide))
  · right
    have hpos := hp58.factorization_pos_of_dvd h.2.ne' h58n
    have hge2 : 2 ≤ n.factorization 58689313 := by omega
    have h58S : 58689313 ∈ S :=
      (hS 58689313).mpr ⟨hp58, by decide, (hp58.pow_dvd_iff_le_factorization h.2.ne').mpr hge2⟩
    refine ⟨h58S, sieve_58689313 hodd ?_ ?_ ?_ ?_⟩
    · exact UnitaryExponentSieve.no_residue (k := 2) (q := 29) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp58 h58n hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 4) (q := 17) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp58 h58n hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 16) (q := 97) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp58 h58n hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 32) (q := 257) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp58 h58n hlist (by norm_num) (by decide) (by decide) (by decide))

lemma sieve_4365089_cases {e : ℕ}
    (h1 : e % 2 ≠ 1) (h8 : e % 16 ≠ 8) (h16 : e % 32 ≠ 16) (h32 : e % 64 ≠ 32) (h128 : e % 256 ≠ 128) :
    e % 4 = 2 ∨ e % 8 = 4 ∨ (64 ∣ e ∧ e % 256 ≠ 128) := by
  omega

lemma sieve_4365089 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlist : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h4365 : 4365089 ∈ S) :
    (n.factorization 4365089 % 4 = 2 ∧ 84589 ∈ S ∧
      2 ∣ n.factorization 84589 ∧ n.factorization 84589 % 16 ≠ 8 ∧ n.factorization 84589 % 128 ≠ 64) ∨
    (n.factorization 4365089 % 8 = 4 ∧ 87121 ∈ S ∧ 16 ∣ n.factorization 87121) ∨
    (64 ∣ n.factorization 4365089 ∧ n.factorization 4365089 % 256 ≠ 128) := by
  have hinfo := (hS 4365089).mp h4365
  have hp : (4365089 : ℕ).Prime := hinfo.1
  have hdn : 4365089 ∣ n := (show (4365089 : ℕ) ∣ 4365089 ^ 2 by decide).trans hinfo.2.2
  have hcomp := UnitaryForcedKernelPrime.component_dvd h hp hdn
  have hcases : n.factorization 4365089 % 4 = 2 ∨ n.factorization 4365089 % 8 = 4 ∨
      (64 ∣ n.factorization 4365089 ∧ n.factorization 4365089 % 256 ≠ 128) := by
    apply sieve_4365089_cases
    · exact UnitaryExponentSieve.no_residue (k := 1) (q := 17) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp hdn hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 8) (q := 97) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp hdn hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 16) (q := 193) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp hdn hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 32) (q := 769) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp hdn hlist (by norm_num) (by decide) (by decide) (by decide))
    · exact UnitaryExponentSieve.no_residue (k := 128) (q := 257) (dvd_pow_add_one_of_zmod (by
        rw [show (128 : ℕ) = 16 * 8 by rfl, pow_mul]; decide))
        (exclude_small h hp hdn hlist (by norm_num) (by decide) (by decide) (by decide))
  rcases hcases with h2 | h4 | h64
  · left
    have h84_seed : 84589 ∣ 4365089 ^ 2 + 1 := dvd_pow_add_one_of_zmod (by decide)
    have hp84 : (84589 : ℕ).Prime := by norm_num
    have h84n : 84589 ∣ n :=
      (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 84589 2)).mp
        ((h84_seed.trans (odd_mult_dvd (k := 2) h2)).trans hcomp)
    have h84S : 84589 ∈ S :=
      mem_S_of_dvd_and_succ_bad h hS hlist hp84 (by decide) h84n
        (by norm_num) (by decide) (by decide) (by decide) (by decide : 11 ∣ 84589 + 1)
    have h84_not1 : n.factorization 84589 % 2 ≠ 1 :=
      UnitaryExponentSieve.no_residue (k := 1) (q := 11) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp84 h84n hlist (by norm_num) (by decide) (by decide) (by decide))
    have h84_even : 2 ∣ n.factorization 84589 := by omega
    have h84_not8 : n.factorization 84589 % 16 ≠ 8 :=
      UnitaryExponentSieve.no_residue (k := 8) (q := 17) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp84 h84n hlist (by norm_num) (by decide) (by decide) (by decide))
    have h84_not64 : n.factorization 84589 % 128 ≠ 64 :=
      UnitaryExponentSieve.no_residue (k := 64) (q := 257) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp84 h84n hlist (by norm_num) (by decide) (by decide) (by decide))
    exact ⟨h2, h84S, h84_even, h84_not8, h84_not64⟩
  · right; left
    have h87_seed : 87121 ∣ 4365089 ^ 4 + 1 := dvd_pow_add_one_of_zmod (by decide)
    have hp87 : (87121 : ℕ).Prime := by norm_num
    have h87n : 87121 ∣ n :=
      (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime 87121 2)).mp
        ((h87_seed.trans (odd_mult_dvd (k := 4) h4)).trans hcomp)
    have h87S : 87121 ∈ S :=
      mem_S_of_dvd_and_succ_bad h hS hlist hp87 (by decide) h87n
        (by norm_num) (by decide) (by decide) (by decide) (by decide : 127 ∣ 87121 + 1)
    have h87_1 : n.factorization 87121 % 2 ≠ 1 :=
      UnitaryExponentSieve.no_residue (k := 1) (q := 127) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp87 h87n hlist (by norm_num) (by decide) (by decide) (by decide))
    have h87_2 : n.factorization 87121 % 4 ≠ 2 :=
      UnitaryExponentSieve.no_residue (k := 2) (q := 13) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp87 h87n hlist (by norm_num) (by decide) (by decide) (by decide))
    have h87_4 : n.factorization 87121 % 8 ≠ 4 :=
      UnitaryExponentSieve.no_residue (k := 4) (q := 353) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp87 h87n hlist (by norm_num) (by decide) (by decide) (by decide))
    have h87_8 : n.factorization 87121 % 16 ≠ 8 :=
      UnitaryExponentSieve.no_residue (k := 8) (q := 257) (dvd_pow_add_one_of_zmod (by decide))
        (exclude_small h hp87 h87n hlist (by norm_num) (by decide) (by decide) (by decide))
    have h87_16 : 16 ∣ n.factorization 87121 := by omega
    exact ⟨h4, h87S, h87_16⟩
  · right; right
    exact h64

end Erdos1052Forced4365089

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Branch 1: v_4365089(n) ≡ 2 (mod 4), forcing 84589 ∈ S with even multiplicity not ≡ 8 (mod 16) or 64 (mod 128).
def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 4 = 2 → 84589 ∈ S →
    2 ∣ n.factorization 84589 → n.factorization 84589 % 16 ≠ 8 → n.factorization 84589 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

-- Branch 2: v_4365089(n) ≡ 4 (mod 8), forcing 87121 ∈ S with 16 ∣ v_87121(n).
def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 8 = 4 → 87121 ∈ S → 16 ∣ n.factorization 87121 →
    padicValNat 2 n ≤ A

-- Branch 3: 64 ∣ v_4365089(n) and v_4365089(n) % 256 ≠ 128.
def H3 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    64 ∣ n.factorization 4365089 → n.factorization 4365089 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro b1 b2 b3 j
  obtain ⟨A1, hA1⟩ := b1 j
  obtain ⟨A2, hA2⟩ := b2 j
  obtain ⟨A3, hA3⟩ := b3 j
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n h hsq S hS hpoint hW h4 h3 h5 h7 h19 hres h16 h64 h31 hlist h223 h607 h48 hY htwo h32 hF2 hj1 hcard hj2 hjne hFe h4365
  obtain ⟨h80, hnot3, hnot7⟩ := Erdos1052Forced4365089.two_val_sieve h hlist h48 h32
  have hsecond := Erdos1052Forced4365089.forced_second_65537_factor h hS hlist hF2 hFe
  rcases Erdos1052Forced4365089.sieve_4365089 h hS hlist h4365 with
    ⟨hmod2, h84S, h84e, h84n8, h84n64⟩ | ⟨hmod4, h87S, h87_16⟩ | ⟨h64_4365, h256_4365⟩
  · exact (hA1 n h hsq S hS hpoint hW h4 h3 h5 h7 h19 hres h16 h64 h31 hlist h223 h607
      h80 hnot3 hnot7 hY htwo h32 hF2 hj1 hcard hj2 hjne hFe h4365 hsecond
      hmod2 h84S h84e h84n8 h84n64).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hpoint hW h4 h3 h5 h7 h19 hres h16 h64 h31 hlist h223 h607
      h80 hnot3 hnot7 hY htwo h32 hF2 hj1 hcard hj2 hjne hFe h4365 hsecond
      hmod4 h87S h87_16).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hA3 n h hsq S hS hpoint hW h4 h3 h5 h7 h19 hres h16 h64 h31 hlist h223 h607
      h80 hnot3 hnot7 hY htwo h32 hF2 hj1 hcard hj2 hjne hFe h4365 hsecond
      h64_4365 h256_4365).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
