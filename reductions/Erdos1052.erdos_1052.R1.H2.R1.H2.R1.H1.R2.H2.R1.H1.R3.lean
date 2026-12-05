import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
For the mod-32 residue 16 branch, restrict the exponents of both 2 and
65537. The order of 65537 at small primes gives the possible dyadic
orders of its exponent. When the exponent is 16 modulo 32, 4365089 must join the
repeated core, which excludes another class of binary exponents.

The Fermat-layer certificates for 65537 build on PR #75227. The new
odd-divisor exclusions use the hypotheses of PR #53154.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem unique_factor_of_simple_prime)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 7 ∣ padicValNat 2 n → ¬ 43 ∣ padicValNat 2 n →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ¬ 13 ∣ n.factorization 65537 → ¬ 29 ∣ n.factorization 65537 →
    ¬ 53 ∣ n.factorization 65537 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 → 65537 ∈ S → 65537 ^ 2 ∣ n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ 55 ≤ q ∧ q % 42 = 13 ∧ 7 ∣ 1 + q ∧
      ∀ r ∈ n.primeFactors.erase q, ¬ 7 ∣ 1 + r ^ n.factorization r) →
    (∃ p ∈ n.primeFactors, p ∉ S ∧ n.factorization p = 1 ∧ 37 ≤ p ∧ p % 114 = 37 ∧ 19 ∣ 1 + p ∧
      ∀ r ∈ n.primeFactors.erase p, ¬ 19 ∣ 1 + r ^ n.factorization r) →
    ¬ 7 ∣ padicValNat 2 n → 128 ∣ n.factorization 65537 → padicValNat 2 n ≤ A

lemma odd_multiple_dvd {q b d e : ℕ} (hd : q ∣ 1 + b ^ d)
    (he : e % (2 * d) = d) : q ∣ 1 + b ^ e := by
  have decomp : e = d * (2 * (e / (2 * d)) + 1) := by
    calc
      e = 2 * d * (e / (2 * d)) + e % (2 * d) := (Nat.div_add_mod e _).symm
      _ = _ := by rw [he]; ring
  have odd : Odd (2 * (e / (2 * d)) + 1) := ⟨e / (2 * d), rfl⟩
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 odd
  rw [one_pow, ← pow_mul, ← decomp] at h
  have hbase : q ∣ b ^ d + 1 := by simpa only [Nat.add_comm] using hd
  exact hbase.trans (by simpa only [Nat.add_comm] using h)

lemma weight_le {S : Finset ℕ}
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {p : ℕ} (hp : p ∈ S) :
    (p : ℚ) + 1 ≤ (2101 / 2097 : ℚ) * ((p : ℚ) - 2 - (S.card : ℚ)) := by
  let w (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))
  have hq (q : ℕ) (hqS : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by
    exact_mod_cast hsize q hqS
  have hw (q : ℕ) (hqS : q ∈ S) : 1 ≤ w q := by
    have h := hq q hqS
    dsimp [w]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hle := Finset.prod_le_prod_of_subset_of_one_le (f := w)
    (Finset.singleton_subset_iff.mpr hp)
    (fun q hqS => by
      rw [Finset.mem_singleton] at hqS
      subst q
      exact zero_le_one.trans (hw p hp))
    (fun q hqS _ => hw q hqS)
  rw [Finset.prod_singleton] at hle
  have hl : w p ≤ (2101 / 2097 : ℚ) := hle.trans hΛ
  have h := hq p hp
  exact (div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 2 - (S.card : ℚ))).mp hl

lemma core_lower {S : Finset ℕ}
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {p : ℕ} (hp : p ∈ S) : 2100 ≤ p := by
  have hw := weight_le hsize hΛ hp
  have hc : (1 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have h : (2100 : ℚ) ≤ (p : ℚ) := by linarith
  exact_mod_cast h

lemma shift_divisor {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : ¬ q ∣ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  rw [prod_eq_two_mul_up hn] at h
  exact (hq.dvd_mul.mp h).resolve_left hq2

lemma same_source {n c p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcf : n.factorization c = 1)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hdp : c ∣ 1 + p ^ n.factorization p) (hdr : c ∣ 1 + r ^ n.factorization r) : p = r := by
  obtain ⟨s, _, _, hs⟩ := unique_factor_of_simple_prime hn hc hc2 hcf
  have hps : p = s := by by_contra h; exact hs p (Finset.mem_erase.mpr ⟨h, hp⟩) hdp
  have hrs : r = s := by by_contra h; exact hs r (Finset.mem_erase.mpr ⟨h, hr⟩) hdr
  exact hps.trans hrs.symm

lemma core_of_mod_three {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1)
    (hq : q.Prime) (hd : q ∣ n) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq5 : q ≠ 5)
    (hm : q % 3 = 2) : q ∈ S := by
  by_contra h
  have hr := hres q (Nat.mem_primeFactors.mpr ⟨hq, hd, hn.2.ne'⟩) hq2 hq3 hq5 h
  omega

lemma shift_11 : (11 : ℕ) ∣ 1 + 65537 ^ 1 := by decide +kernel

lemma shift_5 : (5 : ℕ) ∣ 1 + 65537 ^ 2 := by decide +kernel

lemma shift_17 : (17 : ℕ) ∣ 1 + 65537 ^ 4 := by decide +kernel

lemma shift_257 : (257 : ℕ) ∣ 1 + 65537 ^ 8 := by decide +kernel

lemma shift_1409 : (1409 : ℕ) ∣ 1 + 65537 ^ 32 := by decide +kernel

lemma shift_641 : (641 : ℕ) ∣ 1 + 65537 ^ 64 := by decide +kernel

lemma shift_449 : (449 : ℕ) ∣ 1 + 2 ^ 112 := by decide +kernel

lemma shift_4365089 : (4365089 : ℕ) ∣ 1 + 65537 ^ 16 := by decide +kernel

lemma shift_2753 : (2753 : ℕ) ∣ 1 + 2 ^ 688 := by decide +kernel

lemma shift_1249 : (1249 : ℕ) ∣ 1 + 65537 ^ 208 := by decide +kernel

lemma shift_929 : (929 : ℕ) ∣ 1 + 65537 ^ 464 := by decide +kernel

lemma shift_1697 : (1697 : ℕ) ∣ 1 + 65537 ^ 848 := by decide +kernel

lemma binary_residue_7 {a : ℕ} (h : a % 32 = 16) (hd : 7 ∣ a) :
    a % (2 * 112) = 112 := by omega

lemma binary_residue_43 {a : ℕ} (h : a % 32 = 16) (hd : 43 ∣ a) :
    a % (2 * 688) = 688 := by omega

lemma repeated_residue_13 {e : ℕ} (h : e % 32 = 16) (hd : 13 ∣ e) :
    e % (2 * 208) = 208 := by omega

lemma repeated_residue_29 {e : ℕ} (h : e % 32 = 16) (hd : 29 ∣ e) :
    e % (2 * 464) = 464 := by omega

lemma repeated_residue_53 {e : ℕ} (h : e % 32 = 16) (hd : 53 ∣ e) :
    e % (2 * 848) = 848 := by omega

lemma split_residue {e : ℕ} (h1 : e % 2 ≠ 1) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4)
    (h8 : e % 16 ≠ 8) (h32 : e % 64 ≠ 32) (h64 : e % 128 ≠ 64) :
    e % 32 = 16 ∨ 128 ∣ e := by omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma exponent_sieve {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : padicValNat 2 n % 32 = 16) (hF : 65537 ∈ S)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) :
    ¬ 7 ∣ padicValNat 2 n ∧
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) ∧
    (n.factorization 65537 % 32 = 16 →
      4365089 ∈ S ∧ ¬ 43 ∣ padicValNat 2 n ∧
      ¬ 13 ∣ n.factorization 65537 ∧ ¬ 29 ∣ n.factorization 65537 ∧
      ¬ 53 ∣ n.factorization 65537) := by
  have hge {p : ℕ} (hp : p < 2100) : p ∉ S := fun h => (Nat.not_lt_of_ge (core_lower hsize hΛ h)) hp
  have f5 := factorization_eq_one_of_notMem hn.2 hS (by decide : Nat.Prime 5) (by decide) h5 (hge (by decide))
  have f19 := factorization_eq_one_of_notMem hn.2 hS (by decide : Nat.Prime 19) (by decide) h19 (hge (by decide))
  have hm19 : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19, hn.2.ne'⟩
  have hF' := (hS 65537).mp hF
  have hmF : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hF'.1, (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hF'.2.2, hn.2.ne'⟩
  have h2f : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha2 : n.factorization 2 % 32 = 16 := by rw [h2f]; exact ha
  have hm2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h2f]
    omega
  have not_div {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
      (hq5 : q ≠ 5) (hm : q % 3 = 2) (hlt : q < 2100) : ¬ q ∣ n :=
    fun hd => hge hlt (core_of_mod_three hn hres hq hd hq2 hq3 hq5 hm)
  have five_shift : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [f19]; decide
  have no_extra_five {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 19) :
      ¬ 5 ∣ 1 + p ^ n.factorization p :=
    fun hd => hne (same_source hn (by decide) (by decide) f5 hp hm19 hd five_shift)
  have ban {q d : ℕ} (hq : q.Prime) (h2 : ¬ q ∣ 2)
      (hnq : ¬ q ∣ n) (hqpow : q ∣ 1 + 65537 ^ d) :
      n.factorization 65537 % (2 * d) ≠ d :=
    fun h => hnq (shift_divisor hn hmF hq h2 (odd_multiple_dvd hqpow h))
  have b1 : n.factorization 65537 % 2 ≠ 1 :=
    ban (q := 11) (d := 1) (by norm_num) (by decide)
      (not_div (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)) shift_11
  have b2 : n.factorization 65537 % 4 ≠ 2 :=
    fun h => no_extra_five hmF (by decide) (odd_multiple_dvd shift_5 h)
  have b4 : n.factorization 65537 % 8 ≠ 4 :=
    ban (q := 17) (d := 4) (by norm_num) (by decide)
      (not_div (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)) shift_17
  have b8 : n.factorization 65537 % 16 ≠ 8 :=
    ban (q := 257) (d := 8) (by norm_num) (by decide)
      (not_div (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)) shift_257
  have b32 : n.factorization 65537 % 64 ≠ 32 :=
    ban (q := 1409) (d := 32) (by norm_num) (by decide)
      (not_div (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)) shift_1409
  have b64 : n.factorization 65537 % 128 ≠ 64 :=
    ban (q := 641) (d := 64) (by norm_num) (by decide)
      (not_div (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)) shift_641
  refine ⟨?_, split_residue b1 b2 b4 b8 b32 b64, ?_⟩
  · intro h7
    have h449 : 449 ∣ 1 + 2 ^ n.factorization 2 :=
      odd_multiple_dvd shift_449 (binary_residue_7 ha2 h7)
    exact not_div (q := 449) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
      (shift_divisor hn hm2 (by norm_num) (by decide) h449)
  · intro he
    have primeQ : Nat.Prime 4365089 := by norm_num
    have hQn := shift_divisor hn hmF primeQ (by decide)
      (odd_multiple_dvd shift_4365089 he)
    have hQ := core_of_mod_three hn hres primeQ hQn (by decide) (by decide) (by decide) (by decide)
    refine ⟨hQ, ?_, ?_, ?_, ?_⟩
    · intro h43
      have hd : 2753 ∣ 1 + 2 ^ n.factorization 2 :=
        odd_multiple_dvd shift_2753 (binary_residue_43 ha2 h43)
      have hp := core_of_mod_three hn hres (by norm_num : Nat.Prime 2753)
        (shift_divisor hn hm2 (by norm_num) (by decide) hd) (by decide) (by decide) (by decide) (by decide)
      have sub : ({65537, 4365089, 2753} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hF
        · exact hQ
        · exact hp
      have card3 : 3 ≤ S.card :=
        (show 3 ≤ ({65537, 4365089, 2753} : Finset ℕ).card by decide).trans (Finset.card_le_card sub)
      have card3q : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast card3
      have hw := weight_le hsize hΛ hp
      norm_num at hw
      linarith
    · intro h13
      have h1249 : 1249 ∣ 1 + 65537 ^ n.factorization 65537 :=
        odd_multiple_dvd shift_1249 (repeated_residue_13 he h13)
      have hp : Nat.Prime 1249 := by norm_num
      have hd := shift_divisor hn hmF hp (by decide) h1249
      have hpF := factorization_eq_one_of_notMem hn.2 hS hp (by decide) hd (hge (by decide))
      exact no_extra_five (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩) (by decide)
        (by rw [hpF]; decide)
    · intro h29
      exact ban (q := 929) (d := 464) (by norm_num) (by decide)
        (not_div (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
        shift_929 (repeated_residue_29 he h29)
    · intro h53
      exact ban (q := 1697) (d := 848) (by norm_num) (by decide)
        (not_div (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
        shift_1697 (repeated_residue_53 he h53)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hnsq S hS hSz hΛ ha ha32 hF hF2 h3 h5 h7 h19 h13 hres hq hp
  obtain ⟨a7, eres, e16⟩ := exponent_sieve hn hS (fun z hz => (hSz z hz).2) hΛ ha32 hF h5 h19 hres
  rcases eres with he | he
  · obtain ⟨hqS, a43, e13, e29, e53⟩ := e16 he
    exact (hA n hn hnsq S hS hSz hΛ ha ha32 hF hF2 h3 h5 h7 h19 h13 hres hq hp
      a7 a43 he hqS e13 e29 e53).trans (le_max_left A B)
  · exact (hB n hn hnsq S hS hSz hΛ ha ha32 hF hF2 h3 h5 h7 h19 h13 hres hq hp
      a7 he).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R3
