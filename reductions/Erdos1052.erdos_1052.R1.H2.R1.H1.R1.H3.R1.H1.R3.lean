import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3 of step
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.
Credit: @DPS0340

Partitions the repeated-3 branch (3 ∈ S, at least two repeated odd primes, S not admissible)
by the 3-ledger of the balance equation ∏ (1 + p ^ e(p)) = 2 * n (requiring 9 ∣ ∏ (1 + p ^ e(p)))
together with unconditional forced prime factors of 1 + 3 ^ e(3) and source_of_repeated:
  * Unconditionally proves 2 ≤ e(3), source_of_repeated, and the forced prime divisor table
    for 3: e(3) % 4 = 2 → 5 ∣ n, e(3) % 8 = 4 → 41 ∣ n, e(3) % 16 = 8 → 17 ∣ n ∧ 193 ∣ n,
    e(3) % 6 = 3 → 7 ∣ n, e(3) % 10 = 5 → 61 ∣ n, e(3) % 14 = 7 → 547 ∣ n.
  * H1 (a % 6 = 3): 9 ∣ 2 ^ a + 1 supplies both factors of 3; adds a % 18 = 9 → 19 ∣ n ∧ 27 ∣ n
    and a % 30 = 15 → 11 ∣ n ∧ 331 ∣ n.
  * H2 (a % 2 = 1 ∧ a % 3 ≠ 0): 3 ‖ 2 ^ a + 1 supplies only one factor of 3, forcing at least
    one odd prime q ≡ 2 mod 3 with odd exponent, plus odd-prime-divisor witnesses of 2 ^ d + 1.
  * H3 (a even, single 9-source): an odd prime q ≡ 2 mod 3 with odd exponent satisfies
    q % 9 = 8 ∨ 3 ∣ e(q), plus a prime c ≡ 2 mod 3 dividing 2 ^ a + 1 and Fermat divisors.
  * H4 (a even, split 3-sources): two distinct odd primes q1 ≠ q2 ≡ 2 mod 3 with odd exponents
    not divisible by 3 and q1, q2 % 9 ≠ 8, plus a prime c ≡ 2 mod 3 dividing 2 ^ a + 1 and
    Fermat divisors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3

namespace Erdos1052H1R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect
  one_add_pow_dvd_of_odd_mul exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2
  dvd_of_dvd_two_mul dvd_two_mul_of_src pmod_two_even pmod_two_odd pmod_one)

-- Section 1. Modular arithmetic mod 3 and mod 9.

theorem pow_mod9_step {b : ℕ} (hb : b % 9 = 2 ∨ b % 9 = 5) :
    ∀ k : ℕ, b ^ (6 * k) % 9 = 1 := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 * k + 6 by ring, pow_add, Nat.mul_mod, ih]
    rcases hb with h | h <;> rw [Nat.pow_mod, h]

theorem pow_mod9_eight {b : ℕ} (h8 : b % 9 = 8) :
    ∀ k : ℕ, b ^ (2 * k + 1) % 9 = 8 := by
  intro k
  induction k with
  | zero => simpa using h8
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Nat.mul_mod, ih,
      Nat.pow_mod, h8]

theorem nine_dvd_one_add_pow_iff {b e : ℕ} (hb3 : b % 3 = 2) :
    9 ∣ 1 + b ^ e ↔ e % 2 = 1 ∧ (b % 9 = 8 ∨ 3 ∣ e) := by
  have hb9 : b % 9 = 2 ∨ b % 9 = 5 ∨ b % 9 = 8 := by omega
  constructor
  · intro h9
    have h3 : 3 ∣ 1 + b ^ e := dvd_trans (by decide : 3 ∣ 9) h9
    have hodd : e % 2 = 1 := by
      by_contra hne
      have hev : e % 2 = 0 := by omega
      have := pmod_two_even hb3 hev
      omega
    refine ⟨hodd, ?_⟩
    rcases hb9 with h2 | h5 | h8
    · right
      have hq : e = 6 * (e / 6) + e % 6 := (Nat.div_add_mod e 6).symm
      have hm6 : e % 6 = 1 ∨ e % 6 = 3 ∨ e % 6 = 5 := by omega
      have hpow : b ^ e % 9 = 2 ^ (e % 6) % 9 := by
        conv_lhs => rw [hq]
        rw [pow_add, Nat.mul_mod, pow_mod9_step (Or.inl h2), one_mul, Nat.mod_mod, Nat.pow_mod, h2]
      rcases hm6 with h1 | h3' | h5'
      · rw [h1] at hpow; omega
      · omega
      · rw [h5'] at hpow; omega
    · right
      have hq : e = 6 * (e / 6) + e % 6 := (Nat.div_add_mod e 6).symm
      have hm6 : e % 6 = 1 ∨ e % 6 = 3 ∨ e % 6 = 5 := by omega
      have hpow : b ^ e % 9 = 5 ^ (e % 6) % 9 := by
        conv_lhs => rw [hq]
        rw [pow_add, Nat.mul_mod, pow_mod9_step (Or.inr h5), one_mul, Nat.mod_mod, Nat.pow_mod, h5]
      rcases hm6 with h1 | h3' | h5'
      · rw [h1] at hpow; omega
      · omega
      · rw [h5'] at hpow; omega
    · exact Or.inl h8
  · rintro ⟨hodd, h8 | h3e⟩
    · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      have hpow := pow_mod9_eight h8 k
      omega
    · have hq : e = 6 * (e / 6) + 3 := by omega
      rcases hb9 with h2 | h5 | h8
      · have hpow : b ^ e % 9 = 8 := by
          conv_lhs => rw [hq]
          rw [pow_add, Nat.mul_mod, pow_mod9_step (Or.inl h2), one_mul, Nat.mod_mod,
            Nat.pow_mod, h2]
        omega
      · have hpow : b ^ e % 9 = 8 := by
          conv_lhs => rw [hq]
          rw [pow_add, Nat.mul_mod, pow_mod9_step (Or.inr h5), one_mul, Nat.mod_mod,
            Nat.pow_mod, h5]
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
        have hpow := pow_mod9_eight h8 k
        omega

theorem three_dvd_one_add_pow_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ e % 2 = 1 := by
  constructor
  · intro h3
    by_cases hp3 : p = 3
    · subst hp3
      have h3p : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
      have : 3 ∣ 1 := (Nat.dvd_add_right h3p).mp (by rw [add_comm]; exact h3)
      omega
    · have hne0 : p % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
      · have := pmod_one (e := e) h1; omega
      · refine ⟨h2, ?_⟩
        by_contra hne
        have := pmod_two_even (e := e) h2 (by omega)
        omega
  · rintro ⟨h2, ho⟩
    have := pmod_two_odd h2 ho
    omega

-- Section 2. Two-factor ledger for prime squares dividing a Finset product.

theorem sq_dvd_finset_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (hd : p ^ 2 ∣ ∏ x ∈ s, f x) :
    (∃ x ∈ s, p ^ 2 ∣ f x) ∨
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∣ f x ∧ p ∣ f y := by
  by_cases hs : ∃ x ∈ s, p ^ 2 ∣ f x
  · exact Or.inl hs
  right
  have h1 : p ∣ ∏ x ∈ s, f x := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  obtain ⟨x, hx, hxd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h1
  obtain ⟨j, hj⟩ := hxd
  have hnj : ¬ p ∣ j := fun h =>
    hs ⟨x, hx, by rw [hj, pow_two]; exact mul_dvd_mul_left p h⟩
  rw [← Finset.mul_prod_erase s f hx, hj, pow_two, mul_assoc] at hd
  have hrest := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
  obtain ⟨y, hy, hyd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    ((hp.dvd_mul.mp hrest).resolve_left hnj)
  exact ⟨x, hx, y, Finset.mem_of_mem_erase hy, (Finset.ne_of_mem_erase hy).symm, ⟨j, hj⟩, hyd⟩

-- Section 3. Forced divisors from 3^e(3) + 1, 2^a + 1, and source_of_repeated.

theorem factor_dvd_n {n p d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hdvd : q ∣ 1 + p ^ d) : q ∣ n := by
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  exact dvd_of_dvd_two_mul (cop2 hq hq2)
    (dvd_two_mul_of_src h hpf (hdvd.trans (one_add_pow_dvd_of_odd_mul hmod)))

theorem pow_dvd_n {n p d q k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hdvd : q ^ k ∣ 1 + p ^ d) : q ^ k ∣ n := by
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have hcop : Nat.Coprime (q ^ k) 2 := (cop2 hq hq2).pow_left k
  exact hcop.dvd_of_dvd_mul_left
    (dvd_two_mul_of_src h hpf (hdvd.trans (one_add_pow_dvd_of_odd_mul hmod)))

theorem three_forced_divisors {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∈ S) :
    2 ≤ n.factorization 3 ∧
    (n.factorization 3 % 4 = 2 → 5 ∣ n) ∧
    (n.factorization 3 % 8 = 4 → 41 ∣ n) ∧
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) ∧
    (n.factorization 3 % 6 = 3 → 7 ∣ n) ∧
    (n.factorization 3 % 10 = 5 → 61 ∣ n) ∧
    (n.factorization 3 % 14 = 7 → 547 ∣ n) := by
  have h3sq : 3 ^ 2 ∣ n := ((hS 3).mp h3S).2.2
  have h3n : 3 ∣ n := dvd_trans (dvd_pow_self 3 (by decide)) h3sq
  have hge2 : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp h3sq
  refine ⟨hge2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hm => factor_dvd_n (d := 2) h Nat.prime_three h3n (by norm_num) (by decide) hm (by norm_num)
  · exact fun hm => factor_dvd_n (d := 4) h Nat.prime_three h3n (by norm_num) (by decide) hm (by norm_num)
  · exact fun hm =>
      ⟨factor_dvd_n (d := 8) h Nat.prime_three h3n (by norm_num) (by decide) hm (by norm_num),
       factor_dvd_n (d := 8) h Nat.prime_three h3n (by norm_num) (by decide) hm (by norm_num)⟩
  · exact fun hm => factor_dvd_n (d := 3) h Nat.prime_three h3n (by norm_num) (by decide) hm (by norm_num)
  · exact fun hm => factor_dvd_n (d := 5) h Nat.prime_three h3n (by norm_num) (by decide) hm (by norm_num)
  · exact fun hm => factor_dvd_n (d := 7) h Nat.prime_three h3n (by norm_num) (by decide) hm (by norm_num)

theorem even_a_fermat_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (he : padicValNat 2 n % 2 = 0) :
    2 ≤ padicValNat 2 n ∧
    (∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1) ∧
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) ∧
    (padicValNat 2 n % 8 = 4 → 17 ∣ n) ∧
    (padicValNat 2 n % 16 = 8 → 257 ∣ n) ∧
    (padicValNat 2 n % 32 = 16 → 65537 ∣ n) := by
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect h
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, h.2.ne'⟩
  have ha1 : 1 ≤ padicValNat 2 n := by rw [← fact2_eq]; exact fact_pos h2pf
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have hf2 : n.factorization 2 = padicValNat 2 n := fact2_eq n
  have hex : ∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 := by
    have hm3 : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
      have := pmod_two_even (q := 2) (e := padicValNat 2 n) (by decide) he; omega
    obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 _ hm3
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2d : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp hcd
      omega
    have hcn : c ∣ n := dvd_of_dvd_two_mul (cop2 hcp hc2)
      (dvd_two_mul_of_src h h2pf (by rw [hf2, add_comm]; exact hcd))
    exact ⟨c, Nat.mem_primeFactors.mpr ⟨hcp, hcn, h.2.ne'⟩, hc2, hc3, hcd⟩
  refine ⟨ha2, hex, ?_, ?_, ?_, ?_⟩
  · exact fun hm => factor_dvd_n (d := 2) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
  · exact fun hm => factor_dvd_n (d := 4) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
  · exact fun hm => factor_dvd_n (d := 8) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
  · exact fun hm => factor_dvd_n (d := 16) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)

theorem odd_a_prime_div_witness {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ho : padicValNat 2 n % 2 = 1) :
    ∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 2 ^ d + 1 := by
  intro d hd hdm hd3
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect h
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, h.2.ne'⟩
  have hf2 : n.factorization 2 = padicValNat 2 n := fact2_eq n
  have hd2 : d ≠ 2 := by rintro rfl; omega
  have hdodd : d % 2 = 1 := Nat.odd_iff.mp (hd.eq_two_or_odd'.resolve_left hd2)
  obtain ⟨k, hk⟩ := hdm
  have hkodd : k % 2 = 1 := by
    have : Odd (d * k) := hk ▸ Nat.odd_iff.mpr ho
    exact Nat.odd_iff.mp (Nat.odd_mul.mp this).2
  have hmod : n.factorization 2 % (2 * d) = d := by
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have hd1 := hd.two_le
    rw [hf2, hk, show d * (2 * j + 1) = d + 2 * d * j by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨Q, hQ, hQm⟩ := exists_quot_mod (z := 2) (e := d) (Nat.odd_iff.mpr hdodd)
  have hQ3 : Q % 3 = 2 := by norm_num at hQm; omega
  obtain ⟨r, hrp, hrQ, hr3⟩ := exists_prime_mod3 Q hQ3
  have hrd : r ∣ 1 + 2 ^ d := by rw [hQ]; exact Dvd.dvd.mul_left hrQ _
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 hd.ne_zero
    have : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp (by rw [add_comm]; exact hrd)
    omega
  have hrn : r ∣ n := factor_dvd_n (d := d) h Nat.prime_two h2n hrp hr2 hmod hrd
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, hrn, h.2.ne'⟩, hr2, hr3, by rwa [add_comm] at hrd⟩

theorem source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz2 : z ≠ 2)
    (hzz : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf] at E
  by_cases hex : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q
  · exact Or.inr hex
  · left
    have hR : ¬ z ∣ ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) := by
      intro hd
      obtain ⟨q, hq, hzq⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
      have hq1 := Finset.mem_of_mem_erase hq
      by_cases hqz : q = z
      · subst hqz
        have he := fact_pos hq1
        have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
        have : q ∣ 1 := (Nat.dvd_add_right h1).mp (by rw [add_comm]; exact hzq)
        exact hz.one_lt.ne' (Nat.dvd_one.mp this)
      · exact hex ⟨q, hq1, Finset.ne_of_mem_erase hq, hqz, hzq⟩
    have hcop : Nat.Coprime (z ^ 2) (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hz).mpr hR)
    have hd : z ^ 2 ∣ (1 + 2 ^ n.factorization 2) *
        ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) := by
      rw [E]; exact Dvd.dvd.mul_left hzz 2
    have := hcop.dvd_of_dvd_mul_right hd
    rwa [add_comm, fact2_eq n] at this

end Erdos1052H1R2

-- H1: 3 in S, a = 3 mod 6 (9 | 2^a + 1), with forced divisors from e(3) and a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 2 ≤ n.factorization 3 →
    (n.factorization 3 % 4 = 2 → 5 ∣ n) → (n.factorization 3 % 8 = 4 → 41 ∣ n) →
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) →
    (n.factorization 3 % 6 = 3 → 7 ∣ n) → (n.factorization 3 % 10 = 5 → 61 ∣ n) →
    (n.factorization 3 % 14 = 7 → 547 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 6 = 3 → 9 ∣ 2 ^ padicValNat 2 n + 1 →
    (padicValNat 2 n % 18 = 9 → 19 ∣ n ∧ 27 ∣ n) →
    (padicValNat 2 n % 30 = 15 → 11 ∣ n ∧ 331 ∣ n) →
    padicValNat 2 n ≤ A

-- H2: 3 in S, a odd and not divisible by 3 (3 || 2^a + 1), forcing an odd-exponent prime q = 2 mod 3.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 2 ≤ n.factorization 3 →
    (n.factorization 3 % 4 = 2 → 5 ∣ n) → (n.factorization 3 % 8 = 4 → 41 ∣ n) →
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) →
    (n.factorization 3 % 6 = 3 → 7 ∣ n) → (n.factorization 3 % 10 = 5 → 61 ∣ n) →
    (n.factorization 3 % 14 = 7 → 547 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    padicValNat 2 n ≤ A

-- H3: 3 in S, a even, with a single odd prime q = 2 mod 3 supplying 9 | 1 + q^e(q).
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 2 ≤ n.factorization 3 →
    (n.factorization 3 % 4 = 2 → 5 ∣ n) → (n.factorization 3 % 8 = 4 → 41 ∣ n) →
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) →
    (n.factorization 3 % 6 = 3 → 7 ∣ n) → (n.factorization 3 % 10 = 5 → 61 ∣ n) →
    (n.factorization 3 % 14 = 7 → 547 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) → (padicValNat 2 n % 8 = 4 → 17 ∣ n) →
    (padicValNat 2 n % 16 = 8 → 257 ∣ n) → (padicValNat 2 n % 32 = 16 → 65537 ∣ n) →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧
      (q % 9 = 8 ∨ 3 ∣ n.factorization q)) →
    padicValNat 2 n ≤ A

-- H4: 3 in S, a even, with two distinct odd primes q1 != q2 = 2 mod 3 each supplying 3 || 1 + q^e(q).
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 2 ≤ n.factorization 3 →
    (n.factorization 3 % 4 = 2 → 5 ∣ n) → (n.factorization 3 % 8 = 4 → 41 ∣ n) →
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) →
    (n.factorization 3 % 6 = 3 → 7 ∣ n) → (n.factorization 3 % 10 = 5 → 61 ∣ n) →
    (n.factorization 3 % 14 = 7 → 547 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) → (padicValNat 2 n % 8 = 4 → 17 ∣ n) →
    (padicValNat 2 n % 16 = 8 → 257 ∣ n) → (padicValNat 2 n % 32 = 16 → 65537 ∣ n) →
    (∃ q1 ∈ n.primeFactors, ∃ q2 ∈ n.primeFactors, q1 ≠ q2 ∧ q1 ≠ 2 ∧ q2 ≠ 2 ∧
      q1 % 3 = 2 ∧ q2 % 3 = 2 ∧ n.factorization q1 % 2 = 1 ∧ n.factorization q2 % 2 = 1 ∧
      q1 % 9 ≠ 8 ∧ q2 % 9 ≠ 8 ∧ ¬ 3 ∣ n.factorization q1 ∧ ¬ 3 ∣ n.factorization q2) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h S hS hc hna h3S => ?_⟩
  obtain ⟨hge2, h3m4, h3m8, h3m16, h3m6, h3m10, h3m14⟩ :=
    Erdos1052H1R2.three_forced_divisors h hS h3S
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := fun z hzm => by
    obtain ⟨hzp, hz2, hzz⟩ := (hS z).mp hzm
    exact Erdos1052H1R2.source_of_repeated h hzp hz2 hzz
  have h2n : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, h.2.ne'⟩
  have hf2 : n.factorization 2 = padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n
  have h9prod : 3 ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h]
    exact Dvd.dvd.mul_left ((hS 3).mp h3S).2.2 2
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 n) with hev | hodd
  · obtain ⟨ha2, hex, hf5, hf17, hf257, hf65537⟩ := Erdos1052H1R2.even_a_fermat_divisors h hev
    have hnot3_2 : ¬ 3 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hf2]
      have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_even (q := 2) (by decide) hev
      omega
    have h9odd : 3 ^ 2 ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [← Finset.mul_prod_erase _ _ h2pf] at h9prod
      have hcop : Nat.Coprime (3 ^ 2) (1 + 2 ^ n.factorization 2) :=
        Nat.Coprime.pow_left 2 ((Nat.prime_three.coprime_iff_not_dvd).mpr hnot3_2)
      exact hcop.dvd_of_dvd_mul_left h9prod
    by_cases hsingle : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧
        (q % 9 = 8 ∨ 3 ∣ n.factorization q)
    · exact (h3 n h S hS hc hna h3S hge2 h3m4 h3m8 h3m16 h3m6 h3m10 h3m14 hsrc
        hev ha2 hex hf5 hf17 hf257 hf65537 hsingle).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hpair : ∃ q1 ∈ n.primeFactors, ∃ q2 ∈ n.primeFactors, q1 ≠ q2 ∧ q1 ≠ 2 ∧ q2 ≠ 2 ∧
          q1 % 3 = 2 ∧ q2 % 3 = 2 ∧ n.factorization q1 % 2 = 1 ∧ n.factorization q2 % 2 = 1 ∧
          q1 % 9 ≠ 8 ∧ q2 % 9 ≠ 8 ∧ ¬ 3 ∣ n.factorization q1 ∧ ¬ 3 ∣ n.factorization q2 := by
        rcases Erdos1052H1R2.sq_dvd_finset_prod Nat.prime_three _ _ h9odd with
          ⟨q, hqe, h9q⟩ | ⟨q1, hq1e, q2, hq2e, hne, h3q1, h3q2⟩
        · have hqpf := Finset.mem_of_mem_erase hqe
          have hq2ne := Finset.ne_of_mem_erase hqe
          have h3q : 3 ∣ 1 + q ^ n.factorization q := dvd_trans (by decide : 3 ∣ 3 ^ 2) h9q
          obtain ⟨hq3, hqo⟩ := (Erdos1052H1R2.three_dvd_one_add_pow_iff
            (Nat.prime_of_mem_primeFactors hqpf)
            (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hqpf)).mp h3q
          obtain ⟨_, h8or3⟩ := (Erdos1052H1R2.nine_dvd_one_add_pow_iff hq3).mp h9q
          exact absurd ⟨q, hqpf, hq2ne, hq3, hqo, h8or3⟩ hsingle
        · have hq1pf := Finset.mem_of_mem_erase hq1e
          have hq2pf := Finset.mem_of_mem_erase hq2e
          have hq1ne2 := Finset.ne_of_mem_erase hq1e
          have hq2ne2 := Finset.ne_of_mem_erase hq2e
          obtain ⟨hq13, hq1o⟩ := (Erdos1052H1R2.three_dvd_one_add_pow_iff
            (Nat.prime_of_mem_primeFactors hq1pf)
            (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hq1pf)).mp h3q1
          obtain ⟨hq23, hq2o⟩ := (Erdos1052H1R2.three_dvd_one_add_pow_iff
            (Nat.prime_of_mem_primeFactors hq2pf)
            (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hq2pf)).mp h3q2
          have hq1no : ¬ (q1 % 9 = 8 ∨ 3 ∣ n.factorization q1) := fun hx =>
            hsingle ⟨q1, hq1pf, hq1ne2, hq13, hq1o, hx⟩
          have hq2no : ¬ (q2 % 9 = 8 ∨ 3 ∣ n.factorization q2) := fun hx =>
            hsingle ⟨q2, hq2pf, hq2ne2, hq23, hq2o, hx⟩
          rw [not_or] at hq1no hq2no
          exact ⟨q1, hq1pf, q2, hq2pf, hne, hq1ne2, hq2ne2, hq13, hq23, hq1o, hq2o,
            hq1no.1, hq2no.1, hq1no.2, hq2no.2⟩
      exact (h4 n h S hS hc hna h3S hge2 h3m4 h3m8 h3m16 h3m6 h3m10 h3m14 hsrc
        hev ha2 hex hf5 hf17 hf257 hf65537 hpair).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · by_cases ha3 : padicValNat 2 n % 3 = 0
    · have ha6 : padicValNat 2 n % 6 = 3 := by omega
      have h9_2 : 9 ∣ 2 ^ padicValNat 2 n + 1 := by
        rw [add_comm]
        exact (Erdos1052H1R2.nine_dvd_one_add_pow_iff (b := 2) (by decide)).mpr
          ⟨hodd, Or.inr (by omega)⟩
      have h18 : padicValNat 2 n % 18 = 9 → 19 ∣ n ∧ 27 ∣ n := fun hm =>
        ⟨Erdos1052H1R2.factor_dvd_n (d := 9) h Nat.prime_two h2n (by norm_num) (by decide)
          (hf2 ▸ hm) (by norm_num),
         Erdos1052H1R2.pow_dvd_n (d := 9) (k := 3) h Nat.prime_two h2n Nat.prime_three (by decide)
          (hf2 ▸ hm) (by norm_num)⟩
      have h30 : padicValNat 2 n % 30 = 15 → 11 ∣ n ∧ 331 ∣ n := fun hm =>
        ⟨Erdos1052H1R2.factor_dvd_n (d := 15) h Nat.prime_two h2n (by norm_num) (by decide)
          (hf2 ▸ hm) (by norm_num),
         Erdos1052H1R2.factor_dvd_n (d := 15) h Nat.prime_two h2n (by norm_num) (by decide)
          (hf2 ▸ hm) (by norm_num)⟩
      exact (h1 n h S hS hc hna h3S hge2 h3m4 h3m8 h3m16 h3m6 h3m10 h3m14 hsrc
        ha6 h9_2 h18 h30).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hnot9_2 : ¬ 9 ∣ 1 + 2 ^ n.factorization 2 := by
        rw [hf2, Erdos1052H1R2.nine_dvd_one_add_pow_iff (by decide)]
        rintro ⟨_, h8 | h3⟩ <;> omega
      have h3odd : 3 ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
        rw [← Finset.mul_prod_erase _ _ h2pf] at h9prod
        have h3_2 : 3 ∣ 1 + 2 ^ n.factorization 2 := by
          rw [hf2]
          have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_odd (q := 2) (by decide) hodd
          omega
        obtain ⟨j, hj⟩ := h3_2
        have hnj : ¬ 3 ∣ j := fun h => hnot9_2 (by rw [hj]; exact mul_dvd_mul_left 3 h)
        rw [hj, pow_two, mul_assoc] at h9prod
        have hrest := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp h9prod
        exact (Nat.prime_three.dvd_mul.mp hrest).resolve_left hnj
      obtain ⟨q, hqe, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3odd
      have hqpf := Finset.mem_of_mem_erase hqe
      have hq2ne := Finset.ne_of_mem_erase hqe
      obtain ⟨hq3, hqo⟩ := (Erdos1052H1R2.three_dvd_one_add_pow_iff
        (Nat.prime_of_mem_primeFactors hqpf)
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hqpf)).mp h3q
      have hwit := Erdos1052H1R2.odd_a_prime_div_witness h hodd
      exact (h2 n h S hS hc hna h3S hge2 h3m4 h3m8 h3m16 h3m6 h3m10 h3m14 hsrc
        hodd ha3 ⟨q, hqpf, hq2ne, hq3, hqo⟩ hwit).trans
        ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3
