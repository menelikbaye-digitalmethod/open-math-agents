import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Cofactor sieve for the simple matching-prime branch

The thin repeated-prime kernel and gap below 41348 exclude every odd
prime below 446 other than 223 from the cofactor (p+1)/z. Existing
simple prime sources exclude 5, 7, 19 and 31 by uniqueness. The only
cofactors below 892 are 4, 16, 64 and 256. Also z is at least 25601.
We split by cofactor size with explicit lower bounds on the simple parent.
-/
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
-- Component-divisor method from @jaredsaintaubin PR #39881; source uniqueness
-- follows the factor balance used by @Pixelstorm44 PR #38836.
namespace LTS1052S4C
lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma force_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have h0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have ha := hp.factorization_pos_of_dvd h0 hd
  have hb : ¬ 2 ≤ n.factorization p := fun hh => hs ((hp.pow_dvd_iff_le_factorization h0).mpr hh)
  omega

lemma source_unique {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : (q^2).Coprime 2) (hqn : ¬ q^2 ∣ n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hpd : q ∣ p ^ n.factorization p + 1) (hrd : q ∣ r ^ n.factorization r + 1) :
    p = r := by
  by_contra hne
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  have hprod := Finset.prod_dvd_prod_of_subset ({p,r} : Finset ℕ) n.primeFactors
    (fun x => 1 + x ^ n.factorization x) hsub
  rw [hs, Finset.prod_insert (by simpa using hne), Finset.prod_singleton] at hprod
  have hdiv : q^2 ∣ (1+p^n.factorization p)*(1+r^n.factorization r) := by
    rw [pow_two]
    exact Nat.mul_dvd_mul (by simpa [add_comm] using hpd) (by simpa [add_comm] using hrd)
  exact hqn (hq.dvd_of_dvd_mul_left (hdiv.trans hprod))


lemma no_other_small_source {n q p r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (hge : ∀ x ∈ S, 25000 ≤ x)
    (hq : q.Prime) (hq2 : q ≠ 2) (hql : q < 25000)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrl : r < 25000) (hrn : r ∣ n)
    (hrd : q ∣ r+1) (hpd : q ∣ p+1) : p = r := by
  have hqn : ¬q^2 ∣ n := fun hd => by
    have := hge q ((hS q).mpr ⟨hq,hq2,hd⟩)
    omega
  have hrnsq : ¬r^2 ∣ n := fun hd => by
    have := hge r ((hS r).mpr ⟨hr,hr2,hd⟩)
    omega
  have hre := force_simple hn hr hrn hrnsq
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr,hrn,(sum_udiv_of_isUnitaryPerfect hn).1.ne'⟩
  have hc : (q^2).Coprime 2 := by
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow hd)).symm) |>.symm
  exact source_unique hn hc hqn hp hrmem (by simpa [he] using hpd) (by simpa [hre] using hrd)

lemma mod3_pow_two {e : ℕ} (h : 2^e % 3 = 1) : Even e := by
  by_contra hn
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hn
  have he : e = 2*k+1 := by omega
  have h4 : (4:ℕ) ≡ 1 [MOD 3] := by decide
  have hpow := (h4.pow k).mul (show (2:ℕ) ≡ 2 [MOD 3] from rfl)
  rw [he,pow_add,pow_mul] at h
  change 4^k*2 % 3 = 1 at h
  simp only [one_pow, one_mul] at hpow
  change 4^k*2 % 3 = 2 % 3 at hpow
  omega

lemma cofactor_arithmetic {m : ℕ} (hm : m % 6 = 4)
    (hsmall : ∀ q, q.Prime → q ∣ m → q ≠ 2 → q < 446 → q = 223) :
    (∃ e : ℕ, 1 ≤ e ∧ m = 4^e) ∨ 892 ≤ m := by
  by_cases hlarge : 892 ≤ m
  · exact Or.inr hlarge
  left
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k,b,hb,hkb⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hk : 1 ≤ k := by
    by_contra! hh
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hkb
    obtain ⟨i,hi⟩ := hb
    omega
  have hb1 : b = 1 := by
    by_contra hne
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hne
    have hb0 : 0 < b := by obtain ⟨i,hi⟩ := hb; omega
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      obtain ⟨i,hi⟩ := hb
      omega
    have hqm : q ∣ m := by rw [hkb]; exact dvd_mul_of_dvd_right hqd _
    have h2k : 2 ≤ 2^k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hqb := Nat.le_of_dvd hb0 hqd
    have hm2 : 2*b ≤ m := by rw [hkb]; exact Nat.mul_le_mul_right b h2k
    have hq223 := hsmall q hq hqm hq2 (by omega)
    have hb223 : b = 223 := by
      rw [hq223] at hqd hqb
      obtain ⟨v,hv⟩ := hqd
      omega
    have hk1 : k = 1 := by
      by_contra hh
      have h4 : 4 ≤ 2^k := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
      have hh' : 4*b ≤ m := by rw [hkb]; exact Nat.mul_le_mul_right b h4
      omega
    rw [hk1,hb223] at hkb
    norm_num at hkb
    omega
  rw [hb1,mul_one] at hkb
  have hmod : 2^k % 3 = 1 := by rw [←hkb]; omega
  obtain ⟨e,he⟩ := mod3_pow_two hmod
  have hke : k=2*e := by omega
  refine ⟨e,by omega,?_⟩
  rw [hkb,hke,pow_mul]
  norm_num

lemma cofactor_four_cases {m : ℕ} (hm : m%6=4)
    (hsmall : ∀ q, q.Prime → q ∣ m → q ≠ 2 → q < 446 → q = 223) :
    (m=4 ∨ m=16 ∨ m=64 ∨ m=256) ∨ 892 ≤ m := by
  rcases cofactor_arithmetic hm hsmall with ⟨e,he1,heq⟩|hlarge
  · by_cases h4 : 5 ≤ e
    · right
      have hpow : 1024 ≤ 4^e := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 4) h4
      omega
    · left
      interval_cases e <;> norm_num at heq <;> omega
  · exact Or.inr hlarge

set_option maxHeartbeats 400000 in
lemma small_multiplier_cases {n z p j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (hge : ∀ x ∈ S, 25000 ≤ x)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (h607 : 607 ∣ n) (h3967 : 3967 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬q^2 ∣ n → q < 41348 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=8191 ∨ q=19423)
    (hz : z ∈ S) (hp : p ∈ n.primeFactors)
    (he : n.factorization p = 1) (hrel : p+1 = (6*j+4)*z) :
    (6*j+4 = 4 ∨ 6*j+4 = 16 ∨ 6*j+4 = 64 ∨ 6*j+4 = 256) ∨ 892 ≤ 6*j+4 := by
  have hzlo := hge z hz
  have hpbig : 99999 ≤ p := by
    have hmul := Nat.mul_le_mul (show 4 ≤ 6*j+4 by omega) hzlo
    rw [←hrel] at hmul
    omega
  have hsmall : ∀ q, q.Prime → q ∣ 6*j+4 → q ≠ 2 → q < 446 → q = 223 := by
    intro q hq hqd hq2 hql
    have hdp : q ∣ p+1 := by rw [hrel]; exact dvd_mul_of_dvd_left hqd z
    have hqn : q ∣ n := component_divisor hn (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) ((Nat.Prime.coprime_iff_not_dvd hq).mpr
        (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)))
      (by simpa [he] using hdp)
    have hsq : ¬q^2 ∣ n := fun hd => by
      have := hge q ((hS q).mpr ⟨hq,hq2,hd⟩)
      omega
    rcases hgap q hq hqn hsq (by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact False.elim (by omega : False)
    · have hh := no_other_small_source hn hS hge (q:=5) (r:=19) (by norm_num) (by norm_num)
        (by norm_num) hp he (by norm_num) (by norm_num) (by norm_num) h19 (by norm_num) hdp
      exact False.elim ((by decide : ¬ 99999 ≤ 19) (hh ▸ hpbig))
    · have hh := no_other_small_source hn hS hge (q:=7) (r:=223) (by norm_num) (by norm_num)
        (by norm_num) hp he (by norm_num) (by norm_num) (by norm_num) h223 (by norm_num) hdp
      exact False.elim ((by decide : ¬ 99999 ≤ 223) (hh ▸ hpbig))
    · have hh := no_other_small_source hn hS hge (q:=19) (r:=607) (by norm_num) (by norm_num)
        (by norm_num) hp he (by norm_num) (by norm_num) (by norm_num) h607 (by norm_num) hdp
      exact False.elim ((by decide : ¬ 99999 ≤ 607) (hh ▸ hpbig))
    · have hh := no_other_small_source hn hS hge (q:=31) (r:=3967) (by norm_num) (by norm_num)
        (by norm_num) hp he (by norm_num) (by norm_num) (by norm_num) h3967 (by norm_num) hdp
      exact False.elim ((by decide : ¬ 99999 ≤ 3967) (hh ▸ hpbig))
    · rfl
    · exact False.elim ((by decide : ¬ 607 < 446) hql)
    · exact False.elim ((by decide : ¬ 3967 < 446) hql)
    · exact False.elim ((by decide : ¬ 8191 < 446) hql)
    · exact False.elim ((by decide : ¬ 19423 < 446) hql)
  exact cofactor_four_cases (by omega : (6*j+4)%6=4) hsmall

lemma matching_prime_floor {z : ℕ} (hz : z.Prime) (hzlo : 25000 ≤ z)
    (hz3 : z % 3 = 2) (hz128 : 128 ∣ z-1) : 25601 ≤ z := by
  obtain ⟨k,hk⟩ := hz128
  by_contra! hlt
  have hz' : z = 128*k+1 := by omega
  have hk' : k = 197 := by omega
  rw [hk'] at hz'
  norm_num at hz'
  have hP : Nat.Prime 25217 := hz' ▸ hz
  rcases hP.eq_one_or_self_of_dvd 151 (by norm_num) with h | h <;> norm_num at h

end LTS1052S4C

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      (6*j+4 = 4 ∨ 6*j+4 = 16) ∧ 102403 ≤ p) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      (6*j+4 = 64 ∨ 6*j+4 = 256) ∧ 1638463 ≤ p) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors, ∃ j : ℕ,
      n.factorization p = 1 ∧
      (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
      (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
      z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
      Odd ((1 + p ^ n.factorization p).factorization z) ∧
      p + 1 = (6*j+4)*z ∧ 25601 ≤ z ∧ 128 ∣ z-1 ∧
      892 ≤ 6*j+4 ∧ 22836091 ≤ p) → padicValNat 2 n ≤ A


open LTS1052S4C

lemma parent_floor {m z p c : ℕ} (hm : c ≤ m) (hz : 25601 ≤ z)
    (hp : p+1=m*z) : c*25601 ≤ p+1 := by
  rw [hp]
  exact Nat.mul_le_mul hm hz

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩ ⟨A3,hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hgap hF hmatch => ?_⟩
  have ha64 : 64 ∣ padicValNat 2 n := by
    obtain ⟨t,u,z,k,ht,hu,hm,hz,hev,hz3,hzd,hk⟩ := hF
    rw [hm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ht) u
  obtain ⟨z,hz,p,hp,he,⟨hval,hvalp,hz3,hodd1,hodd2⟩,j,hrel⟩ := hmatch
  have hz128 : 128 ∣ z-1 := hval 6 ha64
  have hzfloor := matching_prime_floor ((hS z).mp hz).1 (hge z hz) hz3 hz128
  have hcases := small_multiplier_cases h hS hge h5 h19 h223 h607 h3967 hgap hz hp he hrel
  rcases hcases with (h4m|h16m|h64m|h256m)|hbig
  · have hpf := parent_floor (c:=4) (by rw [h4m]) hzfloor hrel
    have hpl : 102403 ≤ p := Nat.le_of_succ_le_succ hpf
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
      h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hgap hF
      ⟨z,hz,p,hp,j,he,hval,hvalp,hz3,hodd1,hodd2,hrel,hzfloor,hz128,Or.inl h4m,hpl⟩).trans (le_max_left _ _)
  · have hpf := parent_floor (c:=4) (by rw [h16m]; decide) hzfloor hrel
    have hpl : 102403 ≤ p := Nat.le_of_succ_le_succ hpf
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
      h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hgap hF
      ⟨z,hz,p,hp,j,he,hval,hvalp,hz3,hodd1,hodd2,hrel,hzfloor,hz128,Or.inr h16m,hpl⟩).trans (le_max_left _ _)
  · have hpf := parent_floor (c:=64) (by rw [h64m]) hzfloor hrel
    have hpl : 1638463 ≤ p := Nat.le_of_succ_le_succ hpf
    exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
      h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hgap hF
      ⟨z,hz,p,hp,j,he,hval,hvalp,hz3,hodd1,hodd2,hrel,hzfloor,hz128,Or.inl h64m,hpl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hpf := parent_floor (c:=64) (by rw [h256m]; decide) hzfloor hrel
    have hpl : 1638463 ≤ p := Nat.le_of_succ_le_succ hpf
    exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
      h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hgap hF
      ⟨z,hz,p,hp,j,he,hval,hvalp,hz3,hodd1,hodd2,hrel,hzfloor,hz128,Or.inr h256m,hpl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hpf := parent_floor hbig hzfloor hrel
    have hpl : 22836091 ≤ p := Nat.le_of_succ_le_succ hpf
    exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
      h3967 h48 hthin hge h8191 hn7933 hn16381 h19423 hgap hF
      ⟨z,hz,p,hp,j,he,hval,hvalp,hz3,hodd1,hodd2,hrel,hzfloor,hz128,hbig,hpl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
