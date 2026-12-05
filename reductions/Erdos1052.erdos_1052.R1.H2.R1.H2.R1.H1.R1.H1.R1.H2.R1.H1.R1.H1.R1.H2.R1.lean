import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open scoped BigOperators
namespace LTS1052S4
-- Component divisor lemma adapted from @jaredsaintaubin PR 39881.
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

lemma lower_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcore : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,16381,131071} : Finset ℕ),
      p.Prime ∧ p ∣ n ∧ ¬ p^2 ∣ n) : 60 ≤ padicValNat 2 n := by
  let P : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,16381,131071}
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hsub : P ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hcore p hp).1, (hcore p hp).2.1, hpos.ne'⟩
  have hdiv := Finset.prod_dvd_prod_of_subset P n.primeFactors (fun p => 1 + p ^ n.factorization p) hsub
  rw [hs] at hdiv
  have heq : (∏ p ∈ P, (1 + p ^ n.factorization p)) = ∏ p ∈ P, (1+p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [force_simple hn (hcore p hp).1 (hcore p hp).2.1 (hcore p hp).2.2, pow_one]
  rw [heq] at hdiv
  have h61 : 2^61 ∣ ∏ p ∈ P, (1+p) := by decide
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2*n ≠ 0)).mp (h61.trans hdiv)
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hpos.ne', Finsupp.add_apply, Nat.factorization_def n Nat.prime_two] at h
  have h2 : (Nat.factorization 2) 2 = 1 := Nat.prime_two.factorization_self
  omega

lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  have heq : n.factorization p = d * (2 * (n.factorization p / (2*d)) + 1) := by
    have hr := Nat.div_add_mod (n.factorization p) (2*d)
    rw [he] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (p ^ d) 1
    (show Odd (2 * (n.factorization p / (2*d)) + 1) from ⟨_, rfl⟩)
  rw [one_pow, ← pow_mul, ← heq] at hf
  exact hqn (component_divisor hn hp hpn hq (hqd.trans hf))
end LTS1052S4
namespace LTS1052S4
lemma source_of_prime {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hqn : q ∣ n) :
    ∃ p ∈ n.primeFactors, q ∣ p ^ n.factorization p + 1 := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hs]; exact hqn.mul_left _
  obtain ⟨p,hp,h⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact ⟨p,hp,by simpa [add_comm] using h⟩

lemma mersenne_not_two_source (a : ℕ) : ¬ 131071 ∣ 2^a+1 := by
  intro h
  have h0 : ((2:ℕ)^a+1 : ℕ) = 2^a+1 := rfl
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) 131071).2 h
  push_cast at hz
  have hneg : (2 : ZMod 131071)^a = -1 := by
    exact eq_neg_of_add_eq_zero_left hz
  have hh : ((2 : ZMod 131071)^a)^17 = (-1)^17 := congrArg (fun z : ZMod 131071 => z^17) hneg
  rw [← pow_mul, Nat.mul_comm a 17, pow_mul] at hh
  have h17 : (2 : ZMod 131071)^17 = 1 := by decide
  rw [h17, one_pow] at hh
  exact (by decide : (1 : ZMod 131071) ≠ (-1)^17) hh

lemma mersenne_exponent_odd {p e : ℕ} (h : 131071 ∣ p^e+1) : ¬ Even e := by
  intro he
  obtain ⟨k,hk⟩ := he
  have hz := (ZMod.natCast_eq_zero_iff (p^e+1) 131071).2 h
  push_cast at hz
  have hneg : (p : ZMod 131071)^e = -1 := eq_neg_of_add_eq_zero_left hz
  have hn0 : (0 : ZMod 131071) ≠ -1 := by decide
  have hn1 : (1 : ZMod 131071) ≠ -1 := by decide
  have hodd : (-1 : ZMod 131071)^65535 = -1 := by exact (show Odd (65535 : ℕ) from ⟨32767, by decide⟩).neg_one_pow
  haveI : Fact (Nat.Prime 131071) := ⟨by norm_num⟩
  have hp0 : (p : ZMod 131071)^k ≠ 0 := by
    intro hzero
    rw [hk, pow_add, hzero, mul_zero] at hneg
    exact hn0 hneg
  have hf := ZMod.pow_card_sub_one_eq_one hp0
  have hh : ((p : ZMod 131071)^k)^2 = -1 := by
    rw [hk, pow_add] at hneg
    simpa [pow_two] using hneg
  have hraise := congrArg (fun z : ZMod 131071 => z^65535) hh
  rw [← pow_mul] at hraise
  change ((p : ZMod 131071)^k)^131070 = (-1)^65535 at hraise
  change ((p : ZMod 131071)^k)^131070 = 1 at hf
  rw [hf] at hraise
  rw [hodd] at hraise
  exact hn1 hraise

theorem mersenne_source_constraint {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : 131071 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hpar : ∀ p ∈ S, p % 3 = 2 → Even (n.factorization p)) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ ¬ Even (n.factorization p) ∧
      131071 ∣ p^n.factorization p+1 ∧ (p ∈ S → p % 3 ≠ 2) := by
  obtain ⟨p,hp,hd⟩ := source_of_prime hn (by norm_num : Nat.Prime 131071) hq
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact mersenne_not_two_source _ hd
  have hodd := mersenne_exponent_odd hd
  exact ⟨p,hp,hp2,hodd,hd,fun hs hm => hodd (hpar p hs hm)⟩
end LTS1052S4
namespace LTS1052S4
lemma even_small_options (k : ℕ) (hlo : 0 < k) (hhi : k ≤ 13)
    (he : Even k) : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 := by
  obtain ⟨j,hj⟩ := he
  omega

lemma simple_parent_floor {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 131071 ∣ p+1) : 1834993 ≤ p := by
  obtain ⟨k,hk⟩ := hd
  have hpodd := hp.odd_of_ne_two hp2
  have hkpos : 0 < k := by omega
  by_contra hlt
  have hkbound : k ≤ 13 := by omega
  have hev : Even (131071 * k) := by
    rw [← hk]
    exact hpodd.add_one
  have hke : Even k := by
    rw [Nat.even_mul] at hev
    exact hev.resolve_left (by norm_num [Nat.even_iff])
  have bad (d : ℕ) (hd : d ∣ p) (hd1 : 1 < d) (hdp : d < p) : False := by
    rcases hp.eq_one_or_self_of_dvd d hd with h | h
    · exact (ne_of_gt hd1) h
    · exact (ne_of_lt hdp) h
  rcases even_small_options k hkpos hkbound hke with rfl | rfl | rfl | rfl | rfl | rfl
  · have he : p = 262141 := by omega
    subst p
    exact bad 11 ⟨23831, by norm_num⟩ (by norm_num) (by norm_num)
  · have he : p = 524283 := by omega
    subst p
    exact bad 3 ⟨174761, by norm_num⟩ (by norm_num) (by norm_num)
  · have he : p = 786425 := by omega
    subst p
    exact bad 5 ⟨157285, by norm_num⟩ (by norm_num) (by norm_num)
  · have he : p = 1048567 := by omega
    subst p
    exact bad 13 ⟨80659, by norm_num⟩ (by norm_num) (by norm_num)
  · have he : p = 1310709 := by omega
    subst p
    exact bad 3 ⟨436903, by norm_num⟩ (by norm_num) (by norm_num)
  · have he : p = 1572851 := by omega
    subst p
    exact bad 7 ⟨224693, by norm_num⟩ (by norm_num) (by norm_num)
end LTS1052S4
namespace LTS1052S4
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

theorem source_dichotomy {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : 131071 ∣ n) (hqs : ¬ 131071^2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hpar : ∀ p ∈ S, p % 3 = 2 → Even (n.factorization p))
    (hlarge : ∀ p ∈ S, 25000 ≤ p) :
    (∃ p ∈ S, p % 3 = 1 ∧ 3 ≤ n.factorization p ∧ ¬ Even (n.factorization p) ∧
      131071 ∣ p^n.factorization p+1 ∧
      ∀ r ∈ n.primeFactors, 131071 ∣ r^n.factorization r+1 → r = p) ∨
    (∃ p ∈ n.primeFactors, ¬ p^2 ∣ n ∧ 1834993 ≤ p ∧ 131071 ∣ p+1 ∧
      ∀ r ∈ n.primeFactors, 131071 ∣ r^n.factorization r+1 → r = p) := by
  obtain ⟨p,hp,hp2,hodd,hd,hmod⟩ := mersenne_source_constraint hn hq hS hpar
  have huniq : ∀ r ∈ n.primeFactors, 131071 ∣ r^n.factorization r+1 → r = p :=
    fun r hr hd' => source_unique hn (by norm_num) hqs hr hp hd' hd
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  by_cases hpS : p ∈ S
  · left
    have hne3 : p ≠ 3 := by have := hlarge p hpS; omega
    have hmod0 : p % 3 ≠ 0 := by
      intro h0
      exact hne3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hpp).mp
        (Nat.dvd_iff_mod_eq_zero.mpr h0)).symm
    have hmod1 : p % 3 = 1 := by have := hmod hpS; omega
    have he2 := (hpp.pow_dvd_iff_le_factorization (sum_udiv_of_isUnitaryPerfect hn).1.ne').mp ((hS p).mp hpS).2.2
    have he3 : 3 ≤ n.factorization p := by
      by_contra h
      have he : n.factorization p = 2 := by omega
      exact hodd (he ▸ (by decide : Even 2))
    exact ⟨p,hpS,hmod1,he3,hodd,hd,huniq⟩
  · right
    have hs : ¬ p^2 ∣ n := fun h => hpS ((hS p).mpr ⟨hpp,hp2,h⟩)
    have h1 := force_simple hn hpp hpd hs
    rw [h1, pow_one] at hd
    exact ⟨p,hp,hs,simple_parent_floor hpp hp2 hd,hd,huniq⟩
end LTS1052S4
namespace LTS1052S4
lemma core_parent_floor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hs : ¬ p^2 ∣ n) (hd : 131071 ∣ p+1)
    (h3s : ¬ 3^2 ∣ n) (h7s : ¬ 7^2 ∣ n)
    (h5 : 5 ∣ n) (h5s : ¬ 5^2 ∣ n)
    (h223 : 223 ∣ n) (h223s : ¬ 223^2 ∣ n) :
    4194271 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  have hlo := simple_parent_floor hpp hp2 hd
  have he := force_simple hn hpp hpd hs
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have h5mem := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 5), h5, hn0⟩
  have h223mem := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 223), h223, hn0⟩
  have h5e := force_simple hn (by norm_num : Nat.Prime 5) h5 h5s
  have h223e := force_simple hn (by norm_num : Nat.Prime 223) h223 h223s
  have no3 : ¬ 3 ∣ p+1 := by
    intro h
    have h3p : 3 ∣ p^n.factorization p+1 := by simpa [he] using h
    have h35 : 3 ∣ 5^n.factorization 5+1 := by rw [h5e]; norm_num
    have hpeq := source_unique hn (by norm_num) h3s hp h5mem h3p h35
    rw [hpeq] at hlo; norm_num at hlo
  have no7 : ¬ 7 ∣ p+1 := by
    intro h
    have h7p : 7 ∣ p^n.factorization p+1 := by simpa [he] using h
    have h7223 : 7 ∣ 223^n.factorization 223+1 := by rw [h223e]; norm_num
    have hpeq := source_unique hn (by norm_num) h7s hp h223mem h7p h7223
    rw [hpeq] at hlo; norm_num at hlo
  obtain ⟨k,hk⟩ := hd
  have hpodd := hpp.odd_of_ne_two hp2
  have hev : Even (131071 * k) := by rw [← hk]; exact hpodd.add_one
  have hke : Even k := by
    rw [Nat.even_mul] at hev
    exact hev.resolve_left (by norm_num [Nat.even_iff])
  by_contra hlt
  have hkb : 14 ≤ k ∧ k ≤ 31 := by omega
  have hvals : k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 := by
    clear hk hlt hlo hpodd hev
    obtain ⟨j,hj⟩ := hke
    omega
  have bad (d : ℕ) (hd : d ∣ p) (hd1 : 1 < d) (hdp : d < p) : False := by
    rcases hpp.eq_one_or_self_of_dvd d hd with h | h
    · exact (ne_of_gt hd1) h
    · exact (ne_of_lt hdp) h
  rcases hvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply no7
    rw [hk]; norm_num
  · have h : p = 2097135 := by omega
    subst p
    exact bad 3 ⟨699045, by norm_num⟩ (by norm_num) (by norm_num)
  · have h : p = 2359277 := by omega
    subst p
    exact bad 17 ⟨138781, by norm_num⟩ (by norm_num) (by norm_num)
  · have h : p = 2621419 := by omega
    subst p
    exact bad 311 ⟨8429, by norm_num⟩ (by norm_num) (by norm_num)
  · have h : p = 2883561 := by omega
    subst p
    exact bad 3 ⟨961187, by norm_num⟩ (by norm_num) (by norm_num)
  · have h : p = 3145703 := by omega
    subst p
    exact bad 11 ⟨285973, by norm_num⟩ (by norm_num) (by norm_num)
  · have h : p = 3407845 := by omega
    subst p
    exact bad 5 ⟨681569, by norm_num⟩ (by norm_num) (by norm_num)
  · have h : p = 3669987 := by omega
    subst p
    exact bad 3 ⟨1223329, by norm_num⟩ (by norm_num) (by norm_num)
  · apply no3
    rw [hk]; norm_num

lemma card_two_of_residues {S : Finset ℕ} {p z : ℕ} (hp : p ∈ S) (hz : z ∈ S)
    (hp1 : p % 3 = 1) (hz2 : z % 3 = 2) : 2 ≤ S.card := by
  have hne : p ≠ z := by rintro rfl; omega
  have hsub : ({p,z} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hz
  have h := Finset.card_le_card hsub
  simpa [hne] using h
end LTS1052S4
namespace LTS1052S4
lemma multiple16_ge64 {a : ℕ} (hlo : 60 ≤ a) (h16 : 16 ∣ a) : 64 ≤ a := by
  obtain ⟨k,hk⟩ := h16
  omega
end LTS1052S4

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open LTS1052S4

-- The two hypotheses have different sources of the single 131071 factor.
-- The repeated source has odd exponent >= 3 and residue 1 mod 3.
-- The simple source is at least 4194271. In each case it is the unique source.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n →
    845118 / 845117 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 8057 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 142956 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 131071) →
    2 ≤ S.card →
    (∃ p ∈ S, p % 3 = 1 ∧ 3 ≤ n.factorization p ∧ ¬ Even (n.factorization p) ∧
      131071 ∣ p^n.factorization p+1 ∧
      ∀ r ∈ n.primeFactors, 131071 ∣ r^n.factorization r+1 → r = p) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n →
    845118 / 845117 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 8057 →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 142956 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 131071) →
    (∃ p ∈ n.primeFactors, ¬ p^2 ∣ n ∧ 4194271 ≤ p ∧ 131071 ∣ p+1 ∧
      ∀ r ∈ n.primeFactors, 131071 ∣ r^n.factorization r+1 → r = p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha1 ha2 h4 h3 h5 h7 h19 hres h16 hmod h31 h223 h607 h3967 h48 hy hlarge h8191 hn7933 h16381 hn19423 h126 h131 h131sq hylo hcard hgap
  have hsimp (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 25000) : ¬ p^2 ∣ n :=
    fun h => (not_lt_of_ge (hlarge p ((hS p).mpr ⟨hp,hp2,h⟩))) hlt
  have hcore : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,16381,131071} : Finset ℕ),
      p.Prime ∧ p ∣ n ∧ ¬ p^2 ∣ n := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num,h3,hsimp 3 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h5,hsimp 5 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h7,hsimp 7 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h19,hsimp 19 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h31,hsimp 31 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h223,hsimp 223 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h607,hsimp 607 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h3967,hsimp 3967 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h8191,hsimp 8191 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h16381,hsimp 16381 (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num,h131,h131sq⟩
  have hlo := lower_exponent hn hcore
  have h64 := multiple16_ge64 hlo h16
  obtain ⟨hresS,hpar⟩ := hres S subset_rfl (fun z hz => ⟨((hS z).mp hz).1, ha1 z hz⟩) ha2
  rcases source_dichotomy hn h131 h131sq hS hpar hlarge with h | h
  · obtain ⟨p,hp,hp1,he3,heodd,hd,hu⟩ := h
    obtain ⟨z,hz,hzd,hz2⟩ := hresS
    have hc := card_two_of_residues hp hz hp1 hz2
    exact (hA n hn hns S hS ha1 ha2 h4 h3 h5 h7 h19 hres h16 hmod h31 h223 h607 h3967 h64 hy hlarge h8191 hn7933 h16381 hn19423 h126 h131 h131sq hylo hcard hgap hc ⟨p,hp,hp1,he3,heodd,hd,hu⟩).trans (le_max_left A B)
  · obtain ⟨p,hp,hs,hlo,hd,hu⟩ := h
    have hf := core_parent_floor hn hp hs hd
      (hsimp 3 (by norm_num) (by norm_num) (by norm_num))
      (hsimp 7 (by norm_num) (by norm_num) (by norm_num))
      h5 (hsimp 5 (by norm_num) (by norm_num) (by norm_num))
      h223 (hsimp 223 (by norm_num) (by norm_num) (by norm_num))
    exact (hB n hn hns S hS ha1 ha2 h4 h3 h5 h7 h19 hres h16 hmod h31 h223 h607 h3967 h64 hy hlarge h8191 hn7933 h16381 hn19423 h126 h131 h131sq hylo hcard hgap ⟨p,hp,hs,hf,hd,hu⟩).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
