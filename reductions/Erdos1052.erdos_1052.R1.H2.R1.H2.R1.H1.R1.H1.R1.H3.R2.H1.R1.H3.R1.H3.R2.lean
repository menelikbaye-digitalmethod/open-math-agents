import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1
import Mathlib

/-! The five forced repeated odd prime divisors in the half-order 11392 case give an abundance obstruction. The order calculation isolates a fifth prime above two million. The remaining hypothesis concerns the fifteen other seed rows. The local unitary-divisor valuation lemmas are from Draconna (#63120). -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem seed_two_dvd {n : ℕ} (ha : 0 < padicValNat 2 n) : 2 ∣ n := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_def n Nat.prime_two]
  exact ha.ne'

private theorem member_after_excluding_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hno : n.factorization q ≠ 1) : q ∈ S := by
  by_contra h
  exact hno (simple_factorization hn hS hq hq2 hd h)

theorem charge_repeats {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) (hpc : p % 3 = 2) : p ∈ S := by
  by_contra hpout
  have h5out : 5 ∉ S := fun h => (by decide : ¬128 ≤ (5 : ℕ)) (hmin 5 h)
  have h5e := simple_factorization hn.2.ne' hS (by norm_num : Nat.Prime 5)
    (by decide) h5 h5out
  have hpe := simple_factorization hn.2.ne' hS hp hp2 hpn hpout
  have h5prime : Nat.Prime 5 := by norm_num
  have h5mem := Nat.mem_primeFactors.mpr ⟨h5prime, h5, hn.2.ne'⟩
  have hpmem := Finset.mem_erase.mpr ⟨hp5, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩
  let f := fun q : ℕ => 1 + q^n.factorization q
  have h5src : 3 ∣ f 5 := by simp only [f, h5e, pow_one]; decide
  have hpsrc : 3 ∣ f p := by
    simp only [f, hpe, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hd : 3 ∣ ∏ q ∈ n.primeFactors.erase 5, f q :=
    hpsrc.trans (Finset.dvd_prod_of_mem f hpmem)
  have hrep : 3^2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f h5mem]
    simpa [pow_two] using mul_dvd_mul h5src hd
  have h3 := (by decide : (3^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left hrep
  exact (by decide : ¬128 ≤ (3 : ℕ)) (hmin 3 ((hS 3).mpr ⟨by norm_num, by decide, h3⟩))

theorem seed_member {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hres : padicValNat 2 n % (2*d) = d)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2^d+1) : p ∣ n := by
  apply component_dvd hn Nat.prime_two (seed_two_dvd ha) hp hp2
  rw [Nat.factorization_def n Nat.prime_two]
  exact lift_odd_dvd hres hd

private theorem next_prime {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (he : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : q ∣ n := by
  exact component_dvd hn hp hpn hq hq2 (by simpa [he] using hd)

theorem repeat_from_forbidden {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) (hban : ¬q ∣ n) : p ∈ S := by
  refine member_after_excluding_simple hn.2.ne' hS hp hp2 hpn ?_
  intro he
  exact hban (next_prime hn hp hpn he hq hq2 hd)

private theorem charged_factor (m : ℕ) (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl p, hm⟩
  | mul a b ia ib =>
    have h : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at hm
      by_contra! hn
      have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
      have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases x : a % 3 <;> interval_cases y : b % 3 <;> simp_all
    rcases h with ha | hb
    · obtain ⟨p, hp, hd, hr⟩ := ia ha
      exact ⟨p, hp, hd.trans (dvd_mul_right a b), hr⟩
    · obtain ⟨p, hp, hd, hr⟩ := ib hb
      exact ⟨p, hp, hd.trans (dvd_mul_left b a), hr⟩

private theorem seed_eq : 2 ^ 11392 + 1 = (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ) * ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)) := by decide +kernel

private theorem cofactor_coprime : ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)).Coprime (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ) := by decide +kernel

private theorem large_factor {p : ℕ} (hp : p.Prime) (hd : p ∣ ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ))) : 2000000 < p := by
  have hpn : p ∣ 2 ^ 11392 + 1 := seed_eq ▸ hd.trans (dvd_mul_left ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)) (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ))
  have hcop : p.Coprime (2 ^ 256 - 1) :=
    Nat.Coprime.coprime_dvd_left hd (by decide +kernel : ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)).Coprime (2 ^ 256 - 1))
  have hp2 : 2 < p := by
    have hodd : ¬ 2 ∣ ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)) := by decide +kernel
    have hle := hp.two_le
    by_contra! h
    exact hodd (by simpa [show p = 2 by omega] using hd)
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2
  have hneg : (2 : ZMod p) ^ 11392 = -1 := by
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at hcast
    linear_combination hcast
  have hpow : (2 : ZMod p) ^ 22784 = 1 := by
    rw [show (22784 : ℕ) = 11392 * 2 by decide, pow_mul, hneg]; norm_num
  have hnot : ¬ orderOf (2 : ZMod p) ∣ 11392 := by
    rw [orderOf_dvd_iff_pow_eq_one, hneg]
    intro ha
    apply h2
    linear_combination -ha
  have he : orderOf (2 : ZMod p) = 22784 := by
    have hdiv := orderOf_dvd_of_pow_eq_one hpow
    have hmem := Nat.mem_divisors.mpr ⟨hdiv, by decide⟩
    have hsubset : (22784 : ℕ).divisors.filter (fun n => ¬ n ∣ 11392) ⊆ {256, 22784} := by decide +kernel
    have hdis := hsubset (Finset.mem_filter.mpr ⟨hmem, hnot⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdis
    rcases hdis with h256 | hfull
    · have hz : (2 : ZMod p) ^ 256 = 1 := by rw [← h256]; exact pow_orderOf_eq_one _
      have hdv : p ∣ 2 ^ 256 - 1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub (by decide : 1 ≤ 2 ^ 256)]
        rw [Nat.cast_pow, Nat.cast_two, Nat.cast_one]
        exact sub_eq_zero.mpr hz
      exact False.elim (hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdv))
    · exact hfull
  have hmod := ZMod.orderOf_dvd_card_sub_one h2
  rw [he] at hmod
  obtain ⟨k, hk⟩ := hmod
  by_contra! hs
  have hklo : 0 < k := by omega
  have hkhi : k < 88 := by omega
  have check : ∀ j : Fin 88, 0 < j.val → ¬ (22784 * j.val + 1) ∣ ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)) := by decide +kernel
  exact check ⟨k, hkhi⟩ hklo (by simpa [show 22784 * k + 1 = p by omega] using hd)

theorem extra_prime : ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ 2000000 < p ∧
    p ∣ 2 ^ 11392 + 1 ∧ ¬ p ∣ (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ) := by
  obtain ⟨p, hp, hd, hm⟩ := charged_factor ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)) (by decide +kernel)
  have hc := cofactor_coprime.coprime_dvd_left hd
  refine ⟨p, hp, hm, large_factor hp hd, seed_eq ▸ hd.trans (dvd_mul_left ((2 ^ 11392 + 1) / (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)) (45569 * 931501057 * 59649589127497217 * 5704689200685129054721 : ℕ)), ?_⟩
  intro h
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) h)


set_option maxRecDepth 65536 in
theorem five_repeated_seeds {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (hsmall : ∀ z : ℕ, z.Prime → z ∣ n → z < 1899 →
      z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=19 ∨ z=31 ∨ z=223 ∨ z=991 ∨ z=1783)
    (hres : padicValNat 2 n % (2 * 11392) = 11392)
    (hF : 59649589127497217 ∈ S) (hG : 5704689200685129054721 ∈ S) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ 2000000 < p ∧ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      p ∉ ({45569, 931501057, 59649589127497217, 5704689200685129054721} : Finset ℕ) ∧
      ({p, 45569, 931501057, 59649589127497217, 5704689200685129054721} : Finset ℕ) ⊆ S ∧
      5 ≤ S.card := by
  have ha : 0 < padicValNat 2 n := by omega
  obtain ⟨p, hp, hmod, hlarge, hseed, hc⟩ := extra_prime
  have hps := charge_repeats hn hS hmin h5 hp (by omega) (by omega)
    (seed_member hn ha hres hp (by omega) hseed) hmod
  have hrp : Nat.Prime 45569 := by norm_num
  have hrs := charge_repeats hn hS hmin h5 hrp (by decide) (by decide)
    (seed_member hn ha hres hrp (by decide) (by decide +kernel)) (by decide)
  have htp : Nat.Prime 931501057 := by norm_num
  have h23 : ¬23 ∣ n := by
    intro hd
    have bad := hsmall 23 (by decide) hd (by decide)
    omega
  have hts := repeat_from_forbidden hn hS htp (by decide)
    (seed_member hn ha hres htp (by decide) (by decide +kernel))
    (by decide : Nat.Prime 23) (by decide) (by decide) h23
  let T : Finset ℕ := {45569, 931501057, 59649589127497217, 5704689200685129054721}
  have hnot : p ∉ T := by
    intro ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h <;> subst p <;> exact hc (by decide +kernel)
  have hsub : insert p T ⊆ S := by
    simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hps, hrs, hts, hF, hG⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, show T.card = 4 by decide +kernel] at hcard
  exact ⟨p, hp, hmod, hlarge, lift_odd_dvd hres hseed, hnot, hsub, hcard⟩


def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^a) →
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ)+1) / ((q : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    896 ≤ a → 2501/2500 < ∏ q ∈ S, (1+5/(q : ℚ)) → S.card ≤ 20 →
    a % 22784 = 11392 → ∀ p : ℕ, p.Prime → p % 3 = 2 → 2000000 < p →
    p ∣ 2^a+1 → p ∉ ({45569,931501057,59649589127497217,5704689200685129054721} : Finset ℕ) →
    ¬ ({p,45569,931501057,59649589127497217,5704689200685129054721} : Finset ℕ) ⊆ S

def H2 : Prop :=
  ∀ r : ℕ, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card+3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ)+1)/((p : ℚ)-2-(T.card : ℚ)))) ≤ 2101/2097 →
      (∃ p ∈ T, p ∣ 2^a+1 ∧ p%3=2) ∧ ∀ p ∈ T, p%3=2 → Even (n.factorization p)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ a →
    2501/2500 < ∏ p ∈ S, (1+5/(p : ℚ)) → S.card ≤ 20 → r ∈ S →
    r ∣ 2^a+1 → a%256=128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217%128 ≠ 64 → n.factorization 59649589127497217%256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    4 ≤ S.card → (∃ d : ℕ, (r,d) ∈ [(17921,4480),(19457,2432),(36353,9088),(51713,12928),(70657,2944),(76289,19072),(113153,28288),(125441,6272),(136193,2432),(155137,12928),(161281,4480),(183809,45952),(211457,7552),(219649,18304),(226817,56704)] ∧ a%(2*d)=d) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 r
  obtain ⟨A,hA⟩ := h2 r
  refine ⟨A, ?_⟩
  intro n hn hns S hs hm hw h4 h3 h5 h7 h19 hT h16 h64 h31 hsmall h223 h991 h1783 ha
    hthick hcard hr hseed hmod hF eF e128 e256 hG eG h4S hcase
  obtain ⟨d, hd, hares⟩ := hcase
  by_cases he : d = 11392
  · subst d
    obtain ⟨p, hp, hmodp, hl, hdv, hnot, hsub, _⟩ :=
      five_repeated_seeds hn hs (fun q hq => (hm q hq).1) h5 hsmall hares hF hG
    exact False.elim (h1 n S hn hns hs hm hw h3 h5 h7 h19 h31 h223 h991 h1783 hsmall
      ha hthick hcard hares p hp hmodp hl hdv hnot hsub)
  · apply hA n hn hns S hs hm hw h4 h3 h5 h7 h19 hT h16 h64 h31 hsmall h223 h991 h1783 ha
      hthick hcard hr hseed hmod hF eF e128 e256 hG eG h4S
    have fewer : ∀ t ∈ ([(17921,4480),(19457,2432),(36353,9088),(45569,11392),(51713,12928),(70657,2944),(76289,19072),(113153,28288),(125441,6272),(136193,2432),(155137,12928),(161281,4480),(183809,45952),(211457,7552),(219649,18304),(226817,56704)] : List (ℕ × ℕ)), t.2 ≠ 11392 → t ∈ [(17921,4480),(19457,2432),(36353,9088),(51713,12928),(70657,2944),(76289,19072),(113153,28288),(125441,6272),(136193,2432),(155137,12928),(161281,4480),(183809,45952),(211457,7552),(219649,18304),(226817,56704)] := by decide +kernel
    exact ⟨d, fewer (r,d) hd he, hares⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R2
