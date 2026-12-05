import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A prime component supplying the distinguished simple prime q must pass an
order test. An even exponent forces one more factor of two in q minus one
than appears in the exponent. For an odd exponent, uniqueness modulo three
restricts the supplier to one modulo three. Its size is at least four times q
minus one unless its exponent and q minus one have a common factor.
The split uses the supplying component in the unitary Euler product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        (4*q ≤ p+1 ∨ 1 < Nat.gcd (n.factorization p) (q-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

lemma order_obstruction {p q e : ℕ} (hq : q.Prime) (he : e % 2 = 1)
    (hd : q ∣ 1+p^e) : q ∣ 1+p ∨ 1 < Nat.gcd e (q-1) := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (1 : ZMod q) + (p : ZMod q)^e = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ho : Odd e := Nat.odd_iff.mpr he
  have hx : (-(p : ZMod q))^e = 1 := by rw [ho.neg_pow]; linear_combination -hz
  have hn : -(p : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : e ≠ 0)] at hx
    exact zero_ne_one hx
  have hdg := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) (ZMod.orderOf_dvd_card_sub_one hn)
  by_cases h : 1 < Nat.gcd e (q-1)
  · exact Or.inr h
  left
  have hg : 0 < Nat.gcd e (q-1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have h1 : Nat.gcd e (q-1) = 1 := by omega
  rw [h1,Nat.dvd_one] at hdg
  have hp := orderOf_eq_one_iff.mp hdg
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -hp

lemma large_or_common_divisor {p q e : ℕ} (hq : q.Prime) (hq3 : q%3 = 2)
    (hp3 : p%3 = 1) (hp2 : p%2 = 1) (hq2 : q%2 = 1) (he : e%2 = 1)
    (hd : q ∣ 1+p^e) : 4*q ≤ p+1 ∨ 1 < Nat.gcd e (q-1) := by
  rcases order_obstruction hq he hd with ⟨k, hk⟩ | h
  · left
    have hm3 := congrArg (fun x : ℕ => x%3) hk
    have hm2 := congrArg (fun x : ℕ => x%2) hk
    change (1+p)%3 = (q*k)%3 at hm3
    change (1+p)%2 = (q*k)%2 at hm2
    rw [Nat.add_mod, Nat.mul_mod, hq3, hp3] at hm3
    rw [Nat.add_mod, Nat.mul_mod, hq2, hp2] at hm2
    have hk4 : 4 ≤ k := by omega
    have := Nat.mul_le_mul_left q hk4
    omega
  · exact Or.inr h

lemma two_order {p q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : e ≠ 0)
    (hd : q ∣ 1+p^e) : ∀ t : ℕ, 2^t ∣ e → 2^(t+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hz : (1 : ZMod q) + x^e = 0 := by
    simpa [x] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^e = -1 := by linear_combination hz
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hcast : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast))
  have hnonzero : x ≠ 0 := by
    intro h; rw [h, zero_pow he] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  have hdouble : orderOf x ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,hx]; norm_num
  obtain ⟨k,hk⟩ := hdouble
  have hodd : Odd k := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨j,hj⟩
    have hdj : orderOf x ∣ e := by
      refine ⟨j, ?_⟩
      rw [hj,Nat.mul_add] at hk
      omega
    exact hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hdj))
  intro t ht
  have hpow : 2^(t+1) ∣ orderOf x*k := by
    rw [← hk, pow_succ, mul_comm 2 e]
    exact Nat.mul_dvd_mul_right ht 2
  exact ((hodd.coprime_two_left.pow_left _).dvd_of_dvd_mul_right hpow).trans
    (ZMod.orderOf_dvd_card_sub_one hnonzero)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C, ?_⟩
  intro n hn S hS hcard hbad h3 ha hw hrep
  obtain ⟨q,hqm,hq3,hq9,hq1,hu,hc,hcs,h17,h65,hiff⟩ := hw
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have ha2 : n.factorization 2 % 2 = 0 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hq1
    rw [hq1] at ha2
    contradiction
  have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqm) 2
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hd
  obtain ⟨p, hpm, hpd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have he0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp
    (show p ∈ n.factorization.support by simpa using hpm)
  have hne : p ≠ q := by
    rintro rfl
    exact hqp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p he0)).mp hpd)
  by_cases hpar : n.factorization p % 2 = 0
  · exact (hB n hn S hS hcard hbad h3 ha
      ⟨q,hqm,hq3,hq9,hq1,hu,hc,hcs,h17,h65,hiff,p,hpm,hne,hpd,hpar,two_order hqp hq2 he0 hpd⟩ hrep).trans (le_max_left ..)
  · have he : n.factorization p % 2 = 1 := Nat.mod_two_ne_zero.mp hpar
    have hp2 : p ≠ 2 := by rintro rfl; exact hpar ha2
    have hpne3 : p ≠ 3 := by
      rintro rfl
      rw [h3,pow_one] at hpd
      have hle := Nat.le_of_dvd (by decide : 0 < 1+3) hpd
      clear * - hle hq2 hq3
      omega
    have hp3 : p%3 = 1 := by
      have hn0 : p%3 ≠ 0 := fun h => hpne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
      have hn2 : p%3 ≠ 2 := fun h => hne (hu p hpm h he)
      clear * - hn0 hn2
      omega
    have hsize := large_or_common_divisor hqp hq3 hp3 (Nat.odd_iff.mp (hpp.odd_of_ne_two hp2))
      (Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)) he hpd
    exact (hC n hn S hS hcard hbad h3 ha
      ⟨q,hqm,hq3,hq9,hq1,hu,hc,hcs,h17,h65,hiff,p,hpm,hne,hpd,he,hp3,hsize⟩ hrep).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3
