import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3
import Mathlib.NumberTheory.Multiplicity

/-! An odd prime occurring once in the unitary product cannot also occur in the base-two component. Lifting the exponent excludes it from the supplying exponent. The linear case fixes the cofactor modulo six. Otherwise a prime at least five divides the order of the negative supplier and forces that supplier to be repeated. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ ∃ k, p+1 = q*k ∧ k%6 = 4 ∧ ¬ q ∣ k))) →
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
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        ∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

lemma exponent_free {p q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p^e+1) (hsq : ¬ q^2 ∣ p^e+1) : ¬ q ∣ e := by
  let : Fact q.Prime := ⟨hq⟩
  rintro ⟨j,hj⟩
  let x := p^j
  have hpow : p^e = x^q := by rw [hj,mul_comm,pow_mul]
  rw [hpow] at hd hsq
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  rw [ZMod.pow_card] at hcast
  have hsum : q ∣ x+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hcast)
  have hx : ¬q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hsum)
  have hpos : 1 ≤ padicValNat q (x+1) := (padicValNat_dvd_iff_le (by omega : x+1 ≠ 0)).mp (by simpa using hsum)
  have hlt := mt (padicValNat_dvd_iff_le (by positivity : x^q+1 ≠ 0)).mpr hsq
  have hh := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hsum hx (hq.odd_of_ne_two hq2)
  simp only [one_pow, padicValNat.self hq.one_lt] at hh
  omega

lemma nonlinear {p q e : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (he : e%2 = 1)
    (hd : q ∣ 1+p^e) (hlin : ¬q ∣ p+1) :
    ∃ s l : ℕ, s ∣ e ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (1 : ZMod q) + (p : ZMod q)^e = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : (-(p : ZMod q))^e = 1 := by rw [(Nat.odd_iff.mpr he).neg_pow]; linear_combination -hz
  have hnz : -(p : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : e ≠ 0)] at hx
    exact zero_ne_one hx
  let s := orderOf (-(p : ZMod q))
  have hse : s ∣ e := orderOf_dvd_of_pow_eq_one hx
  have hsq : s ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hnz
  have hs1 : s ≠ 1 := by
    intro h
    have hh := orderOf_eq_one_iff.mp h
    apply hlin
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hh
  obtain ⟨l,hl,hls⟩ := Nat.exists_prime_and_dvd hs1
  have hl2 : l ≠ 2 := by rintro rfl; have := hls.trans hse; omega
  have hl3 : l ≠ 3 := by rintro rfl; have := hls.trans hsq; omega
  have hl5 : 5 ≤ l := by
    have hb := hl.two_le
    have hl4 : l ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hl)
    omega
  have hso : Odd s := by
    apply Nat.odd_iff.mpr
    by_contra h
    have htwo : 2 ∣ s := by omega
    have := htwo.trans hse
    omega
  have hpow := pow_orderOf_eq_one (-(p : ZMod q))
  change (-(p : ZMod q))^s = 1 at hpow
  rw [hso.neg_pow] at hpow
  refine ⟨s,l,hse,hsq,?_,hl,hl5,hls⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -hpow

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.H2 := by
  classical
  rintro ⟨B,hB⟩ ⟨D,hD⟩
  refine ⟨max B D, ?_⟩
  intro n hn S hS hcard hbad h3 ha hw hrep
  obtain ⟨q,hqm,hq3,hq9,hq1,hu,hc,hcs,h17,h65,hiff,p,hpm,hpq,hpd,he,hp3,_⟩ := hw
  have hqp := Nat.prime_of_mem_primeFactors hqm
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hp2 : p ≠ 2 := by omega
  have haeq := Nat.factorization_def n Nat.prime_two
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hqodd := hqp.odd_of_ne_two hq2
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hapos : padicValNat 2 n ≠ 0 := by
    rw [← haeq]
    exact Finsupp.mem_support_iff.mp (show 2 ∈ n.factorization.support by simpa using htwo)
  have hnq : ¬ q^2 ∣ 2*n := by
    intro h
    have hsq := (hqodd.coprime_two_right.pow_left 2).dvd_of_dvd_mul_left h
    have hh := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mp hsq
    omega
  have hsqp : ¬ q^2 ∣ p^n.factorization p+1 := by
    intro hd
    apply hnq
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact (show q^2 ∣ 1+p^n.factorization p by simpa [add_comm] using hd).trans
      (Finset.dvd_prod_of_mem _ hpm)
  have hfree := exponent_free hqp hq2 (by simpa [add_comm] using hpd) hsqp
  have hbase : ¬q ∣ 2^padicValNat 2 n+1 := by
    intro hd
    have hd2 : q ∣ 1+2^n.factorization 2 := by simpa [haeq,add_comm] using hd
    apply hnq
    rw [pow_two,← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn,
      ← Finset.mul_prod_erase _ _ hpm,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hp2,htwo⟩), ← mul_assoc]
    exact (mul_dvd_mul hpd hd2).mul_right _
  have hcs' : ∀ c : ℕ, c.Prime → c%3=2 → c ∣ 2^padicValNat 2 n+1 → c ∈ S := by
    intro c hc hc3 hd
    exact (hcs c hc hc3 hd).resolve_left (fun h => hbase (h ▸ hd))
  obtain ⟨c,hcp,hc3,hcd,_⟩ := hc
  have hcS := hcs' c hcp hc3 hcd
  have hcc := (hS c).mp hcS
  have hcm : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hcp,
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hcc.2.2,hn.2.ne'⟩
  have hce : n.factorization c%2=0 := by
    by_contra h
    exact hbase ((hu c hcm hc3 (by omega)) ▸ hcd)
  have hc4 : 4 ∣ c-1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.two_order hcp hcc.2.1 hapos
    (by simpa [add_comm] using hcd) 1 (by simpa using Nat.dvd_of_mod_eq_zero ha)
  by_cases hlin : q ∣ p+1
  · obtain ⟨k,hk⟩ := hlin
    have hm3 := congrArg (fun x : ℕ => x%3) hk
    have hm2 := congrArg (fun x : ℕ => x%2) hk
    change (p+1)%3 = (q*k)%3 at hm3
    change (p+1)%2 = (q*k)%2 at hm2
    rw [Nat.add_mod,Nat.mul_mod,hp3,hq3] at hm3
    rw [Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp (hpp.odd_of_ne_two hp2),Nat.odd_iff.mp hqodd] at hm2
    have hk6 : k%6=4 := by omega
    have hnd : ¬q ∣ k := by
      intro hd
      apply hsqp
      have hsq : q^2 ∣ p+1 := by rw [hk,pow_two]; exact Nat.mul_dvd_mul_left _ hd
      exact hsq.trans (by simpa using (Nat.odd_iff.mpr he).nat_add_dvd_pow_add_pow p 1)
    exact (hB n hn S hS hcard hbad h3 ha
      ⟨q,hqm,hq3,hq9,hq1,hu,⟨c,hcp,hc3,hcd,hcS,hce,hc4⟩,hcs',h17,h65,hiff,
       p,hpm,hpq,hpd,he,hp3,hfree,k,hk,hk6,hnd⟩ hrep).trans (le_max_left ..)
  · obtain ⟨s,l,hse,hsq,hsd,hl,hl5,hls⟩ := nonlinear hqp hq3 he hpd hlin
    have hle := Nat.le_of_dvd (by omega : 0 < n.factorization p) (hls.trans hse)
    have hpS := (hS p).mpr ⟨hpp,hp2,(hpp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact (hD n hn S hS hcard hbad h3 ha
      ⟨q,hqm,hq3,hq9,hq1,hu,⟨c,hcp,hc3,hcd,hcS,hce,hc4⟩,hcs',h17,h65,hiff,
       p,hpm,hpq,hpd,he,hp3,hfree,hpS,hlin,s,l,hse,hsq,hsd,hl,hl5,hls⟩ hrep).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1
