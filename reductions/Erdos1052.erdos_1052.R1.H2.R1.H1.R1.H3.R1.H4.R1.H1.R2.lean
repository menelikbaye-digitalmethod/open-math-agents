import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! For a unitary perfect number in the no-three branch, the exponent of 5 forces an odd prime with a prescribed exact 2-part of its predecessor. Its exponent yields either a smaller divisor or a second prime of prescribed order. Ten pairs of prime divisors exclude infinite exponent families when exactly two odd primes repeat. -/

-- Credit: @Finnders2207
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2

-- The companion to 5 has odd exponent and forces a smaller cofactor of n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    (S.card = 2 → ∀ d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ),
      ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1)) →
    ∀ t m q : ℕ, 1 ≤ t → Odd m → n.factorization 5 = 2^t*m →
    q ∈ n.primeFactors → q ∣ 5^(2^t)+1 →
    2^(t+1) ∣ q-1 → ¬ 2^(t+2) ∣ q-1 →
    Odd (n.factorization q) → q % 3 = 1 → (q+1)/2 ∣ n →
    padicValNat 2 n ≤ A

-- The companion is repeated and forces another prime in a prescribed order class.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    (S.card = 2 → ∀ d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ),
      ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1)) →
    ∀ t m q : ℕ, 1 ≤ t → Odd m → n.factorization 5 = 2^t*m →
    q ∈ n.primeFactors → q ∣ 5^(2^t)+1 →
    2^(t+1) ∣ q-1 → ¬ 2^(t+2) ∣ q-1 →
    q ∈ S → ∀ s k r : ℕ, 1 ≤ s → Odd k → n.factorization q = 2^s*k →
    r ∈ n.primeFactors → r ∣ q^(2^s)+1 → 2^(s+1) ∣ r-1 →
    padicValNat 2 n ≤ A


theorem five_power_shape (t : ℕ) :
    ∃ u : ℕ, 5 ^ (2 ^ t) = 1 + 4 * 2 ^ t * (2*u+1) := by
  induction t with
  | zero => exact ⟨0, by decide⟩
  | succ t ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u + 2 ^ t * (2*u+1)^2, ?_⟩
    rw [pow_succ, pow_mul, hu]
    ring

theorem list_product_one (l : List ℕ) (D : ℕ)
    (h : ∀ q ∈ l, ∃ k : ℕ, q = 1 + D*k) :
    ∃ k : ℕ, l.prod = 1 + D*k := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := ih (fun q hq => h q (by simp [hq]))
    exact ⟨a+b+D*a*b, by rw [List.prod_cons, ha, hb]; ring⟩

theorem order_divisor {x q t : ℕ} (hp : q.Prime) (hodd : q ≠ 2)
    (hq : q ∣ x^(2^t)+1) : 2^(t+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hp⟩
  have hzero : (x : ZMod q)^(2^t)+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hq
  have hne : (x : ZMod q) ≠ 0 := by
    intro H
    simp [H] at hzero
  have hpow : (x : ZMod q)^(2^t) = -1 := by linear_combination hzero
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro H
    have hh : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast H)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hh)
  have hnot : (x : ZMod q)^(2^t) ≠ 1 := by
    intro H
    apply htwo
    linear_combination hzero-H
  have hord : orderOf (x : ZMod q) = 2^(t+1) := by
    apply orderOf_eq_prime_pow hnot
    rw [pow_succ, pow_mul, hpow]
    ring
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hne

theorem companion (t : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ 5 ^ (2^t) + 1 ∧
      2^(t+1) ∣ q-1 ∧ ¬ 2^(t+2) ∣ q-1 := by
  obtain ⟨u, hu⟩ := five_power_shape t
  let b := 2^t
  let f := 1+2*b*(2*u+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hf : 0 < f := by dsimp [f]; positivity
  have he : 5^(2^t)+1 = 2*f := by rw [hu]; dsimp [f,b]; ring
  have hex : ∃ q ∈ f.primeFactorsList, ¬ ∃ k : ℕ, q = 1+4*b*k := by
    by_contra! hn
    obtain ⟨k,hk⟩ := list_product_one _ _ hn
    rw [Nat.prod_primeFactorsList (by omega : f ≠ 0)] at hk
    have hcancel : (2*b)*(2*u+1) = (2*b)*(2*k) := by
      dsimp [f] at hk
      nlinarith only [hk]
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*b) hcancel
    omega
  obtain ⟨q,hmem,hn⟩ := hex
  have hp := Nat.prime_of_mem_primeFactorsList hmem
  have hd : q ∣ f := Nat.dvd_of_mem_primeFactorsList hmem
  have hodd : q ≠ 2 := by
    rintro rfl
    dsimp [f] at hd
    rw [Nat.mul_assoc] at hd
    omega
  have hq : q ∣ 5^(2^t)+1 := he ▸ hd.trans (dvd_mul_left _ _)
  refine ⟨q,hp,hodd,hq,order_divisor hp hodd hq, ?_⟩
  rintro ⟨k,hk⟩
  apply hn
  refine ⟨k, ?_⟩
  have hgt := hp.two_le
  rw [show 2^(t+2) = 4*b by dsimp [b]; ring] at hk
  omega


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem odd_factor (x e : ℕ) (he : Odd e) : x+1 ∣ x^e+1 := by
  have hh := he.add_dvd_pow_add_pow (x : ℤ) (1 : ℤ)
  simp only [one_pow] at hh
  exact_mod_cast hh

theorem lift_odd_power (x t m : ℕ) (hm : Odd m) :
    x^(2^t)+1 ∣ x^(2^t*m)+1 := by
  rw [pow_mul]
  exact odd_factor _ _ hm

theorem second_prime {q s : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hs : 1 ≤ s) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ q^(2^s)+1 ∧ 2^(s+1) ∣ r-1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let x := q^(2^j)
  obtain ⟨v,hv⟩ := (hq.odd_of_ne_two hq2).pow (n := 2^j)
  have hx : x = 2*v+1 := hv
  have hx1 : 1 < x := one_lt_pow' hq.one_lt (by positivity)
  let f := 1+2*(v*v+v)
  have hf : 1 < f := by dsimp [f]; nlinarith [hx, hx1]
  have hprod : q^(2^(j+1))+1 = 2*f := by
    rw [pow_succ 2 j, pow_mul, ← show x = q^(2^j) from rfl, hx]
    dsimp [f]; ring
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : f ≠ 1)
  have hr2 : r ≠ 2 := by rintro rfl; dsimp [f] at hd; omega
  have hd2 : r ∣ q^(2^(j+1))+1 := hprod ▸ hd.trans (dvd_mul_left _ _)
  exact ⟨r,hr,hr2,hd2,order_divisor hr hr2 hd2⟩

theorem pair_from_five {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h5 : 5 ∈ S) (h5n : 5 ∈ n.primeFactors)
    (hres : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hc : S.card = 2) {d : ℕ}
    (hd : d ∈ ({8,10,34,116,154,158,194,224,254,286} : Finset ℕ)) :
    ¬ ∃ k : ℕ, n.factorization 5 = d*(2*k+1) := by
  rintro ⟨k,hek⟩
  have getmem : ∀ p : ℕ, p.Prime → p ≠ 2 → p % 3 = 2 → p ∣ 5^d+1 → p ∈ S := by
    intro p hp hp2 hp3 hdiv
    have hmul := odd_factor (5^d) (2*k+1) ⟨k,rfl⟩
    have hsrc : p ∣ 1+5^n.factorization 5 := by
      rw [hek,pow_mul,add_comm]; exact hdiv.trans hmul
    have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp,dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h5n hsrc),h.2.ne'⟩
    have he := hres p hm hp3
    have hpos := fact_pos hm
    exact (hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  have pairs : ∃ p r : ℕ, p ≠ 5 ∧ r ≠ 5 ∧ p ≠ r ∧
      (p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 5^d+1) ∧
      (r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ 5^d+1) := by
    fin_cases hd
    · exact ⟨17,11489,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨41,9161,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨1973,20129,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨233,929,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨89,8009,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨317,41081,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨25997,52769,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨641,3137,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨18797,23369,by norm_num [Nat.dvd_iff_mod_eq_zero]⟩
    · exact ⟨53,89,by norm_num [Nat.dvd_iff_mod_eq_zero] <;> decide⟩
  obtain ⟨p,r,hp5,hr5,hpr,⟨hp,hp2,hp3,hdp⟩,hr,hr2,hr3,hdr⟩ := pairs
  have hsub : ({5,p,r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h5
    · exact getmem _ hp hp2 hp3 hdp
    · exact getmem _ hr hr2 hr3 hdr
  have hle := Finset.card_le_card hsub
  simp [Ne.symm hp5, Ne.symm hr5, hpr, hc] at hle

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B, fun n h S hS hc hna h3 he hl hsimple hres hz hcard hsrc h4 h5 => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have hfive := (hS 5).mp h5
  have h5n : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans hfive.2.2, hn⟩
  obtain ⟨t,m,hm,hem⟩ := Nat.exists_eq_two_pow_mul_odd (n := n.factorization 5) (by have := fact_pos h5n; omega)
  have he5 := hres 5 h5n (by decide)
  have ht : 1 ≤ t := by
    by_contra! H
    have : t = 0 := by omega
    rw [this, pow_zero, one_mul] at hem
    obtain ⟨u,hu⟩ := hm
    omega
  obtain ⟨q,hq,hq2,hq5,hord,hex⟩ := companion t
  have qsrc : q ∣ 1+5^n.factorization 5 := by
    rw [hem, add_comm]; exact hq5.trans (lift_odd_power _ _ _ hm)
  have qmem := Nat.mem_primeFactors.mpr
    ⟨hq, dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src h h5n qsrc), hn⟩
  have sieve := fun hc2 d hd => pair_from_five h hS h5 h5n hres hc2 (d := d) hd
  by_cases ho : Odd (n.factorization q)
  · have hq3 : q % 3 = 1 := by
      have hd := (Nat.mem_primeFactors.mp qmem).2.1
      have h3q : ¬ 3 ∣ q := fun hq' => h3 (hq'.trans hd)
      have hqmod : q % 3 ≠ 2 := by
        intro H
        have := hres q qmem H
        obtain ⟨u,hu⟩ := ho
        omega
      omega
    have hco : q+1 ∣ 2*n := by
      apply dvd_two_mul_of_src h qmem
      rw [add_comm 1]
      exact odd_factor _ _ ho
    have hhalf : (q+1)/2 ∣ n := by
      obtain ⟨u,hu⟩ := hq.odd_of_ne_two hq2
      obtain ⟨v,hv⟩ := hco
      exact ⟨v, by rw [hu] at hv ⊢; rw [show (2*u+1+1)/2 = u+1 by omega]; nlinarith only [hv]⟩
    exact (ha n h S hS hc hna h3 he hl hsimple hres hz hcard hsrc h4 h5 sieve
      t m q ht hm hem qmem hq5 hord hex ho hq3 hhalf).trans (le_max_left _ _)
  · obtain ⟨s,k,hk,hek⟩ := Nat.exists_eq_two_pow_mul_odd (n := n.factorization q) (by have := fact_pos qmem; omega)
    have hs : 1 ≤ s := by
      by_contra! H
      have : s = 0 := by omega
      rw [this, pow_zero, one_mul] at hek
      exact ho (hek ▸ hk)
    have hqe : 2 ≤ n.factorization q := by
      have := fact_pos qmem
      by_contra! H
      exact ho (by rw [show n.factorization q = 1 by omega]; decide)
    have hqS := (hS q).mpr ⟨hq,hq2,(hq.pow_dvd_iff_le_factorization hn).mpr hqe⟩
    obtain ⟨r,hr,hr2,hrq,hrord⟩ := second_prime hq hq2 hs
    have rsrc : r ∣ 1+q^n.factorization q := by
      rw [hek,add_comm]; exact hrq.trans (lift_odd_power _ _ _ hk)
    have rmem := Nat.mem_primeFactors.mpr
      ⟨hr,dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src h qmem rsrc),hn⟩
    exact (hb n h S hS hc hna h3 he hl hsimple hres hz hcard hsrc h4 h5 sieve
      t m q ht hm hem qmem hq5 hord hex hqS s k r hs hk hek rmem hrq hrord).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2
