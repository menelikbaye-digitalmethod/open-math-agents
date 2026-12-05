import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! The successor factors for multiplicity valuations 7 and 8 were located
using FactorDB. The certificates below check all arithmetic independently.
The witnesses at valuations 9 through 12 are from the team's finite sieve.
The two-prime cutoff is due to the argument recorded in PR 40060. -/
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 14379237889-1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^7189618944 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^4793079296 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^625184256 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^75283968 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^6747648 ≠ 1
    reduce_mod_char
    decide

private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_primality 2478250459649 (3 : ZMod 2478250459649) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2478250459649-1 = [2^9, 47^1, 241^1, 427327^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^1239125229824 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^52728733184 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^10283196928 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 427327)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^5799424 ≠ 1
    reduce_mod_char
    decide

private theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_primality 341114881 (11 : ZMod 341114881) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 341114881-1 = [2^16, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^170557440 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^113704960 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^68222976 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^983040 ≠ 1
    reduce_mod_char
    decide

private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 170557441-1 = [2^15, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^85278720 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^56852480 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^34111488 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^491520 ≠ 1
    reduce_mod_char
    decide

private theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_primality 730882049 (3 : ZMod 730882049) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 730882049-1 = [2^13, 13^1, 6863^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^365441024 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^56221696 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6863)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^106496 ≠ 1
    reduce_mod_char
    decide

private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

private theorem comp {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n) :
    p^n.factorization p+1 ∣ 2*n := by
  rw [← prod_eq_two_mul h, add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩)

private theorem liftPrime {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ 2*n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr hne).dvd_of_dvd_mul_left hd

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have := hp.factorization_pos_of_dvd h.2.ne' hd
  have := mt (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hn
  omega

private theorem seed {e k r : ℕ} (he : e % (2*k) = k) (hr : r ∣ 65537^k+1) :
    r ∣ 65537^e+1 := by
  have eqn := Nat.div_add_mod e (2*k)
  rw [he] at eqn
  have heq : k*(2*(e/(2*k))+1) = e := by
    calc
      _ = (2*k)*(e/(2*k))+k := by ring
      _ = e := eqn
  have ho : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow ((65537:ℕ)^k) 1
  rw [one_pow, ←pow_mul, heq] at hd
  exact hr.trans hd

private theorem order_class {p e : ℕ} (hp : p.Prime) (hbig : 2 < p)
    (high : 8192 ∣ e) (hd : p ∣ 65537^e+1) : p % 16384 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,rfl⟩ := high
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hh
  have hx : ((65537 : ZMod p)^m)^8192 = -1 := by
    rw [← pow_mul, Nat.mul_comm m]
    exact eq_neg_of_add_eq_zero_left hh
  have ho : orderOf ((65537 : ZMod p)^m) = 2^(13+1) :=
    orderOf_eq_prime_pow (p := 2) (n := 13)
      (by rw [show (2:ℕ)^13 = 8192 by decide, hx]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17.neg_one_ne_one hbig)
      (by rw [show (2:ℕ)^(13+1) = 8192*2 by decide,pow_mul,hx]; norm_num)
  have hn : (65537 : ZMod p)^m ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  obtain ⟨a,ha⟩ := ho ▸ ZMod.orderOf_dvd_card_sub_one hn
  omega

private theorem lift_twice {e k : ℕ} (hk : 0 < k) (hd : k ∣ e) (hm : e%(2*k) ≠ k) :
    2*k ∣ e := by
  obtain ⟨t,rfl⟩ := hd
  rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
  · exact ⟨u,by rw [hu]; ring⟩
  · exfalso
    apply hm
    rw [hu,show k*(2*u+1) = k+2*k*u by ring,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 1800000 in
private theorem low_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hF : 65537 ∣ n)
    (ban : ∀ q : ℕ, q.Prime → q < 2100 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) → ¬q ∣ n)
    (sat3 : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 5 → ¬3 ∣ p^n.factorization p+1)
    (sat5 : ¬5 ∣ 65537^n.factorization 65537+1)
    (hlo : ¬8192 ∣ n.factorization 65537) :
    ∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), p^2 ∣ n := by
  classical
  by_contra! no
  let e := n.factorization 65537
  have hf := comp hn (by norm_num : Nat.Prime 65537) hF
  have get {q k : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (he : e%(2*k)=k)
      (hr : q ∣ 65537^k+1) : q ∣ n :=
    liftPrime qp q2 ((seed he hr).trans hf)
  have next {p q : ℕ} (pp : p.Prime) (hp : p ∣ n) (ha : p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ))
      (qp : q.Prime) (q2 : q ≠ 2) (hd : q ∣ p+1) : q ∣ n := by
    have hc := comp hn pp hp
    rw [simple hn pp hp (no p ha),pow_one] at hc
    exact liftPrime qp q2 (hd.trans hc)

  have h0 : e%2 ≠ 1 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 11) (by decide) (k := 1) he (by decide +kernel)
    exact ban 11 (by norm_num : Nat.Prime 11) (by decide) (by decide) hd

  have h1 : e%4 ≠ 2 := by
    intro he

    exact sat5 (seed (k := 2) he (by decide))

  have h2 : e%8 ≠ 4 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 17) (by decide) (k := 4) he (by decide +kernel)
    exact ban 17 (by norm_num : Nat.Prime 17) (by decide) (by decide) hd

  have h3 : e%16 ≠ 8 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 257) (by decide) (k := 8) he (by decide +kernel)
    exact ban 257 (by norm_num : Nat.Prime 257) (by decide) (by decide) hd

  have h4 : e%32 ≠ 16 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 4365089) (by decide) (k := 16) he (by decide +kernel)
    have hd2 := next (by norm_num : Nat.Prime 4365089) hd (by decide) (by norm_num : Nat.Prime 17) (by decide) (by decide)
    exact ban 17 (by norm_num : Nat.Prime 17) (by decide) (by decide) hd2

  have h5 : e%64 ≠ 32 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 1409) (by decide) (k := 32) he (by decide +kernel)
    exact ban 1409 (by norm_num : Nat.Prime 1409) (by decide) (by decide) hd

  have h6 : e%128 ≠ 64 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 641) (by decide) (k := 64) he (by decide +kernel)
    exact ban 641 (by norm_num : Nat.Prime 641) (by decide) (by decide) hd

  have h7 : e%256 ≠ 128 := by
    intro he
    have hd := get prime_14379237889 (by decide) (k := 128) he (by decide +kernel)
    have hd2 := next prime_14379237889 hd (by decide) (by norm_num : Nat.Prime 83) (by decide) (by decide)
    exact ban 83 (by norm_num : Nat.Prime 83) (by decide) (by decide) hd2

  have h8 : e%512 ≠ 256 := by
    intro he
    have hd := get prime_2478250459649 (by decide) (k := 256) he (by decide +kernel)
    have hd2 := next prime_2478250459649 hd (by decide) (by norm_num : Nat.Prime 163) (by decide) (by decide)
    exact ban 163 (by norm_num : Nat.Prime 163) (by decide) (by decide) hd2

  have h9 : e%1024 ≠ 512 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 70657) (by decide) (k := 512) he (by decide +kernel)
    have hd2 := next (by norm_num : Nat.Prime 70657) hd (by decide) (by norm_num : Nat.Prime 103) (by decide) (by decide)
    exact ban 103 (by norm_num : Nat.Prime 103) (by decide) (by decide) hd2

  have h10 : e%2048 ≠ 1024 := by
    intro he
    have hd := get prime_341114881 (by decide) (k := 1024) he (by decide +kernel)
    have hd2 := next prime_341114881 hd (by decide) prime_170557441 (by decide) (by decide)
    have hd3 := next prime_170557441 hd2 (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide)
    exact ban 11 (by norm_num : Nat.Prime 11) (by decide) (by decide) hd3

  have h11 : e%4096 ≠ 2048 := by
    intro he
    have hd := get prime_730882049 (by decide) (k := 2048) he (by decide +kernel)
    have hb := sat3 730882049 prime_730882049 hd (by decide)
    rw [simple hn prime_730882049 hd (no _ (by decide)),pow_one] at hb
    exact hb (by decide)

  have h12 : e%8192 ≠ 4096 := by
    intro he
    have hd := get (by norm_num : Nat.Prime 4513793) (by decide) (k := 4096) he (by decide +kernel)
    have hb := sat3 4513793 (by norm_num : Nat.Prime 4513793) hd (by decide)
    rw [simple hn (by norm_num : Nat.Prime 4513793) hd (no _ (by decide)),pow_one] at hb
    exact hb (by decide)

  have d1 : 1 ∣ e := one_dvd _
  have d2 : 2 ∣ e := lift_twice (by decide) d1 h0
  have d4 : 4 ∣ e := lift_twice (by decide) d2 h1
  have d8 : 8 ∣ e := lift_twice (by decide) d4 h2
  have d16 : 16 ∣ e := lift_twice (by decide) d8 h3
  have d32 : 32 ∣ e := lift_twice (by decide) d16 h4
  have d64 : 64 ∣ e := lift_twice (by decide) d32 h5
  have d128 : 128 ∣ e := lift_twice (by decide) d64 h6
  have d256 : 256 ∣ e := lift_twice (by decide) d128 h7
  have d512 : 512 ∣ e := lift_twice (by decide) d256 h8
  have d1024 : 1024 ∣ e := lift_twice (by decide) d512 h9
  have d2048 : 2048 ∣ e := lift_twice (by decide) d1024 h10
  have d4096 : 4096 ∣ e := lift_twice (by decide) d2048 h11
  have d8192 : 8192 ∣ e := lift_twice (by decide) d4096 h12
  exact hlo d8192

private theorem noSmallOrder {p e : ℕ} (hp : p.Prime) (hd : p ∣ 65537^e+1)
    (hc : p%16384=1) : 65537 < p := by
  have hb := hp.two_le
  have hF : p ≠ 65537 := by
    rintro rfl
    have h0 : e ≠ 0 := by rintro rfl; norm_num at hd
    exact (by decide : ¬ (65537:ℕ) ∣ 1) <|
      (Nat.dvd_add_right (dvd_pow_self 65537 h0)).mp hd
  by_contra! hl
  have options : p=16385 ∨ p=32769 ∨ p=49153 ∨ p=65537 := by omega
  rcases options with rfl|rfl|rfl|rfl <;> first | exact hF rfl | norm_num at hp

private theorem three_of_large {S : Finset ℕ} {q : ℕ} (hf : 65537 ∈ S) (hq : q ∈ S)
    (hl : 65537 < q) (hy : 5001 / 5000 < ∏ z ∈ S, (1+5/(z:ℚ))) : 3 ≤ S.card := by
  classical
  have hne : (65537:ℕ) ≠ q := by omega
  have sub : {65537,q} ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hf
    · exact hq
  by_contra! hc
  have he : {65537,q} = S := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_pair hne]; omega)
  rw [←he,Finset.prod_pair hne] at hy
  have hpos : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb : (65537:ℚ) ≤ q := by exact_mod_cast hl.le
  have hle : (5:ℚ)/q ≤ 5/65537 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  linarith

private theorem lower_bound {n e p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (simpleP : n.factorization p=1)
    (res : p%49152=1) (high : 8192 ∣ e) (hd : p ∣ 65537^e+1)
    (ban : ∀ q : ℕ, q.Prime → q < 2100 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) → ¬q ∣ n) :
    1179649 ≤ p := by
  have component := comp hn hp hpn
  rw [simpleP,pow_one] at component
  have impossible {q : ℕ} (pq : q.Prime) (h2 : q ≠ 2) (hu : q<2100)
      (hb : ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607))
      (f : q ∣ p+1) : False := ban q pq hu hb (liftPrime pq h2 (f.trans component))
  by_contra! hlt
  have hp2 := hp.two_le
  have cases : p=49153 ∨ p=98305 ∨ p=147457 ∨ p=196609 ∨ p=245761 ∨ p=294913 ∨ p=344065 ∨ p=393217 ∨ p=442369 ∨ p=491521 ∨ p=540673 ∨ p=589825 ∨ p=638977 ∨ p=688129 ∨ p=737281 ∨ p=786433 ∨ p=835585 ∨ p=884737 ∨ p=933889 ∨ p=983041 ∨ p=1032193 ∨ p=1081345 ∨ p=1130497 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hp
  · norm_num at hp
  · exact impossible (q := 17) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain ⟨m,hm⟩ := high
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hh
    have neg : (65537 : ZMod 638977)^e = -1 := eq_neg_of_add_eq_zero_left hh
    have one : (65537 : ZMod 638977)^(39*8192) = 1 := by reduce_mod_char
    have eqn : e*39 = (39*8192)*m := by rw [hm]; ring
    have hpow : (1 : ZMod 638977) = (-1)^39 := by
      calc
        (1 : ZMod 638977) = ((65537 : ZMod 638977)^(39*8192))^m := by rw [one,one_pow]
        _ = (65537 : ZMod 638977)^(e*39) := by rw [eqn, ←pow_mul]
        _ = (-1)^39 := by rw [pow_mul,neg]
    exact (by decide : (1 : ZMod 638977) ≠ (-1)^39) hpow
  · norm_num at hp
  · exact impossible (q := 13) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact impossible (q := 11) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact impossible (q := 23) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · norm_num at hp
  · exact impossible (q := 37) (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem high_simple {n e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : e = n.factorization 65537) (high : 8192 ∣ e) (hF : 65537 ∣ n)
    (sat3 : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 5 → ¬3 ∣ p^n.factorization p+1)
    (ban : ∀ q : ℕ, q.Prime → q < 2100 →
      ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) → ¬q ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^e+1 → ¬p^2 ∣ n) :
    Squarefree (65537^e+1) ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^e+1 →
      p%49152=1 ∧ 1179649 ≤ p ∧ n.factorization p=1 := by
  have component := comp hn (by norm_num : Nat.Prime 65537) hF
  rw [←he] at component
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp hd
    by_cases h2 : p=2
    · subst p
      have hc : 65537^e ≡ 1 [MOD 4] := by
        simpa using (show 65537 ≡ 1 [MOD 4] by decide).pow e
      change 65537^e % 4 = 1 % 4 at hc
      omega
    · have hd' := hs p pp h2 ((dvd_mul_right p p).trans hd)
      have hc := (Nat.coprime_primes pp Nat.prime_two).mpr h2
      exact hd' ((hc.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hd.trans component))
  · intro p pp h2 hd
    have hh := pp.two_le
    have hc := order_class pp (lt_of_le_of_ne pp.two_le (Ne.symm h2)) high hd
    have hl := noSmallOrder pp hd hc
    have hp := liftPrime pp h2 (hd.trans component)
    have h1 := simple hn pp hp (hs p pp h2 hd)
    have h3 := sat3 p pp hp (by omega)
    rw [h1,pow_one] at h3
    have h3p : ¬3 ∣ p := fun hh => (by omega : 3 ≠ p)
      ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp hh)
    have r3 : p%3=1 := by omega
    have rem : p%49152=1 := (Nat.modEq_and_modEq_iff_modEq_mul
      (by decide : Nat.Coprime 16384 3)).mp (And.intro (show p ≡ 1 [MOD 16384] from hc)
        (show p ≡ 1 [MOD 3] from r3))
    exact ⟨rem, lower_bound hn pp hp h1 rem high hd ban, h1⟩

-- A named repeated prime is forced at one of the low exponent valuations.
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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), p^2 ∣ n) →
    padicValNat 2 n ≤ A

-- A repeated prime divides the Fermat component at high valuation.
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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ S, 65537 < p ∧ p%16384=1 ∧ p ∣ 65537^(n.factorization 65537)+1) →
    padicValNat 2 n ≤ A

-- All odd prime divisors of the Fermat component are simple.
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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → Squarefree (65537^(n.factorization 65537)+1) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 65537^(n.factorization 65537)+1 →
      p%49152=1 ∧ 1179649 ≤ p ∧ n.factorization p=1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF
  have fp : Nat.Prime 65537 := by norm_num
  have fd : 65537 ∣ n := (by decide : (65537:ℕ) ∣ 65537^2).trans hF
  have fm : 65537 ∈ S := (hS _).mpr ⟨fp,by decide,hF⟩
  have mem {p : ℕ} (pp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,hd,hn.2.ne'⟩
  have small {p : ℕ} (pp : p.Prime) (h2 : p ≠ 2) (hp : p < 128) : ¬p^2 ∣ n := by
    intro hd
    exact (not_le_of_gt hp) (hl p ((hS _).mpr ⟨pp,h2,hd⟩)).1
  have s3 := small (by decide : Nat.Prime 3) (by decide) (by decide)
  have s5 := small (by decide : Nat.Prime 5) (by decide) (by decide)
  have e5 := simple hn (by decide) h5 s5
  have e19 := simple hn (by decide) h19 (small (by decide) (by decide) (by decide))
  have sat3 (p : ℕ) (pp : p.Prime) (hd : p ∣ n) (hne : p ≠ 5) :
      ¬3 ∣ p^n.factorization p+1 :=
    collision hn (mem pp hd) (mem (by decide) h5) hne e5 (by decide) (by decide) s3 (by decide)
  have sat5 := collision hn (mem fp fd) (mem (by decide) h19) (by decide) e19
    (by decide : Nat.Prime 5) (by decide) s5 (by decide)
  have ban (q : ℕ) (pp : q.Prime) (hu : q < 2100)
      (hb : ¬(q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)) :
      ¬q ∣ n := fun hd => hb (hlist q pp hd hu)
  by_cases high : 8192 ∣ n.factorization 65537
  · by_cases occ : ∃ p ∈ S, p ∣ 65537^n.factorization 65537+1
    · obtain ⟨p,hm,hd⟩ := occ
      obtain ⟨pp,h2,-⟩ := (hS _).mp hm
      have hmin := pp.two_le
      have rc := order_class pp (lt_of_le_of_ne pp.two_le (Ne.symm h2)) high hd
      have hb := noSmallOrder pp hd rc
      have hbound := hB n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF high (three_of_large fm hm hb hy) ⟨p,hm,hb,rc,hd⟩
      exact hbound.trans ((le_max_left B C).trans (le_max_right _ _))
    · have hh := high_simple hn rfl high fd sat3 ban (fun p pp h2 hd hsq =>
          occ ⟨p,(hS p).mpr ⟨pp,h2,hsq⟩,hd⟩)
      have hbound := hC n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF high hh.1 hh.2
      exact hbound.trans ((le_max_right B C).trans (le_max_right _ _))
  · obtain ⟨p,hm,hs⟩ := low_exponent hn fd ban sat3 sat5 high
    have certificate : ∀ p ∈ ({4365089, 14379237889, 2478250459649, 70657, 341114881, 170557441, 730882049, 4513793} : Finset ℕ), Nat.Prime p ∧ 65537 < p := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        constructor <;> first | exact prime_14379237889 | exact prime_2478250459649 |
          exact prime_341114881 | exact prime_170557441 | exact prime_730882049 | norm_num
    obtain ⟨pp,hh⟩ := certificate p hm
    have hcard := three_of_large fm ((hS _).mpr ⟨pp,ne_of_gt (lt_trans (by decide : 2<65537) hh),hs⟩) hh hy
    exact (hA n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hlist h223 h607 h48 hy htwo h32 hF high hcard ⟨p,hm,hs⟩).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3
