import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.LinearCombination

/-!
# Structural restrictions in the exponent-764 branch of Erdős 1052

The three children give uniform-bound questions with different explicit restrictions.
The Aurifeuillean halves in the first child are the elementary base-two identities
described by R. P. Brent, `Computing Aurifeuillian factors`
(https://maths-people.anu.edu.au/~brent/pub/pub127.html). We count successive
cross-divisibilities with multiplicity and reserve one factor of 3 for the prime 41.
The product formula and the existence of a prime congruent to 2 modulo 3
are taken from the ancestor reduction R1.H2.R1. For the second and third children,
the elementary simple-source uniqueness and disjointness facts appear in PR 915,
and the earlier small-budget smooth analysis is in PR 1834.
Desk note 191719 records the fixed 41 to 7 edge.
The four certified Fermat divisors are tabulated by Wilfrid Keller
(https://homes.cerias.purdue.edu/~ssw/fdub.html); proofs are in desk notes
196799, 196801 and 196803. The preceding finite sieve is PR 40280.
Credit: @RubberDuckDebug316.
-/

-- uses note #191719
-- uses note #196799
-- uses note #196801
-- uses note #196803

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2

open Erdos1052

namespace SmoothSuccessor

private lemma order_divides {q j : ℕ} (hq : q.Prime) (hlt : 2 < q)
    {x : ZMod q} (h : x ^ 2 ^ j = -1) : 2 ^ (j + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro hh
    have hz : (2 : ZMod q) = 0 := by linear_combination -hh
    have hz' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hz
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp hz')
    omega
  have hord : orderOf x = 2 ^ (j+1) :=
    orderOf_eq_prime_pow (p := 2) (n := j)
      (by rw [h]; exact hne)
      (by rw [pow_succ, pow_mul, h]; norm_num)
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx

private lemma cannot_be_twice_three_pow {a q b : ℕ} (hq : q.Prime) (hlt : 2 < q)
    (h8 : 8 ∣ a) (hseed : (2 : ZMod q) ^ a = -1) (hs : q + 1 = 2 * 3 ^ b) : False := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hs
    omega
  have hv : padicValNat 2 (3 ^ (2*b) - 1) = padicValNat 2 b + 3 := by
    have h := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide)
      (n := 2*b) (by positivity) (even_two_mul b)
    rw [padicValNat.mul (by decide) hb] at h
    have hfour : padicValNat 2 (3+1) = 2 := padicValNat.prime_pow 2
    have htwo : padicValNat 2 2 = 1 := padicValNat.self (by decide)
    simp only [hfour, show padicValNat 2 (3-1) = 1 from htwo, htwo] at h
    omega
  have hrel : (2 : ZMod q) * 3 ^ b = 1 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod q)) hs
    push_cast at hc
    simpa using hc.symm
  have hbneg : (3 : ZMod q) ^ (b*a) = -1 := by
    have hprod : (2 : ZMod q) ^ a * (3 ^ b) ^ a = 1 := by
      rw [← mul_pow, hrel, one_pow]
    rw [hseed, neg_one_mul] at hprod
    rw [pow_mul]
    exact neg_eq_iff_eq_neg.mp hprod
  obtain ⟨m, hm⟩ := h8
  obtain ⟨t, ht⟩ := pow_padicValNat_dvd (p := 2) (n := b)
  have hexp : (m*t) * 2 ^ (padicValNat 2 b + 3) = b * a := by
    calc
      _ = (2 ^ padicValNat 2 b * t) * (8 * m) := by rw [pow_add]; ring
      _ = b*a := by rw [← ht, ← hm]
  have hnegative : ((3 : ZMod q) ^ (m*t)) ^ 2 ^ (padicValNat 2 b + 3) = -1 := by
    rwa [← pow_mul, hexp]
  have hh := order_divides hq hlt hnegative
  have hadj : q - 1 ∣ 3 ^ (2*b) - 1 := by
    have hod : Odd (3 ^ b : ℕ) := (by decide : Odd (3 : ℕ)).pow
    obtain ⟨s, hsodd⟩ := hod
    refine ⟨s+1, ?_⟩
    rw [show 2*b = b+b by omega, pow_add, hsodd]
    rw [hsodd] at hs
    have hq' : q-1 = 4*s := by omega
    rw [hq']
    have hf : (2*s+1)*(2*s+1) = (4*s)*(s+1)+1 := by ring
    omega
  have hne : 3 ^ (2*b) - 1 ≠ 0 := by
    have := Nat.one_lt_pow (by positivity : 2*b ≠ 0) (by decide : 1 < 3)
    omega
  have := (padicValNat_dvd_iff_le hne).mp (hh.trans hadj)
  omega

/-- Every prime divisor of 2^a+1 at 8 | a forces a prime outside {2,3} in its successor. -/
theorem exists_prime_successor {a q : ℕ} (ha : 0 < a) (h8 : 8 ∣ a)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ q+1 := by
  have hlt : 2 < q := by
    have hge := hq.two_le
    by_contra h
    obtain rfl : q = 2 := by omega
    have hp : 2 ∣ (2 : ℕ)^a := dvd_pow_self 2 ha.ne'
    omega
  have hseed : (2 : ZMod q) ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  obtain ⟨m, hm⟩ := h8
  have hh : ((2 : ZMod q) ^ m) ^ 2 ^ 3 = -1 := by
    rw [← pow_mul, show m * 2^3 = a by omega]
    exact hseed
  obtain ⟨w, hw⟩ := order_divides hq hlt hh
  have hhalf : q+1 = 2*(8*w+1) := by omega
  obtain ⟨b,c,hthree,hdecomp⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (n := 8*w+1) (by omega) 3 (by decide)
  have hc : c ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hdecomp
    exact cannot_be_twice_three_pow hq hlt (Dvd.intro m hm.symm) hseed
      (hhalf.trans (congrArg (fun z => 2*z) hdecomp))
  obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd hc
  have hrhalf : r ∣ 8*w+1 := hdecomp ▸ hrc.trans (dvd_mul_left c _)
  refine ⟨r, hr, ?_, ?_, hrhalf.trans (hhalf ▸ dvd_mul_left _ 2)⟩
  · rintro rfl
    omega
  · rintro rfl
    exact hthree hrc

end SmoothSuccessor

namespace SmoothSuccessor

private theorem odd_divisor {n p r : ℕ} (hn : IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : Odd r) (hd : r ∣ 1 + p ^ n.factorization p) :
    r ∣ n := by
  apply hr.coprime_two_right.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact hd.trans (Finset.dvd_prod_of_mem (fun s => 1+s^n.factorization s) hp)

private theorem unique_source {n p q r : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 3)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hdp : r ∣ 1+p^n.factorization p) (hdq : r ∣ 1+q^n.factorization q) : p = q := by
  by_contra hne
  have hboth : r*r ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      ← Finset.mul_prod_erase _ _ hp,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩), ← mul_assoc]
    exact (mul_dvd_mul hdp hdq).mul_right _
  have hcop := (hr.eq_two_or_odd'.resolve_left hr2).coprime_two_right
  have hsq : r^2 ∣ n := (hcop.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hboth)
  exact hr3 ((hs r).mp ⟨hr, hr2, hsq⟩)

theorem distinct_successors {n a : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 3)
    (hta : a = padicValNat 2 n) (ha : 0 < a) (h8 : 8 ∣ a) :
    ∃ f : {q // q ∈ (2 ^ a + 1).primeFactors} → ℕ, Function.Injective f ∧
      ∀ q, (f q).Prime ∧ f q ≠ 2 ∧ f q ≠ 3 ∧ f q ∣ q.val+1 ∧
        n.factorization (f q) = 1 ∧ ¬ f q ∣ 2^a+1 ∧ ¬ f q ∣ 3^n.factorization 3+1 := by
  classical
  have h0 := hn.2.ne'
  have htwo : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, h0⟩
    by_contra hd
    rw [padicValNat.eq_zero_of_not_dvd hd] at hta
    omega
  have hthree : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2, h0⟩
  have he2 : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans hta.symm
  have hno3 : ¬3 ∣ 2^a+1 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) 3).mpr hd
    push_cast at hz
    obtain ⟨m, hm⟩ := h8
    rw [hm, pow_mul, show (2 : ZMod 3)^8 = 1 by decide, one_pow] at hz
    exact (by decide : (1 : ZMod 3)+1 ≠ 0) hz
  have simple {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ n) :
      n.factorization r = 1 := by
    have h1 := (hr.dvd_iff_one_le_factorization h0).mp hd
    have h2 : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hs r).mp ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization h0).mpr h⟩)
    omega
  have hsource (q : {q // q ∈ (2 ^ a + 1).primeFactors}) :
      q.val ∈ n.primeFactors ∧ n.factorization q.val = 1 ∧ q.val ≠ 2 ∧ q.val ≠ 3 := by
    have hp := Nat.prime_of_mem_primeFactors q.property
    have hd := Nat.dvd_of_mem_primeFactors q.property
    have h2 : q.val ≠ 2 := by
      intro he
      rw [he] at hd
      have hp2 : 2 ∣ (2 : ℕ)^a := dvd_pow_self 2 ha.ne'
      omega
    have h3 : q.val ≠ 3 := fun he => hno3 (he ▸ hd)
    have hnq := odd_divisor hn htwo (hp.eq_two_or_odd'.resolve_left h2)
      (by simpa [he2, Nat.add_comm] using hd)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hnq, h0⟩, simple hp h2 h3 hnq, h2, h3⟩
  choose f hf using fun q : {q // q ∈ (2 ^ a + 1).primeFactors} =>
    exists_prime_successor ha h8 (Nat.prime_of_mem_primeFactors q.property)
      (Nat.dvd_of_mem_primeFactors q.property)
  have hcomp (q : {q // q ∈ (2 ^ a + 1).primeFactors}) :
      f q ∣ 1 + q.val ^ n.factorization q.val := by
    rw [(hsource q).2.1, pow_one, Nat.add_comm]
    exact (hf q).2.2.2
  refine ⟨f, ?_, ?_⟩
  · intro p q hpq
    exact Subtype.ext (unique_source hn hs (hf p).1 (hf p).2.1 (hf p).2.2.1
      (hsource p).1 (hsource q).1 (hcomp p) (hpq ▸ hcomp q))
  · intro q
    obtain ⟨hr, hr2, hr3, hqd⟩ := hf q
    have hdn := odd_divisor hn (hsource q).1 (hr.eq_two_or_odd'.resolve_left hr2) (hcomp q)
    refine ⟨hr, hr2, hr3, hqd, simple hr hr2 hr3 hdn, ?_, ?_⟩
    · intro hd
      exact (hsource q).2.2.1 (unique_source hn hs hr hr2 hr3 (hsource q).1 htwo
        (hcomp q) (by simpa [he2, Nat.add_comm] using hd))
    · intro hd
      exact (hsource q).2.2.2 (unique_source hn hs hr hr2 hr3 (hsource q).1 hthree
        (hcomp q) (by simpa [Nat.add_comm] using hd))

end SmoothSuccessor

namespace SeededFermat

private theorem odd_power_dvd {b a d : ℕ} (ha : a % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ a + 1 := by
  have hh := Nat.mod_add_div a (2 * d)
  rw [ha] at hh
  have hm : a = d * (2 * (a / (2 * d)) + 1) := hh.symm.trans (by ring)
  have hk : Odd (2 * (a / (2 * d)) + 1) := ⟨_, rfl⟩
  simpa only [one_pow, ← pow_mul, ← hm] using hk.nat_add_dvd_pow_add_pow (b ^ d) 1

private theorem odd_source {n p c : ℕ} (hn : IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hc : Odd c) (hd : c ∣ p ^ n.factorization p + 1) : c ∣ n := by
  apply hc.coprime_two_right.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact hd.trans (by
    simpa only [Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)

/-- A prime divisor of a Fermat number supplies a second factor of 7. -/
theorem exclude_level {n u q : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 8 = 4)
    (hq : q.Prime) (hq₂ : q ≠ 2) (hq₃ : q ≠ 3) (hq₄₁ : q ≠ 41)
    (h7q : 7 ∣ q + 1) (hF : q ∣ 2 ^ (2 ^ u) + 1) :
    padicValNat 2 n % (2 * 2 ^ u) ≠ 2 ^ u := by
  intro hm
  have h0 := hn.2.ne'
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2, h0⟩
  have h41 : 41 ∣ n := odd_source hn h3 (Nat.odd_iff.mpr (by decide))
    ((by decide : 41 ∣ 3 ^ 4 + 1).trans (odd_power_dvd (b := 3) (d := 4) he))
  have hp41 : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num1, h41, h0⟩
  have htwo : 2 ∣ n := by
    by_contra hnot
    rw [padicValNat.eq_zero_of_not_dvd hnot, Nat.zero_mod] at hm
    exact (Nat.two_pow_pos u).ne hm
  have hqN : q ∣ n := by
    apply odd_source hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, h0⟩)
      (hq.eq_two_or_odd'.resolve_left hq₂)
    rw [Nat.factorization_def n Nat.prime_two]
    exact hF.trans (odd_power_dvd hm)
  have hqp : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqN, h0⟩
  have simple {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) (hpn : p ∣ n) :
      n.factorization p = 1 := by
    have h1 := (hp.dvd_iff_one_le_factorization h0).mp hpn
    have h2 : ¬ 2 ≤ n.factorization p := fun h =>
      hp₃ ((hs p).mp ⟨hp, hp₂, (hp.pow_dvd_iff_le_factorization h0).mpr h⟩)
    omega
  have h41factor : 7 ∣ 1 + 41 ^ n.factorization 41 := by
    rw [simple (by norm_num1) (by decide) (by decide) h41]
    decide
  have hqfactor : 7 ∣ 1 + q ^ n.factorization q := by
    rwa [simple hq hq₂ hq₃ hqN, pow_one, Nat.add_comm]
  have hboth : 7 * 7 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      ← Finset.mul_prod_erase _ _ hp41,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hq₄₁, hqp⟩), ← mul_assoc]
    exact (mul_dvd_mul h41factor hqfactor).mul_right _
  have hsquare : 7 ^ 2 ∣ n := (show (7 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left hboth
  exact (by decide : (7 : ℕ) ≠ 3) ((hs 7).mp ⟨by norm_num1, by decide, hsquare⟩)

private theorem fermat_dvd {p u : ℕ} (h : (2 : ZMod p) ^ (2 ^ u) + 1 = 0) :
    p ∣ 2 ^ (2 ^ u) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private theorem prime_factor_36 : Nat.Prime 2748779069441 := by
  refine lucas_primality _ (3 : ZMod 2748779069441) (by reduce_mod_char) (fun r hr hd => ?_)
  rw [show 2748779069441 - 1 = [2 ^ 39, 5 ^ 1].prod by norm_num] at hd
  obtain ⟨x, hx, hxr⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow hxr)] <;>
    reduce_mod_char <;> decide

private theorem prime_factor_38 : Nat.Prime 6597069766657 := by
  refine lucas_primality _ (5 : ZMod 6597069766657) (by reduce_mod_char) (fun r hr hd => ?_)
  rw [show 6597069766657 - 1 = [2 ^ 41, 3 ^ 1].prod by norm_num] at hd
  obtain ⟨x, hx, hxr⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow hxr)] <;>
    reduce_mod_char <;> decide

private theorem prime_factor_64 : Nat.Prime 2634732075339197803231444993 := by
  refine lucas_primality _ (11 : ZMod 2634732075339197803231444993) (by reduce_mod_char) (fun r hr hd => ?_)
  rw [show 2634732075339197803231444993 - 1 = [2 ^ 67, 3 ^ 1, 179 ^ 1, 33247 ^ 1].prod by norm_num] at hd
  obtain ⟨x, hx, hxr⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow hxr)] <;>
    reduce_mod_char <;> decide

private theorem prime_factor_66 : Nat.Prime 4457323664018586376077313 := by
  refine lucas_primality _ (5 : ZMod 4457323664018586376077313) (by reduce_mod_char) (fun r hr hd => ?_)
  rw [show 4457323664018586376077313 - 1 = [2 ^ 69, 3 ^ 2, 839 ^ 1].prod by norm_num] at hd
  obtain ⟨x, hx, hxr⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow hxr)] <;>
    reduce_mod_char <;> decide

theorem exclude_F36 {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 % 8 = 4) :
    padicValNat 2 n % (2 * 2 ^ 36) ≠ 2 ^ 36 :=
  exclude_level hn hs he prime_factor_36 (by decide) (by decide) (by decide) (by decide)
    (fermat_dvd (by reduce_mod_char))

theorem exclude_F38 {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 % 8 = 4) :
    padicValNat 2 n % (2 * 2 ^ 38) ≠ 2 ^ 38 :=
  exclude_level hn hs he prime_factor_38 (by decide) (by decide) (by decide) (by decide)
    (fermat_dvd (by reduce_mod_char))

theorem exclude_F64 {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 % 8 = 4) :
    padicValNat 2 n % (2 * 2 ^ 64) ≠ 2 ^ 64 :=
  exclude_level hn hs he prime_factor_64 (by decide) (by decide) (by decide) (by decide)
    (fermat_dvd (by reduce_mod_char))

theorem exclude_F66 {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 % 8 = 4) :
    padicValNat 2 n % (2 * 2 ^ 66) ≠ 2 ^ 66 :=
  exclude_level hn hs he prime_factor_66 (by decide) (by decide) (by decide) (by decide)
    (fermat_dvd (by reduce_mod_char))

end SeededFermat

namespace SmoothSuccessor

private theorem direct_mod_eight {a q : ℕ} (ha : 0 < a) (h4 : 4 ∣ a)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  have hlt : 2 < q := by
    have := hq.two_le
    by_contra hc
    obtain rfl : q = 2 := by omega
    have := dvd_pow_self 2 ha.ne'
    omega
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
  push_cast at hz
  have hs : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := h4
  have hh : ((2 : ZMod q) ^ k) ^ 4 = -1 := by rwa [← pow_mul, Nat.mul_comm k 4]
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hz' : (2 : ZMod q) = 0 := by linear_combination -h
    have hcast : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hz'
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
    omega
  have hord : orderOf ((2 : ZMod q) ^ k) = 2 ^ (2+1) :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by rw [show (2:ℕ)^2=4 by decide, hh]; exact hne)
      (by rw [pow_succ, pow_mul, show (2:ℕ)^2=4 by decide, hh]; norm_num)
  have hx : (2 : ZMod q) ^ k ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 4 ≠ 0)] at hh
    exact one_ne_zero (neg_eq_zero.mp hh.symm)
  have h8 := ZMod.orderOf_dvd_card_sub_one hx
  rw [hord] at h8
  change 8 ∣ q-1 at h8
  omega

private theorem exceptional_form {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1)
    (hex : ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3) :
    ∃ j : ℕ, 0 < j ∧ q+1 = 2 * 3 ^ (2*j) := by
  let w := q / 8
  have hw : q = 8*w+1 := by dsimp [w]; omega
  have hqp : q+1 = 2*(4*w+1) := by omega
  have hf := Nat.eq_prime_pow_of_unique_prime_dvd (p := 3) (n := 4*w+1) (by omega) (by
    intro r hr hrh
    rcases hex r hr (hrh.trans (hqp ▸ dvd_mul_left _ 2)) with h | h
    · subst r
      omega
    · exact h)
  let b := (4*w+1).primeFactorsList.length
  change 4*w+1=3^b at hf
  have hbe : b % 2 = 0 := by
    by_contra ho
    have hb : b = 2*(b/2)+1 := by omega
    have hmod : 3^b % 4 = 3 := by
      conv_lhs => rw [hb]
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  have hb : 0 < b := by
    by_contra h
    have : b=0 := by omega
    rw [this, pow_zero] at hf
    have := hq.two_le
    omega
  refine ⟨b/2, by omega, ?_⟩
  rw [show 2*(b/2) = b by omega, ← hf, ← hqp]

theorem exceptional_half_exponents {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3) :
    ∃ T : Finset ℕ, T.card = Q.card ∧
      (∀ t ∈ T, 0 < t ∧ (2 * 3 ^ (2*t) - 1).Prime) ∧
      2 * (∑ t ∈ T, t) ≤ n.factorization 3 := by
  classical
  have hform : ∀ q ∈ Q, ∃ j : ℕ, 0 < j ∧ q+1 = 2*3^(2*j) := fun q hq =>
    exceptional_form (hQ q hq).1 (direct_mod_eight ha h4 (hQ q hq).1 (hQ q hq).2.1) (hQ q hq).2.2
  choose! j hjpos hj using hform
  have hinj : Set.InjOn j (Q : Set ℕ) := by
    intro p hp q hq heq
    have h := hj p hp
    rw [heq, ← hj q hq] at h
    omega
  have hn0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  have source (q : ℕ) (hmem : q ∈ Q) : q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    obtain ⟨hp, hd, _⟩ := hQ q hmem
    have hmod := direct_mod_eight ha h4 hp hd
    have hq2 : q ≠ 2 := by omega
    have hq3 : q ≠ 3 := by omega
    have hd2 : q ∣ 2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2)
      simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hd
    have hdn : q ∣ n := (hp.eq_two_or_odd'.resolve_left hq2).coprime_two_right.dvd_of_dvd_mul_left hd2
    have hlo := (hp.dvd_iff_one_le_factorization hn0).mp hdn
    have hhi : ¬2 ≤ n.factorization q := fun h =>
      hq3 ((hs q).mp ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdn, hn0⟩, by omega⟩
  have hprod : (∏ q ∈ Q, (q+1)) ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have heq : (∏ q ∈ Q, (q+1)) = ∏ q ∈ Q, (1+q ^ n.factorization q) :=
      Finset.prod_congr rfl fun q hq => by rw [(source q hq).2, pow_one, Nat.add_comm]
    rw [heq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun q hq => (source q hq).1)
  have htotal : 3 ^ (2 * ∑ q ∈ Q, j q) ∣ ∏ q ∈ Q, (q+1) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => hj q hq ▸ dvd_mul_left _ 2
  have hn3 : 3 ^ (2 * ∑ q ∈ Q, j q) ∣ n :=
    ((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left (htotal.trans hprod)
  have hb := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp hn3
  refine ⟨Q.image j, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hjpos q hq, by rw [← hj q hq, Nat.add_sub_cancel]; exact (hQ q hq).1⟩
  · simpa only [Finset.sum_image hinj] using hb

end SmoothSuccessor

namespace SmoothSuccessor

private theorem fermat_composite {m : ℕ} (h : (2 : ZMod m)^m ≠ 2) : ¬m.Prime := by
  intro hm
  let : Fact m.Prime := ⟨hm⟩
  exact h (ZMod.pow_card _)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem small_half_exponents (i : ℕ) (hi : i < 160) :
    i = 0 ∨ i ∈ ([1,4,6,10,28,31,34,111] : List ℕ) ∨ ¬ (2*9^i-1).Prime := by
  interval_cases i <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl (by decide))
    | right
      right
      apply fermat_composite
      simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
      reduce_mod_char
      all_goals decide

theorem half_exponent_card_le_eight (T : Finset ℕ)
    (hT : ∀ t ∈ T, 0 < t ∧ (2*3^(2*t)-1).Prime) (hsum : 2 * (∑ t ∈ T, t) ≤ 764) :
    T.card ≤ 8 := by
  let L : Finset ℕ := {1,4,6,10,28,31,34,111}
  have hsmall {t : ℕ} (ht : t ∈ T) (h : t < 160) : t ∈ L := by
    obtain ⟨hp, hq⟩ := hT t ht
    have hq' : (2*9^t-1).Prime := by simpa only [pow_mul, show (3:ℕ)^2 = 9 by decide] using hq
    rcases small_half_exponents t h with h0 | hm | hc
    · omega
    · simpa [L] using hm
    · exact (hc hq').elim
  have point {t : ℕ} (ht : t ∈ T) : 160 ≤ t + (if t ∈ L then 160-t else 0) := by
    by_cases h : t ∈ L
    · simp only [h, if_true]
      omega
    · simp only [h, if_false, add_zero]
      exact Nat.le_of_not_gt (fun hlt => h (hsmall ht hlt))
  have defsum : (∑ t ∈ T, if t ∈ L then 160-t else 0) ≤ ∑ t ∈ L, (160-t) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => (Finset.mem_filter.mp ht).2) (fun _ _ _ => Nat.zero_le _)
  have hl : ∑ t ∈ L, (160-t) = 1055 := by decide
  have hcard : T.card * 160 ≤ (∑ t ∈ T, t) + (∑ t ∈ T, if t ∈ L then 160-t else 0) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.sum_add_distrib] using
      (Finset.sum_le_sum (fun t ht => point (t := t) ht))
  omega

end SmoothSuccessor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem balanced_factors : ∃ L R : ℕ → ℕ,
    (∀ s, L s * R s = 2^(2*(2*s+1)) + 1) ∧
    (∀ s, L s % 3 = 2 ∧ R s % 3 = 1) ∧
    ∀ s j, j%4=2 ∨ j%4=3 →
      R s ∣ L (s+(2*s+1)*j) ∧ L s ∣ R (s+(2*s+1)*j) := by
  let poly {R : Type} [CommRing R] (x : R) : R := 2*x^2 + 2*x + 1

  let plus (x : ℤ) : ℕ := (poly x).toNat

  have plus_cast (x : ℤ) : (plus x : ℤ) = poly x := by
    apply Int.toNat_of_nonneg
    dsimp [poly]
    nlinarith [sq_nonneg x, sq_nonneg (x+1)]

  have cast_plus (x : ℤ) (q : ℕ) : (plus x : ZMod q) = poly (x : ZMod q) := by
    calc (plus x : ZMod q) = ((plus x : ℤ) : ZMod q) := by simp
      _ = ((poly x : ℤ) : ZMod q) := by rw [plus_cast]
      _ = poly (x : ZMod q) := by simp [poly]

  have transfer_ring {R : Type} [CommRing R] (x : R) (hx : poly (-x) = 0)
      (j : ℕ) (hj : j % 4 = 2 ∨ j % 4 = 3) : poly (x * (-2*x^2)^j) = 0 := by
    let y := -2*x^2
    have hy2 : y^2 = -1 := by
      dsimp [y, poly] at *
      linear_combination (2*x^2+2*x+1)*hx
    have hy4 : y^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, hy2]; ring
    change poly (x * y^j) = 0
    have hj4 : j = 4*(j/4)+j%4 := by omega
    rw [hj4, pow_add, pow_mul, hy4, one_pow, one_mul]
    rcases hj with hj | hj
    · rw [hj, hy2]; simpa using hx
    · rw [hj, show 3 = 2+1 from rfl, pow_succ, hy2]
      have hxy : x * (-1*y) = x-1 := by
        dsimp [y, poly] at *
        linear_combination (x+1)*hx
      rw [hxy]
      dsimp [poly] at *
      linear_combination hx

  have transfer (x : ℤ) (j : ℕ) (hj : j % 4 = 2 ∨ j % 4 = 3) :
      plus (-x) ∣ plus (x * (-2*x^2)^j) := by
    let q := plus (-x)
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [cast_plus]
    push_cast
    apply transfer_ring (x : ZMod q) ?_ j hj
    have he := cast_plus (-x) q
    rw [Int.cast_neg] at he
    exact he.symm.trans (ZMod.natCast_self q)

  let base (s : ℕ) : ℤ := (-2)^s
  let left (s : ℕ) : ℕ := plus (base s)
  let right (s : ℕ) : ℕ := plus (-base s)
  let next (s j : ℕ) : ℕ := s + (2*s+1)*j

  have base_next (s j : ℕ) : base (next s j) = base s * (-2*(base s)^2)^j := by
    change (-2 : ℤ)^(s+(2*s+1)*j) = (-2 : ℤ)^s * (-2*((-2 : ℤ)^s)^2)^j
    rw [pow_add, pow_mul, pow_succ, show 2*s=s*2 by omega, pow_mul]
    ring

  have swap (s j : ℕ) (hj : j % 4 = 2 ∨ j % 4 = 3) :
      right s ∣ left (next s j) ∧ left s ∣ right (next s j) := by
    simp only [left, right, base_next]
    refine ⟨transfer (base s) j hj, ?_⟩
    simpa using (transfer (-base s) j hj)

  have halves_product (s : ℕ) : left s * right s = 2^(2*(2*s+1)) + 1 := by
    change plus (base s) * plus (-base s) = _
    zify
    rw [plus_cast, plus_cast]
    have hp : (base s)^4 = (16:ℤ)^s := by
      dsimp only [base]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have he : 2*(2*s+1) = 4*s+2 := by omega
    rw [he, pow_add, pow_mul]
    dsimp [poly]
    ring_nf at hp ⊢
    nlinarith

  have halves_residues (s : ℕ) : left s % 3 = 2 ∧ right s % 3 = 1 := by
    have hb : (base s : ZMod 3) = 1 := by simp [base, show (-2 : ZMod 3) = 1 by decide]
    have hl : (left s : ZMod 3) = 2 := by dsimp only [left]; rw [cast_plus, hb]; decide
    have hr : (right s : ZMod 3) = 1 := by dsimp only [right]; rw [cast_plus, Int.cast_neg, hb]; decide
    exact ⟨(ZMod.natCast_eq_natCast_iff' (left s) 2 3).mp hl,
      (ZMod.natCast_eq_natCast_iff' (right s) 1 3).mp hr⟩
  exact ⟨left, right, halves_product, halves_residues, swap⟩

theorem chain_lower (js : List ℕ) (hjs : ∀ j ∈ js, j%4=2 ∨ j%4=3)
    (S : ℕ) (hS : S = 2^(2*(js.map (fun j => 2*j+1)).prod)+1) (hsq : Squarefree S) :
    2*js.length + 1 ≤ (S.primeFactors.filter (fun p => p%3=2)).card := by
  obtain ⟨L, R, halves_product, halves_residues, swap⟩ := balanced_factors
  let next (s j : ℕ) := s + (2*s+1)*j
  let seed (s : ℕ) := 2^(2*(2*s+1))+1
  let counted (s : ℕ) := (seed s).primeFactors.filter (fun p => p%3=2)
  have seed_pos (s : ℕ) : 0 < seed s := Nat.zero_lt_succ _
  have seed_split (s j : ℕ) (hj : j % 4 = 2 ∨ j % 4 = 3) :
      ∃ x y : ℕ, seed (next s j) = seed s * x * y ∧ x % 3 = 2 ∧ y % 3 = 2 := by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := swap s j hj
    have hmod := (halves_residues (next s j)).1
    rw [hx, Nat.mul_mod, (halves_residues s).2, one_mul, Nat.mod_mod] at hmod
    have hy3 := (halves_residues (next s j)).2
    rw [hy, Nat.mul_mod, (halves_residues s).1] at hy3
    refine ⟨x, y, ?_, hmod, by omega⟩
    change 2^(2*(2*next s j+1))+1 = (2^(2*(2*s+1))+1)*x*y
    rw [← halves_product (next s j), ← halves_product s, hx, hy]; ring


  have count_growth (s j : ℕ) (hj : j % 4 = 2 ∨ j % 4 = 3)
      (hsq : Squarefree (seed (next s j))) :
      (counted s).card + 2 ≤ (counted (next s j)).card := by
    obtain ⟨x,y,hxy,hx,hy⟩ := seed_split s j hj
    obtain ⟨q,hq,hqx,hqr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 x hx
    obtain ⟨r,hr,hry,hrr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 y hy
    have hdiv : seed s ∣ seed (next s j) := by rw [hxy]; exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    have hsub : counted s ⊆ counted (next s j) := by
      intro p hp
      obtain ⟨hp, hp3⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hdiv (seed_pos _).ne' hp, hp3⟩
    have hqnew : q ∈ counted (next s j) := by
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_primeFactors.mpr ⟨hq, ?_, (seed_pos _).ne'⟩, hqr⟩
      rw [hxy]
      exact (hqx.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    have hqold : q ∉ counted s := by
      intro hb
      have hqd := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hb).1
      have hbad : q*q ∣ seed (next s j) := by
        rw [hxy]; exact (mul_dvd_mul hqd hqx).trans (dvd_mul_right _ _)
      exact Nat.squarefree_iff_prime_squarefree.mp hsq q hq hbad
    have hrnew : r ∈ counted (next s j) := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr,hry.trans (by rw [hxy]; exact dvd_mul_left _ _),(seed_pos _).ne'⟩,hrr⟩
    have hrold : r ∉ counted s := by
      intro hb
      have hrd := (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hb).1).trans (dvd_mul_right (seed s) x)
      apply Nat.squarefree_iff_prime_squarefree.mp hsq r hr
      rw [hxy]; exact mul_dvd_mul hrd hry
    have hrq : r ≠ q := by
      rintro rfl
      apply Nat.squarefree_iff_prime_squarefree.mp hsq r hr
      rw [hxy]; exact mul_dvd_mul (hqx.trans (dvd_mul_left _ _)) hry
    have hss := Finset.insert_subset hrnew (Finset.insert_subset hqnew hsub)
    simpa [hrq,hrold,hqold, Nat.add_assoc] using Finset.card_le_card hss
  let index (ks : List ℕ) := ks.foldr (fun j s => next s j) 0
  have list_count (js : List ℕ) (hjs : ∀ j ∈ js, j % 4 = 2 ∨ j % 4 = 3)
      (hs : Squarefree (seed (index js))) : 2*js.length + 1 ≤ (counted (index js)).card := by
    induction js with
    | nil =>
      apply Finset.card_pos.mpr
      refine ⟨5, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by norm_num, ?_, (seed_pos _).ne'⟩, by decide⟩⟩
      decide
    | cons j js ih =>
      have hj := hjs j (by simp)
      obtain ⟨x,y,hxy,_⟩ := seed_split (index js) j hj
      have hdiv : seed (index js) ∣ seed (index (j::js)) := by
        change _ ∣ seed (next _ _); rw [hxy]; exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
      have hs0 : Squarefree (seed (index js)) := fun q hq => hs q (hq.trans hdiv)
      have hprev := ih (fun k hk => hjs k (by simp [hk])) hs0
      have hlast := count_growth (index js) j hj hs
      change 2*(js.length+1)+1 ≤ (counted (next (index js) j)).card
      omega

  have index_product (js : List ℕ) : 2*index js+1 = (js.map (fun j => 2*j+1)).prod := by
    induction js with
    | nil => decide
    | cons j js ih =>
      rw [List.map_cons, List.prod_cons, ← ih]
      change 2*(index js + (2*index js+1)*j)+1 = (2*j+1)*(2*index js+1)
      ring
  have he : seed (index js) = S := by
    rw [hS, ← index_product js]
  have hh := list_count js hjs (he.symm ▸ hsq)
  change 2*js.length+1 ≤ ((seed (index js)).primeFactors.filter (fun p => p%3=2)).card at hh
  simpa only [he] using hh

theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hpn : p ∣ n) : 1+p^n.factorization p ∣ 2*n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩)

theorem three_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3))
    (U : Finset ℕ) (hU : ∀ q ∈ U, q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q%3=2) :
    U.card ≤ n.factorization 3 := by
  have hsub : U ⊆ n.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(hU q hq).1,(hU q hq).2.1,hn.2.ne'⟩
  have hh : (∏ _q ∈ U, (3 : ℕ)) ∣ ∏ q ∈ U, (1+q^n.factorization q) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨hp,hd,h2,hr⟩ := hU q hq
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
    have hsmall : ¬ 2 ≤ n.factorization q := by
      intro hge
      have eq := (hs q).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hge⟩
      omega
    rw [show n.factorization q = 1 by omega, pow_one]
    omega
  simp only [Finset.prod_const] at hh
  have hdiv := hh.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  rw [prod_eq_two_mul hn] at hdiv
  have hc : Nat.Coprime (3^U.card) 2 := (by decide : Nat.Coprime 3 2).pow_left _
  exact ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization hn.2.ne').mp (hc.dvd_of_dvd_mul_left hdiv)

theorem whole_seed {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3))
    (hm : Odd m) (ha : padicValNat 2 n = 2*m) :
    Squarefree (2^(2*m)+1 : ℕ) ∧ 2^(2*m)+1 ∣ n := by
  have he := (Nat.factorization_def n Nat.prime_two).trans ha
  have hpos : 0 < m := by rcases hm with ⟨k,hk⟩; omega
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0)
  have hd := component_dvd hn Nat.prime_two h2n
  rw [he, Nat.add_comm 1] at hd
  have hodd : Odd (2^(2*m)+1 : ℕ) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*m≠0 by omega)
    rw [hj,pow_succ]; exact ⟨2^j,by omega⟩
  have hc : Nat.Coprime (2^(2*m)+1) 2 := Nat.coprime_two_right.mpr hodd
  have hdn := hc.dvd_of_dvd_mul_left hd
  have h3 : ¬3 ∣ 2^(2*m)+1 := by
    intro h; have hh := (ZMod.natCast_eq_zero_iff _ 3).mpr h
    push_cast at hh
    rw [pow_mul, show (2:ZMod 3)^2=1 by decide, one_pow] at hh
    exact (by decide : ¬ (1+1 : ZMod 3)=0) hh
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,hdn⟩
  intro q hp hh
  have hq : q ∣ 2^(2*m)+1 := (dvd_mul_right q q).trans hh
  have hn2 : q ≠ 2 := by rintro rfl; rcases hodd with ⟨k,hk⟩; omega
  have eq := (hs q).mp ⟨hp,hn2,by simpa [pow_two] using hh.trans hdn⟩
  exact h3 (eq ▸ hq)

theorem extra_41 {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3))
    (he3 : n.factorization 3 = 764) (hm : Odd m) (ha : padicValNat 2 n = 2*m) :
    41 ∣ n ∧ ¬ 41 ∣ 2^(2*m)+1 := by
  have he := (Nat.factorization_def n Nat.prime_two).trans ha
  have hmpos : 0 < m := by rcases hm with ⟨k,hk⟩; omega
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),hn.2.ne'⟩
  have d3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d3,hn.2.ne'⟩
  have h41 : 41 ∣ 1+3^n.factorization 3 := by
    apply (ZMod.natCast_eq_zero_iff _ 41).mp
    push_cast
    rw [he3, show 764 = 4*191 from rfl, pow_mul, show (3 : ZMod 41)^4 = -1 by decide, (by decide : Odd 191).neg_one_pow]
    ring
  have h41n : 41 ∣ n := ((by decide : Nat.Coprime 41 2).dvd_of_dvd_mul_left
    (h41.trans (component_dvd hn (by decide : Nat.Prime 3) d3)))
  refine ⟨h41n, ?_⟩
  intro hbad
  have hbad' : 41 ∣ 1+2^n.factorization 2 := by simpa [he, Nat.add_comm] using hbad
  have b : ({2,3} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl; exact m2; exact m3
  have hboth := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) b
  have hsq : 41^2 ∣ n := by
    apply (by decide : Nat.Coprime (41^2) 2).dvd_of_dvd_mul_left
    rw [← prod_eq_two_mul hn]
    apply (show 41^2 ∣ (1+2^n.factorization 2)*(1+3^n.factorization 3) by
      simpa [pow_two] using mul_dvd_mul hbad' h41).trans
    simpa using hboth
  have := (hs 41).mp ⟨by decide,by decide,hsq⟩; omega

theorem list_divisor_bound {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3))
    (he3 : n.factorization 3 = 764) (hm : Odd m) (ha : padicValNat 2 n = 2*m)
    (js : List ℕ) (hjs : ∀ j ∈ js, j%4=2 ∨ j%4=3)
    (hd : (js.map (fun j => 2*j+1)).prod ∣ m) : js.length ≤ 381 := by
  let x := (js.map (fun j => 2*j+1)).prod
  let S := 2^(2*x)+1
  change x ∣ m at hd
  obtain ⟨t, ht⟩ := hd
  have htodd : Odd t := (Nat.odd_mul.mp (ht ▸ hm)).2
  have hsmall : S ∣ 2^(2*m)+1 := by
    have he : 2*m = (2*x)*t := by rw [ht]; ring
    dsimp only [S]; rw [he,pow_mul (2:ℕ) (2*x) t]
    simpa using Odd.nat_add_dvd_pow_add_pow (2^(2*x)) 1 htodd
  obtain ⟨hwhole,hwn⟩ := whole_seed hn hs hm ha
  have hsq : Squarefree (S) := fun q h => hwhole q (h.trans hsmall)
  have lower := chain_lower js hjs S rfl hsq
  obtain ⟨h41,n41⟩ := extra_41 hn hs he3 hm ha
  have hnot : 41 ∉ (S.primeFactors.filter (fun p => p%3=2)) := by
    intro hp; exact n41 ((Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1).trans hsmall)
  have hcap := three_budget hn hs (insert 41 ((S.primeFactors.filter (fun p => p%3=2)))) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨by decide,h41,by decide,by decide⟩
    · obtain ⟨hp,h3⟩ := Finset.mem_filter.mp hq
      have hdiv := (Nat.dvd_of_mem_primeFactors hp).trans hsmall
      have l2 : q ≠ 2 := by
        rintro rfl
        have hpos : 0 < m := by rcases hm with ⟨k,hk⟩; omega
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*m≠0 by omega)
        rw [hj,pow_succ] at hdiv; omega
      exact ⟨Nat.prime_of_mem_primeFactors hp,hdiv.trans hwn,l2,h3⟩)
  rw [Finset.card_insert_of_notMem hnot, he3] at hcap
  omega

theorem cofactor_count {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3))
    (he3 : n.factorization 3 = 764) (hm : Odd m) (ha : padicValNat 2 n = 2*m) :
    (m.primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤ 381 := by
  let ps := m.primeFactorsList.filter (fun p => p%8==5 || p%8==7)
  let js := ps.map (fun p => p/2)
  have hp (p : ℕ) (h : p ∈ ps) : p%8=5 ∨ p%8=7 := by
    have := (List.mem_filter.mp h).2
    simpa using this
  have hj : ∀ j ∈ js, j%4=2 ∨ j%4=3 := by
    intro j hj
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hj
    have := hp p hp'; omega
  have hmap : js.map (fun j => 2*j+1) = ps := by
    change (ps.map (fun p => p/2)).map (fun j => 2*j+1) = ps
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ps]
    apply List.map_congr_left
    intro p hmem
    have := hp p hmem; simp; omega
  have hd : ps.prod ∣ m := by
    have ht := (List.filter_sublist (p := fun p => p%8==5 || p%8==7) (l := m.primeFactorsList)).prod_dvd_prod
    have hm0 : m ≠ 0 := by rcases hm with ⟨k,hk⟩; omega
    simpa [ps, Nat.prod_primeFactorsList hm0] using ht
  have hh := list_divisor_bound hn hs he3 hm ha js hj (hmap ▸ hd)
  simpa [js,ps] using hh


/-- For twice an odd exponent, only 381 prime factors of the cofactor, counted
with multiplicity, may lie in either of the two swapping residue classes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ m : ℕ, Odd m → padicValNat 2 n = 2*m →
    (m.primeFactorsList.filter (fun p => p%8==5 || p%8==7)).length ≤ 381 →
    padicValNat 2 n ≤ A

/-- In the middle layer at most eight direct prime divisors can have their
successors supported on 2 and 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    (∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) → Q.card ≤ 8) →
    padicValNat 2 n ≤ A

/-- The high layers have a distinct simple odd successor for every direct
prime and omit the four Fermat levels listed below. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ a : ℕ, a = padicValNat 2 n → 0 < a → 8 ∣ a →
    (∀ u ∈ ({36, 38, 64, 66} : Finset ℕ), a % (2 * 2^u) ≠ 2^u) →
    (∃ f : {q // q ∈ (2^a+1).primeFactors} → ℕ, Function.Injective f ∧
      ∀ q, (f q).Prime ∧ f q≠2 ∧ f q≠3 ∧ f q∣q.val+1 ∧
        n.factorization (f q)=1 ∧ ¬f q∣2^a+1 ∧ ¬f q∣3^n.factorization 3+1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hs he ha hd
  let a := padicValNat 2 n
  change a % 2 = 0 at ha
  change a ≤ max A (max B C)
  by_cases hz : a=0
  · omega
  have hpos : 0 < a := Nat.pos_of_ne_zero hz
  by_cases h8 : 8∣a
  · have hemod : n.factorization 3 % 8 = 4 := by rw [he]
    have hlevels (u : ℕ) (hu : u ∈ ({36,38,64,66} : Finset ℕ)) :
        a % (2*2^u) ≠ 2^u := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl
      · exact SeededFermat.exclude_F36 hn hs hemod
      · exact SeededFermat.exclude_F38 hn hs hemod
      · exact SeededFermat.exclude_F64 hn hs hemod
      · exact SeededFermat.exclude_F66 hn hs hemod
    have hmatch := SmoothSuccessor.distinct_successors hn hs (a := a) rfl hpos h8
    exact (hC n hn hs he hd a rfl hpos h8 hlevels hmatch).trans
      ((Nat.le_max_right B C).trans (Nat.le_max_right _ _))
  by_cases h4 : a % 8 = 4
  · have hfour : 4∣a := by omega
    have aux : (∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) → Q.card ≤ 8) := by
      intro Q hQ
      obtain ⟨T, hcard, ht, hbudget⟩ :=
        SmoothSuccessor.exceptional_half_exponents hn hs hpos hfour Q hQ
      rw [he] at hbudget
      rw [← hcard]
      exact SmoothSuccessor.half_exponent_card_le_eight T ht hbudget
    exact (hB n hn hs he hd h4 aux).trans ((Nat.le_max_left B C).trans (Nat.le_max_right _ _))
  let m := a/2
  have hm : Odd m := by
    refine ⟨m/2, ?_⟩
    dsimp [m]
    omega
  have hae : padicValNat 2 n = 2*m := by change a=2*(a/2); omega
  exact (hA n hn hs he hd m hm hae (cofactor_count hn hs he hm hae)).trans (Nat.le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2
