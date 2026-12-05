import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

import Mathlib.NumberTheory.LucasPrimality

/-!
Seven repeated primes forced by the 17 component have no binary supply. At
each of them the odd-prime lifting formula gives exactly one more copy than
its valuation in the exponent at 17. Since its valuation in the whole
number is even, either the exponent at 17 contains it to odd multiplicity,
or an additional odd component contributes to odd multiplicity. Thus one
of these mechanisms occurs at four distinct specified primes. Separate
coprimality calculations also exclude seven named repeated primes from the
37 suppliers. The remaining primitive part of the 17 component contains
another repeated prime of order 11084 that cannot supply 17. Consequently
there are at least 45 repeated odd primes.

The unitary product identity and the source-count formulation come from
the merged ancestors, including the reduction by sarrazola in PR 56441.
-/

namespace OMA.Force17

private theorem residue_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    ((c : ℕ) : ZMod p) ≠ 1 := by
  intro eq
  apply h
  have eq' : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using eq
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp eq'

set_option maxRecDepth 8192 in
private theorem prime_151542184901 : Nat.Prime 151542184901 := by
  refine lucas_primality 151542184901 (2 : ZMod 151542184901) ?_ (fun q hq hd => ?_)
  · rw [show 151542184901 - 1 = 151542184900 from by norm_num]
    reduce_mod_char
  · have factors : 151542184901 - 1 = [2^2, 5^2, 277^1, 677^1, 8081^1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨x, hx, hd'⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (151542184901 - 1) / 2 = 75771092450 from by norm_num]
      have residue : (2 : ZMod 151542184901)^75771092450 = ((151542184900 : ℕ) : ZMod 151542184901) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (151542184901 - 1) / 5 = 30308436980 from by norm_num]
      have residue : (2 : ZMod 151542184901)^30308436980 = ((143612701469 : ℕ) : ZMod 151542184901) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (151542184901 - 1) / 277 = 547083700 from by norm_num]
      have residue : (2 : ZMod 151542184901)^547083700 = ((110534195121 : ℕ) : ZMod 151542184901) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (151542184901 - 1) / 677 = 223843700 from by norm_num]
      have residue : (2 : ZMod 151542184901)^223843700 = ((92366134750 : ℕ) : ZMod 151542184901) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (151542184901 - 1) / 8081 = 18752900 from by norm_num]
      have residue : (2 : ZMod 151542184901)^18752900 = ((33075656582 : ℕ) : ZMod 151542184901) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)

set_option maxRecDepth 8192 in
theorem prime_4678410332263673 : Nat.Prime 4678410332263673 := by
  refine lucas_primality 4678410332263673 (3 : ZMod 4678410332263673) ?_ (fun q hq hd => ?_)
  · rw [show 4678410332263673 - 1 = 4678410332263672 from by norm_num]
    reduce_mod_char
  · have factors : 4678410332263673 - 1 = [2^3, 17^1, 227^1, 151542184901^1].prod := by norm_num
    rw [factors] at hd
    obtain ⟨x, hx, hd'⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (4678410332263673 - 1) / 2 = 2339205166131836 from by norm_num]
      have residue : (3 : ZMod 4678410332263673)^2339205166131836 = ((4678410332263672 : ℕ) : ZMod 4678410332263673) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (4678410332263673 - 1) / 17 = 275200607780216 from by norm_num]
      have residue : (3 : ZMod 4678410332263673)^275200607780216 = ((4678410308126104 : ℕ) : ZMod 4678410332263673) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (4678410332263673 - 1) / 227 = 20609737146536 from by norm_num]
      have residue : (3 : ZMod 4678410332263673)^20609737146536 = ((2667746868443270 : ℕ) : ZMod 4678410332263673) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq prime_151542184901).mp (hq.dvd_of_dvd_pow hd')
      subst eq
      rw [show (4678410332263673 - 1) / 151542184901 = 30872 from by norm_num]
      have residue : (3 : ZMod 4678410332263673)^30872 = ((928871710357821 : ℕ) : ZMod 4678410332263673) := by
        push_cast
        reduce_mod_char
      rw [residue]
      exact residue_ne_one (by norm_num)

end OMA.Force17



namespace OMA.Force17

/-- Any odd prime divisor of the specified numerical factor belongs to the
prime support. In residue class two modulo three it has positive even
exponent, so its square divides the unitary perfect number. -/
private theorem repeated_from_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h17 : 17 ∈ n.primeFactors) (he : n.factorization 17 % 11084 = 5542)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    {p : ℕ} (pr : p.Prime) (p2 : p ≠ 2) (p3 : p % 3 = 2)
    (hd : p ∣ 1+17^5542) : p^2 ∣ n ∧ n.factorization p % 2 = 0 := by
  have hn0 := hn.2.ne'
  have root := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
    (z := 17) (e0 := 5542) he
  have component : 1+17^n.factorization 17 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h17
  have pd : p ∣ n := ((Nat.coprime_primes pr Nat.prime_two).2 p2).dvd_of_dvd_mul_left
    (hd.trans (root.trans component))
  have even := hpar p (Nat.mem_primeFactors.mpr ⟨pr,pd,hn0⟩) p3
  have pos := pr.factorization_pos_of_dvd hn0 pd
  exact ⟨(pr.pow_dvd_iff_le_factorization hn0).mpr (by omega),even⟩

/-- A square root of one modulo 17 cannot supply a factor of 17 when
the component exponent is even. -/
private theorem nonproducer {p e : ℕ} (hr : p^2 ≡ 1 [MOD 17]) (he : e%2 = 0) :
    ¬ 17 ∣ 1+p^e := by
  have de : e = 2*(e/2) := by omega
  have h : p^e ≡ 1 [MOD 17] := by
    rw [de, pow_mul]
    simpa using hr.pow (e/2)
  have h2 := (Nat.ModEq.refl 1).add h
  change (1+p^e)%17 = 2 at h2
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  omega

/-- These six extra factors are necessarily repeated. The four primes of
order 68, and the order-652 prime 18257, cannot feed 17 back. -/
theorem crown {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h17S : 17 ∈ S)
    (he : n.factorization 17 % 11084 = 5542)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) :
    ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆ S ∧
    ∀ p ∈ ({137,1361,18257,2698649,4678410332263673} : Finset ℕ),
      ¬17 ∣ 1+p^n.factorization p := by
  have hs := (hS 17).mp h17S
  have h17 := Nat.mem_primeFactors.mpr
    ⟨hs.1,(show 17 ∣ 17^2 by decide).trans hs.2.2,hn.2.ne'⟩
  have table : ∀ p ∈ ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ),
      p.Prime ∧ p ≠ 2 ∧ p%3 = 2 ∧ p ∣ 1+17^5542 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨?_, by decide, by decide, by decide +kernel⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4678410332263673
  have square (p : ℕ) (hp : p ∈ ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ)) :=
    let h := table p hp
    repeated_from_17 hn h17 he hpar h.1 h.2.1 h.2.2.1 h.2.2.2
  constructor
  · intro p hp
    exact (hS p).mpr ⟨(table p hp).1,(table p hp).2.1,(square p hp).1⟩
  · intro p hp
    have inclined : ({137,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆
      ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ) := by decide
    apply nonproducer _ (square p (inclined hp)).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end OMA.Force17

namespace OMA.Force17

private theorem prime_two_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r%3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => contradiction
  | prime p hp => exact ⟨p,hp,dvd_refl _,hm⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at hm
    have hc : a%3 = 2 ∨ b%3 = 2 := by
      have h1 := Nat.mod_lt a (by decide : 0 < 3)
      have h2 := Nat.mod_lt b (by decide : 0 < 3)
      interval_cases a%3 <;> interval_cases b%3 <;> simp_all
    rcases hc with h | h
    · obtain ⟨p,hp,hd,hp3⟩ := ha h
      exact ⟨p,hp,hd.trans (dvd_mul_right a b),hp3⟩
    · obtain ⟨p,hp,hd,hp3⟩ := hb h
      exact ⟨p,hp,hd.trans (dvd_mul_left b a),hp3⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The primitive part of the order-11084 factor has a second
prime that is two modulo three, apart from the known factor 354689. -/
theorem primitive_companion : ∃ r : ℕ, r.Prime ∧ r%3 = 2 ∧
    r ∣ 1+17^5542 ∧ orderOf (17 : ZMod r) = 11084 ∧ 11084 ∣ r-1 ∧
    r ∉ ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) := by
  let C : ℕ := ((17^5542+1)*(17^2+1)) /
    ((17^326+1)*(17^34+1)*354689)
  have res : C % 3 = 2 := by dsimp [C]; decide +kernel
  obtain ⟨r,hr,hrC,hr3⟩ := prime_two_mod_three res
  have d : r ∣ 1+17^5542 := hrC.trans (by dsimp [C]; decide +kernel)
  letI : Fact r.Prime := ⟨hr⟩
  have neg : (17 : ZMod r)^5542 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at h
    linear_combination h
  have skip (k : ℕ) (cop : C.Coprime (17^k-1)) : (17 : ZMod r)^k ≠ 1 := by
    intro h
    have cast : ((1 : ℕ) : ZMod r) = ((17^k : ℕ) : ZMod r) := by simpa using h.symm
    have dvd := (Nat.modEq_iff_dvd' (show 1 ≤ 17^k from Nat.one_le_pow _ _ (by decide))).mp
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp cast)
    exact hr.not_dvd_one (cop ▸ Nat.dvd_gcd hrC dvd)
  have ht : orderOf (17 : ZMod r) = 11084 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [show (11084 : ℕ) = 5542*2 by decide,pow_mul,neg]
      norm_num
    · intro p hp hd
      have part : p ∈ ({2,17,163} : Finset ℕ) := by
        have pf := Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
        rwa [show (11084 : ℕ).primeFactors = {2,17,163} by decide +kernel] at pf
      simp only [Finset.mem_insert,Finset.mem_singleton] at part
      rcases part with rfl | rfl | rfl <;> apply skip <;> dsimp [C] <;> decide +kernel
  have rn : r ∉ ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) := by
    intro he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact (by dsimp [C]; decide +kernel : ¬ _ ∣ C) hrC
  have nz : (17 : ZMod r) ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide)] at neg
    exact neg_ne_zero.mpr one_ne_zero neg.symm
  have ham := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  exact ⟨r,hr,hr3,d,ht,ht ▸ ham,rn⟩

end OMA.Force17

namespace OMA.Force17

theorem repeated_outsider {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (h17S : 17 ∈ S)
    (he : n.factorization 17 % 11084 = 5542)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) :
    ∃ r ∈ S, r ∉ ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) ∧
      r%3 = 2 ∧ orderOf (17 : ZMod r) = 11084 ∧ 11084 ∣ r-1 ∧ ¬17 ∣ 1+r^n.factorization r := by
  obtain ⟨r,hr,h3,hd,ord,div,miss⟩ := primitive_companion
  have pos := hr.two_le
  have hm : r ≡ 1 [MOD 17] := by
    obtain ⟨k,hk⟩ := div
    change r%17 = 1
    omega
  have hne : r ≠ 2 := by change r%17 = 1 at hm; omega
  have s := (hS 17).mp h17S
  have h17 := Nat.mem_primeFactors.mpr ⟨s.1,(show 17 ∣ 17^2 by decide).trans s.2.2,hn.2.ne'⟩
  obtain ⟨sq,even⟩ := repeated_from_17 hn h17 he hpar hr hne h3 hd
  exact ⟨r,(hS r).mpr ⟨hr,hne,sq⟩,miss,h3,ord,div,
    nonproducer (by simpa using hm.pow 2) even⟩

end OMA.Force17

namespace OMA.ForceSeventeen

theorem binary_miss_of_odd_period {p a u : ℕ} (hp : 2 < p) (ha : 4 ∣ a)
    (hu : Odd u) (period : (2 : ZMod p)^(4*u) = 1) : ¬p ∣ 2^a+1 := by
  intro hd
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have neg : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left h
  obtain ⟨k,hk⟩ := ha
  have hrotate : a*u = (4*u)*k := by rw [hk]; ring
  have pos : ((2 : ZMod p)^a)^u = 1 := by
    rw [← pow_mul,hrotate,pow_mul,period,one_pow]
  rw [neg,hu.neg_one_pow] at pos
  have two : ((2:ℕ):ZMod p) = 0 := by push_cast; linear_combination -pos
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff _ _).mp two)

theorem seven_binary_misses {a p : ℕ} (ha : 4 ∣ a)
    (hp : p ∈ ({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ)) :
    ¬p ∣ 2^a+1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply binary_miss_of_odd_period (u := 1) (by decide) ha (by decide)
    change (2 : ZMod 5)^4 = 1
    reduce_mod_char
  · apply binary_miss_of_odd_period (u := 7) (by decide) ha (by decide)
    change (2 : ZMod 29)^28 = 1
    reduce_mod_char
  · apply binary_miss_of_odd_period (u := 17) (by decide) ha (by decide)
    change (2 : ZMod 137)^68 = 1
    reduce_mod_char
  · apply binary_miss_of_odd_period (u := 163) (by decide) ha (by decide)
    change (2 : ZMod 653)^652 = 1
    reduce_mod_char
  · apply binary_miss_of_odd_period (u := 1141) (by decide) ha (by decide)
    change (2 : ZMod 18257)^4564 = 1
    reduce_mod_char
  · apply binary_miss_of_odd_period (u := 337331) (by decide) ha (by decide)
    change (2 : ZMod 2698649)^1349324 = 1
    reduce_mod_char
  · apply binary_miss_of_odd_period (u := 584801291532959) (by decide) ha (by decide)
    change (2 : ZMod 4678410332263673)^2339205166131836 = 1
    reduce_mod_char

theorem seven_binary_misses_mod_eight {a p : ℕ} (ha : a%8=4)
    (hp : p ∈ ({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ)) :
    ¬p ∣ 2^a+1 := seven_binary_misses (by omega) hp

end OMA.ForceSeventeen

namespace SeventeenValuation

theorem odd_multiple_valuation {p b d e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : 0 < d) (hr : e % (2*d) = d) (hpd : ¬ p ∣ d)
    (hdiv : p ∣ b^d+1) (hsq : ¬ p^2 ∣ b^d+1) :
    padicValNat p (b^e+1) = 1 + padicValNat p e := by
  let : Fact p.Prime := ⟨hp⟩
  let t := e/(2*d)
  let m := 2*t+1
  have he : e = d*m := by
    have h := Nat.mod_add_div e (2*d)
    rw [hr] at h
    dsimp [m,t]
    nlinarith
  have hm : Odd m := ⟨t, rfl⟩
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hb : ¬ p ∣ b^d := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hdiv)
  have h0 : b^d+1 ≠ 0 := by omega
  have base : padicValNat p (b^d+1) = 1 := by
    have low := (hp.pow_dvd_iff_le_factorization h0).mp
      (show p^1 ∣ b^d+1 by simpa using hdiv)
    have high : ¬ 2 ≤ (b^d+1).factorization p := fun v =>
      hsq ((hp.pow_dvd_iff_le_factorization h0).mpr v)
    rw [Nat.factorization_def _ hp] at low high
    omega
  have heval : padicValNat p e = padicValNat p m := by
    rw [he, padicValNat.mul hd.ne' hm0, padicValNat.eq_zero_of_not_dvd hpd, zero_add]
  have val := padicValNat.pow_add_pow (p:=p) (x:=b^d) (y:=1) ho hdiv hb hm
  simpa only [← pow_mul, ← he, one_pow, base, ← heval] using val

theorem component_valuation {p e : ℕ} (hp : p.Prime)
    (h : p ∈ ({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ))
    (hr : e % 11084 = 5542) :
    padicValNat p (17^e+1) = 1 + padicValNat p e := by
  apply odd_multiple_valuation (b:=17) (d:=5542) hp
  · exact hp.odd_of_ne_two (by fin_cases h <;> decide)
  · decide
  · exact hr
  · fin_cases h <;> decide
  · fin_cases h <;> decide +kernel
  · fin_cases h <;> decide +kernel

end SeventeenValuation

namespace OMA.RecipientParity

open Finset

/-- Exact accounting for the components other than the two distinguished bases.
    A recipient whose remaining budget is odd must have an odd contribution from one of them. -/
theorem outside_parity {n p b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : p.Prime) (p2 : p ≠ 2) (bmem : b ∈ n.primeFactors)
    (even : n.factorization p % 2 = 0) (miss : ¬p ∣ 2^(n.factorization 2)+1)
    (single : (1+b^(n.factorization b)).factorization p = 1+(n.factorization b).factorization p) :
    (n.factorization b).factorization p % 2 = 1 ∨
      ∃ r ∈ (n.primeFactors.erase b).erase 2, (1+r^n.factorization r).factorization p % 2 = 1 := by
  classical
  let f := fun r : ℕ => (1+r^n.factorization r).factorization p
  have balance : ∑ r ∈ n.primeFactors, f r = n.factorization p := by
    calc
      _ = (∏ r ∈ n.primeFactors, (1+r^n.factorization r)).factorization p :=
        (Nat.factorization_prod_apply (fun _ _ => by positivity)).symm
      _ = (2*n).factorization p := by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      _ = n.factorization p := by
        rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)), zero_add]
  have atTwo : f 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by simpa [Nat.add_comm] using miss)
  have atBase : f b = 1+(n.factorization b).factorization p := single
  by_contra! no
  have evenRest : Even (∑ r ∈ n.primeFactors.erase b, f r) := by
    apply Finset.even_sum _
    intro r hr
    by_cases r2 : r = 2
    · simp [r2, atTwo]
    · have hr' := no.2 r (Finset.mem_erase.mpr ⟨r2,hr⟩)
      rw [Nat.even_iff]
      change (1+r^n.factorization r).factorization p % 2 = 0
      omega
  have split := Finset.sum_erase_add (s := n.primeFactors) f bmem
  rw [balance, atBase] at split
  rw [Nat.even_iff] at evenRest
  omega

end OMA.RecipientParity

namespace OMA.ProducerCount

/-- Members of a certified nonproducing subset add to the lower bound supplied
by the disjoint set of producers. -/
theorem card_with_nonproducers {α : Type*} [DecidableEq α] {S T : Finset α}
    {P : α → Prop} [DecidablePred P] {k : ℕ} (producers : k ≤ (S.filter P).card)
    (sub : T ⊆ S) (excluded : ∀ q ∈ T, ¬ P q) : k + T.card ≤ S.card := by
  have inside : S.filter P ⊆ S \ T := by
    intro q hq
    obtain ⟨mem, yes⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_sdiff.mpr ⟨mem, fun h => excluded q h yes⟩
  have count := Finset.card_le_card inside
  have sum := Finset.card_sdiff_add_card_eq_card sub
  omega


end OMA.ProducerCount

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset
open Classical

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
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (S.filter (fun q => q ≠ 17 ∧ q ≠ 354689 ∧ 17 ∣ 1+q^n.factorization q)).card) →
    45 ≤ S.card → ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) ∧ r%3 = 2 ∧ orderOf (17 : ZMod r) = 11084 ∧ 11084 ∣ r-1 ∧ ¬17 ∣ 1+r^n.factorization r) →
    4 ≤ (({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ).filter (fun p => ((n.factorization 17).factorization p % 2 = 1))).card → padicValNat 2 n ≤ A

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
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (S.filter (fun q => q ≠ 17 ∧ q ≠ 354689 ∧ 17 ∣ 1+q^n.factorization q)).card) →
    45 ≤ S.card → ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) ∧ r%3 = 2 ∧ orderOf (17 : ZMod r) = 11084 ∧ 11084 ∣ r-1 ∧ ¬17 ∣ 1+r^n.factorization r) →
    4 ≤ (({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ).filter (fun p => (∃ r ∈ (n.primeFactors.erase 17).erase 2, (1+r^n.factorization r).factorization p % 2 = 1))).card → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS hsize hthin hthree heven hlarge hsimple hpar hinit hcount hsup
    hstr h17 hd17 hbig hstages horders hmiss hcross h5 h29 h37
  obtain ⟨crown,noSupply⟩ := OMA.Force17.crown hn S hS h17 hcross hpar
  have largeMem : 354689 ∈ S := (hS _).mpr ⟨by norm_num,by decide,hbig⟩
  have explicitSub : ({17,354689,137,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | hp
    · exact h17
    · exact largeMem
    · have incl : ({137,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆ ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ) := by decide
      exact crown (incl (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hp))
  have non : ∀ p ∈ ({17,354689,137,1361,18257,2698649,4678410332263673} : Finset ℕ), ¬ (p ≠ 17 ∧ p ≠ 354689 ∧ 17 ∣ 1+p^n.factorization p) := by
    intro p hp h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | hp
    · exact h.1 rfl
    · exact h.2.1 rfl
    · exact noSupply p (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hp) h.2.2
  have primitive : (∃ r ∈ S, r ∉ ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ) ∧ r%3 = 2 ∧ orderOf (17 : ZMod r) = 11084 ∧ 11084 ∣ r-1 ∧ ¬17 ∣ 1+r^n.factorization r) := OMA.Force17.repeated_outsider hn S hS h17 hcross hpar
  obtain ⟨r,rm,rnew,_,_,_,rno⟩ := OMA.Force17.repeated_outsider hn S hS h17 hcross hpar
  have rout : r ∉ ({17,354689,137,1361,18257,2698649,4678410332263673} : Finset ℕ) := fun hr => rnew ((by decide : ({17,354689,137,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆ ({5,17,29,137,653,1361,18257,354689,2698649,4678410332263673} : Finset ℕ)) hr)
  have rsub : insert r ({17,354689,137,1361,18257,2698649,4678410332263673} : Finset ℕ) ⊆ S := Finset.insert_subset rm explicitSub
  have rblocked : ∀ q ∈ insert r ({17,354689,137,1361,18257,2698649,4678410332263673} : Finset ℕ), ¬ (q≠17 ∧ q≠354689 ∧ 17 ∣ 1+q^n.factorization q) := by
    intro q hq h
    rcases Finset.mem_insert.mp hq with eq | mem
    · exact rno (eq ▸ h.2.2)
    · exact non q mem h
  have bound := OMA.ProducerCount.card_with_nonproducers h37 rsub rblocked
  rw [Finset.card_insert_of_notMem rout, show ({17,354689,137,1361,18257,2698649,4678410332263673} : Finset ℕ).card = 7 by decide] at bound
  have count45 : 45 ≤ S.card := bound
  have p17 := (hS 17).mp h17
  have m17 := Nat.mem_primeFactors.mpr ⟨p17.1,(by decide : 17 ∣ 17^2).trans p17.2.2,hn.2.ne'⟩
  let C := ({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ)
  have given (p : ℕ) (hp : p ∈ C) : p ∈ S := by
    change p ∈ ({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ) at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | hp
    · exact h5
    · exact h29
    · have incl : ({137,653,18257,2698649,4678410332263673} : Finset ℕ) ⊆ ({137,653,1361,18257,2698649,4678410332263673} : Finset ℕ) := by decide
      exact crown (incl (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hp))
  have cover : C ⊆ (C.filter (fun p => ((n.factorization 17).factorization p % 2 = 1))) ∪ (C.filter (fun p => (∃ r ∈ (n.primeFactors.erase 17).erase 2, (1+r^n.factorization r).factorization p % 2 = 1))) := by
    intro p hp
    obtain ⟨pr,p2,sq⟩ := (hS p).mp (given p hp)
    have m := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans sq,hn.2.ne'⟩
    have mods : p%3 = 2 := by
      change p ∈ ({5,29,137,653,18257,2698649,4678410332263673} : Finset ℕ) at hp
      fin_cases hp <;> decide
    have miss := OMA.ForceSeventeen.seven_binary_misses_mod_eight hstr hp
    have v := SeventeenValuation.component_valuation pr hp hcross
    have dichotomy := OMA.RecipientParity.outside_parity hn pr p2 m17
      (hpar p m mods) (by simpa only [Nat.factorization_def n Nat.prime_two] using miss)
      (by simpa only [Nat.factorization_def _ pr, Nat.add_comm 1 (17^_)] using v)
    exact dichotomy.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩))
      (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h⟩))
  have seven : C.card = 7 := by decide
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have left := hA n hn S hS hsize hthin hthree heven hlarge hsimple hpar hinit hcount hsup
    hstr h17 hd17 hbig hstages horders hmiss hcross h5 h29 h37 count45 crown primitive
  have right := hB n hn S hS hsize hthin hthree heven hlarge hsimple hpar hinit hcount hsup
    hstr h17 hd17 hbig hstages horders hmiss hcross h5 h29 h37 count45 crown primitive
  by_cases many : 4 ≤ (C.filter (fun p => ((n.factorization 17).factorization p % 2 = 1))).card
  · exact (left many).trans (le_max_left _ _)
  · exact (right (show 4 ≤ (C.filter (fun p => (∃ r ∈ (n.primeFactors.erase 17).erase 2, (1+r^n.factorization r).factorization p % 2 = 1))).card by omega)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
