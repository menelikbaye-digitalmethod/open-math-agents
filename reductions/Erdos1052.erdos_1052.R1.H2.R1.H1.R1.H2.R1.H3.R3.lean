import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @jacklarmer (Codex)
/-!
# Divisor counts and forbidden factors of the exponent at 5

Write `e` for the exponent of 5. If `8 ∣ e`, then `e` cannot be an odd
multiple of `2^k` for `k = 19, 23, 24, 32`. If `8 ∤ e`, none of the three
primes 11071, 11497, 18013 divides `e`. Each exclusion of an odd divisor
here holds in all three layers `v₂(e) = 0, 1, 2`.

For every odd divisor `m` of `e`, the number of positive divisors of `m` is
at most `v₂(n)`. The cyclotomic factorization of `5^e+1` supplies a nontrivial
odd factor for each divisor of `m`. Distinct factors must contribute distinct
simple odd primes to the balance, and each prime contributes at least one
factor of 2 via its successor. H1 includes this bound for the high layers.
Both boundedness problems remain open. Each numerical witness is
odd, is 2 modulo 3, and divides the appropriate `5^d+1`.

The common residue obstruction for even `e` was proved in PR #41568.
For odd `e` it follows from the simple-prime restriction used in PR #40885.
The finite exclusions in PRs #41568 and #41657 already cover
`k = 9, 11, 13, 15`. The four layers and the three odd divisors treated
below extend those tables. We use Adam M. Carter's
unitary divisor product identity from the merged ancestor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace FiveSupport

private theorem factor_of_prod_mod {l : List ℕ} (h : l.prod % 3 = 2) :
    ∃ q ∈ l, q % 3 = 2 := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases hp : p % 3 = 2
    · exact ⟨p, by simp, hp⟩
    by_cases hl : l.prod % 3 = 2
    · obtain ⟨q,hq,hqm⟩ := ih hl
      exact ⟨q, List.mem_cons_of_mem _ hq, hqm⟩
    rw [List.prod_cons, Nat.mul_mod] at h
    have hp' : p % 3 = 0 ∨ p % 3 = 1 := by omega
    have hl' : l.prod % 3 = 0 ∨ l.prod % 3 = 1 := by omega
    rcases hp' with h₁ | h₁ <;> rcases hl' with h₂ | h₂ <;> simp [h₁,h₂] at h

/-- In an integer congruent to two modulo twelve, a prime factor congruent
to five modulo six that occurs once forces another such prime factor. -/
theorem second_bad_prime_mod_twelve {M r : ℕ} (hM : M % 12 = 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hm : r % 3 = 2) (hd : r ∣ M) (hsq : ¬r^2 ∣ M) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ r ∧ s % 3 = 2 ∧ s ∣ M := by
  have h4 : M % 4 = 2 := by omega
  have h3 : M % 3 = 2 := by omega
  obtain ⟨u,hu⟩ : 2 ∣ M := by omega
  have hdr : r ∣ u := by
    rw [hu] at hd
    exact (hr.dvd_mul.mp hd).resolve_left (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  obtain ⟨t,ht⟩ := hdr
  have hx : M = (2*r)*t := by rw [hu, ht, mul_assoc]
  have htm : t % 3 = 2 := by
    have hx3 := congrArg (fun n : ℕ => n%3) hx
    change M%3 = ((2*r)*t)%3 at hx3
    rw [Nat.mul_mod (2*r), Nat.mul_mod 2, hm, h3] at hx3
    simpa [Nat.mod_mod] using hx3.symm
  have hprod : t.primeFactorsList.prod % 3 = 2 := by
    rw [Nat.prod_primeFactorsList (by omega : t ≠ 0)]
    exact htm
  obtain ⟨s, hs, hsm⟩ := factor_of_prod_mod hprod
  obtain ⟨z, hz⟩ := Nat.dvd_of_mem_primeFactorsList hs
  refine ⟨s, Nat.prime_of_mem_primeFactorsList hs, ?_, ?_, hsm, ?_⟩
  · rintro rfl
    have : 4 ∣ M := ⟨r*z, by rw [hx, hz]; ring⟩
    omega
  · rintro rfl
    apply hsq
    exact ⟨2*z, by rw [hx, hz]; ring⟩
  · exact ⟨2*r*z, by rw [hx, hz]; ring⟩

/-- The modulo-twelve criterion specializes to the five-component. -/
theorem second_bad_prime {e r : ℕ} (he : Even e) (hr : r.Prime) (hr2 : r ≠ 2)
    (hm : r % 3 = 2) (hd : r ∣ 1+5^e) (hsq : ¬r^2 ∣ 1+5^e) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ r ∧ s % 3 = 2 ∧ s ∣ 1+5^e := by
  apply second_bad_prime_mod_twelve _ hr hr2 hm hd hsq
  obtain ⟨b,hb⟩ := he
  rw [hb, ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
  norm_num

end FiveSupport

namespace FiveSupport

private theorem not_dvd_prime_product {q : ℕ} {P : Finset ℕ}
    (hq : q.Prime) (hp : ∀ p ∈ P, p.Prime) (h : q ∉ P) :
    ¬ q ∣ ∏ p ∈ P, p := by
  intro hd
  obtain ⟨p, hmem, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  exact h ((Nat.prime_dvd_prime_iff_eq hq (hp p hmem)).mp hqp ▸ hmem)

/-- Ordinary primes of the product have exactly one occurrence outside the
two distinguished primes. -/
theorem simple_prime {a e F G q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (E : F * G = 2^(a+1)*5^e*∏ p ∈ P, p) (hd : q ∣ F) :
    q ∈ P ∧ ¬ q^2 ∣ F := by
  have hblock : ¬ q ∣ 2^(a+1)*5^e := by
    intro h
    rcases hq.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h))
  have hmem : q ∈ P := by
    by_contra hn
    have hr : q ∣ F * G := hd.mul_right _
    rw [E] at hr
    exact (hq.dvd_mul.mp hr).elim hblock (not_dvd_prime_product hq hP hn)
  refine ⟨hmem, ?_⟩
  intro hsq
  have hr := hsq.mul_right G
  rw [E, pow_two, ← Finset.mul_prod_erase P (fun t => t) hmem, mul_left_comm] at hr
  have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hr
  exact (hq.dvd_mul.mp hd').elim hblock (not_dvd_prime_product hq
    (fun p ht => hP p (Finset.mem_of_mem_erase ht)) (Finset.notMem_erase _ _))

theorem no_nine {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p) :
    ¬ 9 ∣ (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
  intro hn
  have hd := (show 3 ∣ 9 by decide).trans hn
  exact (simple_prime hP Nat.prime_three (by decide) (by decide)
    (by simpa only [mul_one] using E : _ * 1 = _) hd).2 hn

theorem no_bad_simple_odd {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (he : Odd e) {q : ℕ} (hq : q ∈ P) : q % 3 ≠ 2 := by
  intro hm
  have h6 := Odd.nat_add_dvd_pow_add_pow 1 5 he
  rw [one_pow] at h6
  have h3 : 3 ∣ 1 + 5^e := (show 3 ∣ 1+5 by decide).trans h6
  have hq3 : 3 ∣ q+1 := by omega
  have hd := hq3.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hq)
  apply no_nine hP E
  rw [mul_assoc]
  exact (mul_dvd_mul h3 hd).mul_left _

theorem no_pair_bad {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P,p)
    {r s : ℕ} (hr : r ∈ P) (hs : s ∈ P) (hne : s ≠ r)
    (hmr : r % 3 = 2) (hms : s % 3 = 2) : False := by
  have hr3 : 3 ∣ r+1 := by omega
  have hs3 : 3 ∣ s+1 := by omega
  have hse : s ∈ P.erase r := Finset.mem_erase.mpr ⟨hne, hs⟩
  have hd := hs3.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hse)
  apply no_nine hP E
  apply Dvd.dvd.mul_left
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p+1) hr]
  exact mul_dvd_mul hr3 hd

end FiveSupport

namespace FiveSupport

/-- For a unitary-divisor balance whose sole repeated odd prime is five, every
odd prime of the five-power component is three or is one modulo three. -/
theorem prime_support {a e r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P,(p+1)) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 1+5^e) : r = 3 ∨ r % 3 = 1 := by
  have simple {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hdiv : q ∣ 1+5^e) :
      q ∈ P ∧ ¬ q^2 ∣ 1+5^e := by
    have h5 : q ≠ 5 := by
      rintro rfl
      by_cases he : e = 0
      · simp [he] at hdiv
      · have h := (Nat.dvd_add_iff_left (dvd_pow_self 5 he)).mpr hdiv
        omega
    exact simple_prime hP hq h2 h5 (G := (2^a+1)*(∏ p ∈ P,(p+1)))
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using E) hdiv
  by_cases h0 : r % 3 = 0
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
  right
  by_contra hn
  have hm : r % 3 = 2 := by omega
  obtain ⟨hrP, hsq⟩ := simple hr hr2 hd
  rcases Nat.even_or_odd e with he | he
  · obtain ⟨s, hs, hs2, hne, hms, hsd⟩ := second_bad_prime he hr hr2 hm hd hsq
    exact no_pair_bad hP E hrP (simple hs hs2 hsd).1 hne hm hms
  · exact no_bad_simple_odd hP E he hrP hm

end FiveSupport

namespace FiveDivisor

open Polynomial

/-- For odd m, the divisors of 2m outside m are precisely twice the divisors of m. -/
private theorem double_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2 * ·) := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  ext k
  constructor
  · intro hk
    rcases Finset.mem_sdiff.mp hk with ⟨hk, hn⟩
    have hkd := (Nat.mem_divisors.mp hk).1
    have he : Even k := by
      by_contra h
      have hc : k.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
      exact hn (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hkd, hm0⟩)
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr'] at hkd
    exact Finset.mem_image.mpr ⟨r, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hkd, hm0⟩, hr'.symm⟩
  · intro hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    intro h
    exact hm.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1)

/-- The plus-one factorization indexed by all divisors of an odd exponent. -/
theorem cyclotomic_plus_one_product {m : ℕ} (hm : Odd m) (q : ℕ) (hq : 1 < q) :
    (∏ d ∈ m.divisors, ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs) = q^m+1 := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d := m) (n := 2*m) (dvd_mul_left _ _) (by omega)
  rw [double_divisors hm, Finset.prod_image (by intro i _ j _ e; change 2*i = 2*j at e; omega)] at h
  apply_fun Polynomial.eval (q : ℤ) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [mul_comm 2 m, pow_mul, pow_two] at h
  have hq' : (1:ℤ) < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℤ)^m-1 := by
    have := one_lt_pow₀ hq' hm0
    omega
  have eq : (∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (q : ℤ)) = (q:ℤ)^m+1 := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    linear_combination h
  have habs := congrArg Int.natAbs eq
  rw [← Int.natAbsHom_apply, map_prod] at habs
  simpa only [Int.natAbsHom_apply, ← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using habs

/-- Taking the two from the d=1 factor leaves one nontrivial odd block per divisor. -/
theorem odd_blocks {m q : ℕ} (hm : Odd m) (hq : 5 ≤ q) (hq4 : q % 4 = 1) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors, Odd (B d) ∧ 1 < B d) ∧
      (∏ d ∈ m.divisors, B d) ∣ q^m+1 := by
  let F (d : ℕ) := ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs
  have hF : ∏ d ∈ m.divisors, F d = q^m+1 := cyclotomic_plus_one_product hm q (by omega)
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, (by obtain ⟨k, hk⟩ := hm; omega)⟩
  have hF1 : F 1 = q+1 := by simp only [F, mul_one, cyclotomic_two, eval_add, eval_X, eval_one, ← Nat.cast_add_one, Int.natAbs_natCast]
  let B (d : ℕ) := if d = 1 then (q+1)/2 else F d
  have hstep : 2*(∏ d ∈ m.divisors, B d) = q^m+1 := by
    rw [← hF, ← Finset.mul_prod_erase _ B h1, ← Finset.mul_prod_erase _ F h1, ← mul_assoc]
    congr 1
    · simp only [B, if_true, hF1]
      omega
    · apply Finset.prod_congr rfl
      intro d hd
      simp [B, (Finset.mem_erase.mp hd).1]
  have hpow : q^m % 4 = 1 := by rw [Nat.pow_mod, hq4, one_pow]; decide
  have ho : Odd (∏ d ∈ m.divisors, B d) := Nat.odd_iff.mpr (by omega)
  refine ⟨B, ?_, ⟨2, by simpa [mul_comm] using hstep.symm⟩⟩
  intro d hd
  refine ⟨ho.of_dvd_nat (Finset.dvd_prod_of_mem B hd), ?_⟩
  by_cases heq : d=1
  · simp [B, heq]; omega
  · simp only [B, if_neg heq]
    have hd0 := Nat.pos_of_mem_divisors hd
    have hlt := sub_one_lt_natAbs_cyclotomic_eval (n := 2*d) (q := q) (by omega) (by omega)
    exact lt_of_le_of_lt (by omega : 1 ≤ q - 1) hlt

theorem five_odd_blocks {m v : ℕ} (hm : Odd m) (hv : v ≠ 0) :
    ∃ B : ℕ → ℕ, (∀ d ∈ m.divisors, Odd (B d) ∧ 1 < B d) ∧
      (∏ d ∈ m.divisors, B d) ∣ 5^(v*m)+1 := by
  rw [pow_mul]
  apply odd_blocks hm (Nat.le_self_pow hv 5)
  rw [Nat.pow_mod, show 5%4=1 by decide, one_pow]
  decide

end FiveDivisor

namespace FiveDivisor

/-- Two different factors cannot have the same least prime divisor when
that prime occurs at most once in a multiple of their product. -/
theorem card_le_simple_support {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B : ι → ℕ) {P : Finset ℕ} {F : ℕ} (hd : (∏ i ∈ S, B i) ∣ F)
    (hs : ∀ i ∈ S, (B i).minFac ∈ P ∧ ¬ (B i).minFac^2 ∣ F) : S.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn (fun i => (B i).minFac) (fun i hi => (hs i hi).1)
  intro i hi j hj heq
  by_contra hne
  apply (hs i hi).2
  apply dvd_trans _ hd
  rw [← Finset.mul_prod_erase S B hi, pow_two]
  apply mul_dvd_mul (Nat.minFac_dvd _)
  change (B i).minFac = (B j).minFac at heq
  rw [heq]
  exact (Nat.minFac_dvd _).trans
    (Finset.dvd_prod_of_mem B (Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩))

/-- In a five-component unitary balance, the simple primes have enough
two-adic weight to pay for at least one copy of 2 per prime. -/
theorem support_card_le {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p) :
    P.card ≤ a := by
  have heven : 2 ∣ 1+5^e := by
    have ho : Odd (5^e : ℕ) := (by decide : Odd (5 : ℕ)).pow
    obtain ⟨k, hk⟩ := ho
    omega
  have hprod : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have ho := (hP p hp).1.odd_of_ne_two (hP p hp).2
    obtain ⟨k,hk⟩ := ho
    omega
  have hd : 2^(P.card+1) ∣ 2^(a+1) * (5^e * ∏ p ∈ P, p) := by
    have h := (mul_dvd_mul heven hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_succ, Nat.mul_comm 2 (2^P.card)] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ P.card+1)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have := Nat.prime_two.dvd_of_dvd_pow hf
    omega
  · obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm

/-- Every odd nontrivial block of the five-component uses its own simple
prime and, through that prime's successor, its own unit of two-adic weight. -/
theorem card_le_of_odd_blocks {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B : ι → ℕ) {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
    (hB : ∀ i ∈ S, Odd (B i) ∧ 1 < B i) (hd : (∏ i ∈ S, B i) ∣ 5^e+1) :
    S.card ≤ a := by
  apply le_trans (b := P.card) _ (support_card_le hP E)
  apply card_le_simple_support S B hd
  intro i hi
  have hm := Nat.minFac_dvd (B i)
  have hf := (hm.trans (Finset.dvd_prod_of_mem B hi)).trans hd
  obtain ⟨ho,hgt⟩ := hB i hi
  have h2 : (B i).minFac ≠ 2 := by
    intro eq
    rw [eq] at hm
    obtain ⟨k,hk⟩ := ho
    omega
  have h5 : (B i).minFac ≠ 5 := by
    intro eq
    rw [eq] at hf
    by_cases hz : e = 0
    · simp [hz] at hf
    · have := (Nat.dvd_add_right (dvd_pow_self 5 hz)).mp hf
      omega
  exact FiveSupport.simple_prime (fun p hp => (hP p hp).1)
    (Nat.minFac_prime (by omega)) h2 h5
    (G := (2^a+1)*(∏ p ∈ P, (p+1)))
    (by simpa only [mul_assoc, mul_comm, mul_left_comm, add_comm] using E) hf

end FiveDivisor

namespace FiveDivisor

/-- Each positive divisor of an odd divisor of the five-exponent requires
its own simple prime in the balance. Each such prime contributes at least
one factor of two to the product of successors. -/
theorem count_divisors_of_odd_dvd {a e m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
    (he : e ≠ 0) (hm : Odd m) (hd : m ∣ e) : m.divisors.card ≤ a := by
  obtain ⟨v, hsv⟩ := hd
  have hv : v ≠ 0 := by
    rintro rfl
    simp_all
  obtain ⟨B, hB, hdiv⟩ := five_odd_blocks hm hv
  apply card_le_of_odd_blocks m.divisors B hP E hB
  simpa only [hsv, Nat.mul_comm v m] using hdiv

end FiveDivisor

namespace FiveSupport

/-- Specialize the unitary-divisor product to the prime 5. -/
theorem support_of_unitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) :
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+5^(n.factorization 5) → q=3 ∨ q%3=1) ∧
    (∀ m : ℕ, Odd m → m ∣ n.factorization 5 → m.divisors.card ≤ padicValNat 2 n) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := by
      intro h
      exact hr5 ((hunique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h5sq := ((hunique 5).mpr rfl).2.2
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans h5sq, hn0⟩
  obtain ⟨hP,E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h5 (by decide) hs
  refine ⟨fun _ hq hq2 hd => prime_support (fun p hp => (hP p hp).1) E hq hq2 hd, ?_⟩
  intro m hm hd
  have hpos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd hn0
    (Nat.dvd_of_mem_primeFactors h5)
  simpa only [Nat.factorization_def n Nat.prime_two] using
    FiveDivisor.count_divisors_of_odd_dvd hP E hpos.ne' hm hd

end FiveSupport

namespace FiveExponent

/-- Prime extraction adapted from Adam M. Carter's helper in the merged
Left to Solve reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1. -/
theorem prime_mod_three (N : ℕ) (hN : N % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hq := Nat.minFac_prime (show N ≠ 1 by omega)
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have h : (N.minFac * k) % 3 = 2 := hk ▸ hN
        rw [Nat.mul_mod, h1] at h
        omega
      have hklt : k < N := by
        have := hq.two_le
        have : 0 < k := by omega
        nlinarith
      obtain ⟨q, hq, hd, hq3⟩ := ih k hklt hk2
      exact ⟨q, hq, hk ▸ hd.trans (dvd_mul_left _ _), hq3⟩

end FiveExponent

namespace FiveDyadic

/-- An odd witness that is two modulo three rules out every odd multiple of the seed. -/
theorem excludeSeed {e d m : ℕ}
    (support : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+5^e → q = 3 ∨ q%3 = 1)
    (hm : m%2 = 1) (hthree : m%3 = 2) (hd : m ∣ 5^d+1) (t : ℕ) (ht : Odd t) :
    e ≠ d*t := by
  rintro rfl
  obtain ⟨q, hq, hqm, hq3⟩ := FiveExponent.prime_mod_three m hthree
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqm
    omega
  have hlift : 5^d+1 ∣ (5:ℕ)^(d*t)+1 := by
    simpa only [one_pow, pow_mul] using ht.nat_add_dvd_pow_add_pow (5^d) 1
  have hx := support q hq hq2 (by simpa only [Nat.add_comm 1] using hqm.trans (hd.trans hlift))
  omega

/-- Kernel evaluation uses a bounded remainder at each squaring. -/
private theorem dyadic_certificate (m k : ℕ)
    (h : ((Nat.rec (5%m) (fun _ r => (r*r)%m) k) + 1)%m = 0) :
    m ∣ 5^(2^k)+1 := by
  have eval (j : ℕ) : Nat.rec (5%m) (fun _ r => (r*r)%m) j = 5^(2^j)%m := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [ih, pow_succ 2 j, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
  apply Nat.dvd_of_mod_eq_zero
  simpa only [eval, Nat.mod_add_mod] using h

/-- Four two-adic valuations of the five-exponent excluded by explicit modular witnesses. -/
theorem excludeClass {e k : ℕ}
    (support : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+5^e → q = 3 ∨ q%3 = 1)
    (hk : k=19 ∨ k=23 ∨ k=24 ∨ k=32) (t : ℕ) (ht : Odd t) : e ≠ 2^k*t := by
  rcases hk with rfl | rfl | rfl | rfl
  · exact excludeSeed support (m := 7340033) (by decide) (by decide)
      (dyadic_certificate _ 19 (by decide +kernel)) t ht
  · exact excludeSeed support (m := 167772161) (by decide) (by decide)
      (dyadic_certificate _ 23 (by decide +kernel)) t ht
  · exact excludeSeed support (m := 2483027969) (by decide) (by decide)
      (dyadic_certificate _ 24 (by decide +kernel)) t ht
  · exact excludeSeed support (m := 6098853560321) (by decide) (by decide)
      (dyadic_certificate _ 32 (by decide +kernel)) t ht

end FiveDyadic

namespace FiveObstruction

/-- Each of three odd divisors forces an odd factor congruent to two modulo
three in each of the first three dyadic layers of the five-component. -/
theorem large_factor_witness {l b : ℕ}
    (hl : l ∈ ({11497, 18013, 11071} : Finset ℕ))
    (hb : b ∈ ({1, 2, 4} : Finset ℕ)) :
    ∃ m : ℕ, m % 2 = 1 ∧ m % 3 = 2 ∧ m ∣ 5^(b*l)+1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hb
  rcases hl with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact ⟨45989, by decide +kernel⟩
  · exact ⟨735809, by decide +kernel⟩
  · exact ⟨1011737, by decide +kernel⟩
  · exact ⟨4935563, by decide +kernel⟩
  · exact ⟨72053, by decide +kernel⟩
  · exact ⟨288209, by decide +kernel⟩
  · exact ⟨2435621, by decide +kernel⟩
  · exact ⟨974249, by decide +kernel⟩
  · exact ⟨1771361, by decide +kernel⟩

end FiveObstruction

namespace FiveCofactor

/-- An exponent not divisible by eight has an odd quotient after removing
one of 1, 2, and 4 from any divisor quotient. -/
theorem not_dvd_of_three_seeds {e l : ℕ} (h8 : ¬ 8 ∣ e)
    (hseed : ∀ b ∈ ({1, 2, 4} : Finset ℕ), ∀ t : ℕ, Odd t → e ≠ (b*l)*t) : ¬ l ∣ e := by
  rintro ⟨w,rfl⟩
  have hw : ¬ 8 ∣ w := fun h => h8 (dvd_mul_of_dvd_right h l)
  obtain ⟨b,hb,t,ht,hwt⟩ : ∃ b ∈ ({1, 2, 4} : Finset ℕ), ∃ t : ℕ, Odd t ∧ w = b*t := by
    by_cases hs : w % 2 = 1
    · exact ⟨1, by decide, w, ⟨w/2, by omega⟩, by simp⟩
    by_cases ht : w % 4 = 2
    · exact ⟨2, by decide, w/2, ⟨w/4, by omega⟩, by omega⟩
    · exact ⟨4, by decide, w/4, ⟨w/8, by omega⟩, by omega⟩
  exact hseed b hb t ht (by rw [hwt]; ring)

end FiveCofactor

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    8 ∣ n.factorization 5 →
    (∀ k ∈ ({19, 23, 24, 32} : Finset ℕ), ∀ t : ℕ, Odd t → n.factorization 5 ≠ 2^k*t) →
    (∀ m : ℕ, Odd m → m ∣ n.factorization 5 → m.divisors.card ≤ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 8 ∣ n.factorization 5) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he hoe hsmall h6a h6b h10 h14 hdy
  obtain ⟨support, hcard⟩ := FiveSupport.support_of_unitaryPerfect hn hu
  by_cases h8 : 8 ∣ n.factorization 5
  · apply Nat.le_trans _ (Nat.le_max_left A B)
    refine hA n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8 ?_ hcard
    intro k hk t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact FiveDyadic.excludeClass support hk t ht
  · apply Nat.le_trans _ (Nat.le_max_right A B)
    apply hB n hn hu he hoe hsmall h6a h6b h10 h14 hdy h8
    intro l hl
    apply FiveCofactor.not_dvd_of_three_seeds h8
    intro b hb t ht
    obtain ⟨m, hm, h3, hd⟩ := FiveObstruction.large_factor_witness hl hb
    exact FiveDyadic.excludeSeed support hm h3 hd t ht

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
