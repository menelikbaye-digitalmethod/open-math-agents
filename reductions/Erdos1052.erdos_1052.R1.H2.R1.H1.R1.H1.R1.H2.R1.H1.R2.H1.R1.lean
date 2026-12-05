import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @VestigeClub

/-!
# The odd binary exponent has at most three distinct prime factors

For an odd exponent a, every prime divisor of the seed 2^a+1 is 1 or 3
modulo 8. Call those congruent to 3 other than the prime 3 marked.
In the branch with 3-adic valuation 11, distinct marked primes consume
distinct factors of 3 in the unitary divisor sum. There are at most eleven.

On the other hand, four distinct prime divisors of a give sixteen subsets.
Except for the empty subset and possibly the singleton containing 3, the
cyclotomic value belonging to the product of each subset contributes a
marked prime. These primes are distinct because the seed is squarefree
away from 3. Thus there would be at least fourteen marks.

The three remaining cases bound exponents with one, two, or three distinct
prime divisors, respectively. The inherited lower bound excludes 0 and 1.
-/

namespace UnitaryOddSource

/-- For odd a, multiplying 2^a = -1 by 2 exhibits -2 as a square
at every prime divisor of 2^a+1. -/
theorem source_mod_eight {a p : ℕ} (ha : a % 2 = 1) (hp : p.Prime)
    (hd : p ∣ 2^a+1) : p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨k,hk⟩ : ∃ k, a=2*k+1 := ⟨a/2,by omega⟩
  have hne : p ≠ 2 := by
    rintro rfl
    rw [hk,pow_succ] at hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (2:ZMod p)^a+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2:ZMod p)^(k+1),?_⟩
  rw [← pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
  linear_combination -2*hz

end UnitaryOddSource

namespace UnitaryOddSource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

/-- Every ordinary odd prime in the two-primary source is simple. -/
theorem squarefree_source (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ho : padicValNat 2 n % 2 = 1) :
    ∀ p : ℕ, p.Prime → p ≠ 3 → ¬ p*p ∣ 2^(padicValNat 2 n)+1 := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) h2
  rw [prod_eq_two_mul hn] at hprod
  have hsrc : 2^(padicValNat 2 n)+1 ∣ 2*n := by
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hprod
  intro p hp hp3 hsq
  have hd : p ∣ 2^(padicValNat 2 n)+1 := (dvd_mul_right p p).trans hsq
  have hm := source_mod_eight ho hp hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hm
  have hc := Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have hpow : p^2 ∣ 2*n := by simpa only [pow_two] using hsq.trans hsrc
  exact hp3 ((hs p).mp ⟨hp,hp2,hc.dvd_of_dvd_mul_left hpow⟩)

end UnitaryOddSource

namespace E1052Marked

open Finset

/-- Distinct prime divisors of the source that are three modulo eight give distinct
ordinary primes whose successors contribute a factor of three. -/
theorem charge_le_eleven {a : ℕ} {P : Finset ℕ}
    (ordinary : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (root : ∀ p, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ 2^a+1 → p ∈ P)
    (child : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p = r)
    (separate : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2^a+1 →
      ∀ p ∈ P, ¬ q ∣ p+1)
    (factor_two : ∀ v : ℕ, v%3=2 → ∃ q, q.Prime ∧ q ∣ v ∧ q%3=2)
    (budget : ∀ S ⊆ P, ¬ 3^12 ∣ (2^a+1)*∏ q∈S,(q+1)) :
    (((2^a+1).primeFactors).filter (fun p => p≠3 ∧ p%8=3)).card ≤ 11 := by
  classical
  let M := (2^a+1).primeFactors.filter (fun p => p≠3 ∧ p%8=3)
  let B := P.filter (fun q => q%3=2)
  have mark {p : ℕ} (hp : p ∈ M) : p ∈ P ∧ p ∣ 2^a+1 ∧ p ≠ 3 ∧ p%8=3 := by
    obtain ⟨hpf, h3, h8⟩ := mem_filter.mp hp
    have hd := Nat.dvd_of_mem_primeFactors hpf
    exact ⟨root p (Nat.prime_of_mem_primeFactors hpf) (by omega) h3 hd, hd, h3, h8⟩
  have supplies (p : ℕ) (hp : p ∈ M) : ∃ q, q ∈ B ∧ (q=p ∨ q ∣ p+1) := by
    obtain ⟨hpP, _, hp3, hp8⟩ := mark hp
    by_cases h : p%3=2
    · exact ⟨p, mem_filter.mpr ⟨hpP,h⟩, Or.inl rfl⟩
    have hnot : p%3≠0 := by
      intro hzero
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (ordinary p hpP).1).mp
        (Nat.dvd_of_mod_eq_zero hzero)).symm
    have hfour : p+1=4*((p+1)/4) := by omega
    have hmod : ((p+1)/4)%3=2 := by
      have hr : (p+1)%3=2 := by omega
      rw [hfour, Nat.mul_mod] at hr
      simpa using hr
    obtain ⟨q, hq, hqd, hqm⟩ := factor_two _ hmod
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hd : q ∣ p+1 := by
      rw [hfour]
      exact hqd.trans (dvd_mul_left _ _)
    exact ⟨q, mem_filter.mpr ⟨child q hq hq2 (by omega) p hpP hd,hqm⟩, Or.inr hd⟩
  let f (p : ℕ) : ℕ := if h : p ∈ M then (supplies p h).choose else 0
  have fp {p : ℕ} (hp : p ∈ M) : f p ∈ B ∧ (f p=p ∨ f p ∣ p+1) := by
    simpa only [f, dif_pos hp] using (supplies p hp).choose_spec
  have injection : M.card ≤ B.card := by
    apply card_le_card_of_injOn f (fun _ hp => (fp hp).1)
    intro x hx y hy hxy
    obtain ⟨hxP,hxroot,_,_⟩ := mark hx
    obtain ⟨hyP,hyroot,_,_⟩ := mark hy
    obtain ⟨hb, hxk⟩ := fp hx
    have hyk := (fp hy).2
    rw [← hxy] at hyk
    obtain ⟨hP, hmod⟩ := mem_filter.mp hb
    obtain ⟨hprime, htwo⟩ := ordinary _ hP
    have hthree : f x ≠ 3 := by omega
    rcases hxk with hxx | hxdiv <;> rcases hyk with hyy | hydiv
    · exact hxx.symm.trans hyy
    · have hd : f x ∣ 2^a+1 := by simpa only [hxx] using hxroot
      exact False.elim (separate _ hprime htwo hthree hd y hyP hydiv)
    · have hd : f x ∣ 2^a+1 := by simpa only [hyy] using hyroot
      exact False.elim (separate _ hprime htwo hthree hd x hxP hxdiv)
    · exact unique _ hprime htwo hthree x hxP y hyP hxdiv hydiv
  have bound : B.card ≤ 11 := by
    by_contra! large
    have hd : 3^B.card ∣ ∏ q∈B,(q+1) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro q hq
      have := (mem_filter.mp hq).2
      omega
    have ht := (pow_dvd_pow 3 (show 12 ≤ B.card by omega)).trans hd
    exact budget B (filter_subset _ _) (ht.trans (dvd_mul_left _ _))
  exact injection.trans bound

end E1052Marked

namespace E1052Marked

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

/-- In the exponent-eleven branch, at most eleven primes other than three which
are three modulo eight divide the two-primary source. -/
theorem source_card_le_eleven (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) :
    (((2^(padicValNat 2 n)+1).primeFactors).filter (fun p => p≠3 ∧ p%8=3)).card ≤ 11 := by
  classical
  have hn : n ≠ 0 := h.2.ne'
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have positive := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun hi =>
      hr3 ((hs r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization hn).mpr hi⟩)
    omega
  have hd : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3 (by decide) hsimp
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  have kernel : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have ex {q : ℕ} (hq : q ≠ 3) : q ∉ ({3} : Finset ℕ) := by simpa using hq
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by simp
  obtain ⟨child, rootmem, unique, separate, _, _, _, _⟩ := facts hP kernel E
  apply charge_le_eleven hP
  · exact fun p pr htwo hthree => rootmem p pr htwo (ex hthree)
  · exact fun p pr htwo hthree => child p pr htwo (ex hthree)
  · exact fun p pr htwo hthree => unique p pr htwo (ex hthree)
  · exact fun p pr htwo hthree => separate p pr htwo (ex hthree)
  · exact exists_prime_mod3
  · intro S hS
    exact budget_kernel3 hP h3P E hS

end E1052Marked

open Polynomial
open scoped BigOperators Polynomial

namespace EventMarks


private lemma expand_eval {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    {R : Type*} [CommRing R] (x : R) :
    (cyclotomic (d * p) R).eval x * (cyclotomic d R).eval x =
      (cyclotomic d R).eval (x ^ p) := by
  have h := congrArg (Polynomial.eval x)
    (cyclotomic_expand_eq_cyclotomic_mul hp hpd R)
  simpa only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_mul] using h.symm

private lemma neg_two_pow_eight {p : ℕ} (hp : 3 ≤ p) : (-2 : ZMod 8) ^ p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add, show (-2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]

private lemma prime_residues {q : ℕ} (hq : q.Prime) (hqodd : 3 ≤ q) (hq3 : q ≠ 3) :
    (cyclotomic q (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic q (ZMod 3)).eval (-2) ≠ 0 := by
  constructor
  · have h := expand_eval hq (show ¬ q ∣ 1 from hq.not_dvd_one) (-2 : ZMod 8)
    rw [one_mul, neg_two_pow_eight hqodd, cyclotomic_one, eval_sub, eval_X, eval_one,
      eval_sub, eval_X, eval_one] at h
    have h' : (cyclotomic q (ZMod 8)).eval (-2) * (-3) = -1 := by
      simpa only [show (-2 : ZMod 8) - 1 = -3 by decide, zero_sub] using h
    calc (cyclotomic q (ZMod 8)).eval (-2) =
        (cyclotomic q (ZMod 8)).eval (-2) * ((-3) * (-3)) := by
          rw [show (-3 : ZMod 8) * (-3) = 1 by decide, mul_one]
      _ = 3 := by rw [← mul_assoc, h']; decide
  · have : Fact q.Prime := ⟨hq⟩
    rw [show (-2 : ZMod 3) = 1 by decide, eval_one_cyclotomic_prime]
    intro h
    have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff q 3).mp h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm

private lemma lift_residues {d p : ℕ} (hd : 1 < d) (hp : p.Prime)
    (hpodd : 3 ≤ p) (hpd : ¬p ∣ d)
    (hd8 : (cyclotomic d (ZMod 8)).eval (-2) = 3)
    (hd3 : (cyclotomic d (ZMod 3)).eval (-2) ≠ 0) :
    (cyclotomic (d * p) (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic (d * p) (ZMod 3)).eval (-2) ≠ 0 := by
  constructor
  · have h := expand_eval hp hpd (-2 : ZMod 8)
    rw [neg_two_pow_eight hpodd, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero _ hd, hd8] at h
    calc (cyclotomic (d * p) (ZMod 8)).eval (-2) =
        (cyclotomic (d * p) (ZMod 8)).eval (-2) * (3 * 3) := by
          rw [show (3 : ZMod 8) * 3 = 1 by decide, mul_one]
      _ = 3 := by rw [← mul_assoc, h, one_mul]
  · have h := expand_eval hp hpd (-2 : ZMod 3)
    have hz : (-2 : ZMod 3) ^ p = -2 := by rw [show (-2 : ZMod 3) = 1 by decide, one_pow]
    rw [hz] at h
    intro hh
    rw [hh, zero_mul] at h
    exact hd3 h.symm

private lemma piece_cast {d k : ℕ} (hd : 2 < d) :
    (((cyclotomic d ℤ).eval (-2)).natAbs : ZMod k) = (cyclotomic d (ZMod k)).eval (-2) := by
  have hp := (cyclotomic_pos hd (-2 : ℤ)).le
  have hc : ((((cyclotomic d ℤ).eval (-2)).natAbs : ℕ) : ℤ) = (cyclotomic d ℤ).eval (-2) := by
    change (((cyclotomic d ℤ).eval (-2)).natAbs : ℤ) = _
    rw [Int.natCast_natAbs, abs_of_nonneg hp]
  have h := eval_intCast_map (Int.castRingHom (ZMod k)) (cyclotomic d ℤ) (-2)
  have hcast := congrArg (Int.castRingHom (ZMod k)) hc
  calc
    _ = (Int.castRingHom (ZMod k)) ((cyclotomic d ℤ).eval (-2)) := by
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using hcast
    _ = _ := by
      simpa only [map_cyclotomic, Int.cast_neg, Int.cast_ofNat, Int.coe_castRingHom] using h.symm

private lemma prime_dvd_product_iff {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q S hq ih =>
    have hq' := hS q (by simp)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (by simp [hr])
    rw [Finset.prod_insert hq, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hq',
      ih hS', Finset.mem_insert]

private lemma grow_residues {q : ℕ} (hq : q.Prime) (hqodd : 3 ≤ q) (hq3 : q ≠ 3)
    (T : Finset ℕ) (hqT : q ∉ T) (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    let d := (∏ t ∈ T, t) * q
    2 < d ∧ (cyclotomic d (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic d (ZMod 3)).eval (-2) ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using And.intro (show 2 < q by omega) (prime_residues hq hqodd hq3)
  | @insert p T hpT ih =>
    simp only [Finset.mem_insert, not_or] at hqT
    have hT' : ∀ t ∈ T, t.Prime ∧ 3 ≤ t := fun t ht => hT t (by simp [ht])
    obtain ⟨hd, hd8, hd3⟩ := ih hqT.2 hT'
    obtain ⟨hp, hpodd⟩ := hT p (by simp)
    have hpd : ¬p ∣ (∏ t ∈ T, t) * q := by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · exact hpT ((prime_dvd_product_iff hp T (fun t ht => (hT' t ht).1)).mp h)
      · exact hqT.1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
    dsimp only
    rw [Finset.prod_insert hpT, show p * (∏ t ∈ T, t) * q = ((∏ t ∈ T, t) * q) * p by ring]
    exact ⟨hd.trans_le (Nat.le_mul_of_pos_right _ hp.pos),
      lift_residues (by omega) hp hpodd hpd hd8 hd3⟩

private lemma product_residues (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (hqS : ∃ q ∈ S, q ≠ 3) :
    let d := ∏ p ∈ S, p
    2 < d ∧ (cyclotomic d (ZMod 8)).eval (-2) = 3 ∧
      (cyclotomic d (ZMod 3)).eval (-2) ≠ 0 := by
  classical
  obtain ⟨q,hq,hq3⟩ := hqS
  obtain ⟨hp,ho⟩ := hS q hq
  have h := grow_residues hp ho hq3 (S.erase q) (Finset.notMem_erase q S)
    (fun p hh => hS p (Finset.mem_of_mem_erase hh))
  rwa [Finset.prod_erase_mul S (fun p : ℕ => p) hq] at h

private lemma abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏ p ∈ S, (f p).natAbs) = (∏ p ∈ S, f p).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, Int.natAbs_mul, ih]

private lemma product_pieces {a : ℕ} (ha : Odd a) :
    (∏ d ∈ a.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs) = 2 ^ a + 1 := by
  have hpoly := prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ
  have hv := congrArg (Polynomial.eval (-2 : ℤ)) hpoly
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hv
  calc
    (∏ d ∈ a.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs) =
        (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval (-2)).natAbs := abs_prod _ _
    _ = ((-2 : ℤ) ^ a - 1).natAbs := congrArg Int.natAbs hv
    _ = 2 ^ a + 1 := by
      rw [ha.neg_pow]
      have hneg : -(2 : ℤ)^a - 1 = -((2 ^ a + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

private lemma product_index_injective {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (he : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    have hprime := hS p hp
    exact (prime_dvd_product_iff hprime T hT).mp
      (he ▸ (prime_dvd_product_iff hprime S hS).mpr hp)
  · intro hp
    have hprime := hT p hp
    exact (prime_dvd_product_iff hprime S hS).mp
      (he.symm ▸ (prime_dvd_product_iff hprime T hT).mpr hp)


private lemma list_prod_one_mod (L : List ℕ) (hL : ∀ p ∈ L, p % 8 = 1) :
    L.prod % 8 = 1 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    have hp := hL p (by simp)
    have ht := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, Nat.mul_mod, hp, ht]

private lemma has_mark {a d : ℕ} (ha : Odd a) (hd : d ∈ a.divisors) (hd2 : 2 < d)
    (hd8 : (cyclotomic d (ZMod 8)).eval (-2) = 3)
    (hd3 : (cyclotomic d (ZMod 3)).eval (-2) ≠ 0)
    (hmod : ∀ p, p.Prime → p ∣ 2 ^ a + 1 → p % 8 = 1 ∨ p % 8 = 3) :
    ∃ p ∈ ((2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3)), p ∣ ((cyclotomic d ℤ).eval (-2)).natAbs := by
  classical
  have h8 : ((((cyclotomic d ℤ).eval (-2)).natAbs : ℕ) : ZMod 8) = 3 := (piece_cast hd2).trans hd8
  have h8' : ((cyclotomic d ℤ).eval (-2)).natAbs % 8 = 3 := by
    simpa only [ZMod.val_natCast, show (3 : ZMod 8).val = 3 by decide] using congrArg ZMod.val h8
  have h3 : ¬3 ∣ ((cyclotomic d ℤ).eval (-2)).natAbs := by
    intro h
    have hz : (((cyclotomic d ℤ).eval (-2)).natAbs : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact hd3 ((piece_cast hd2).symm.trans hz)
  have hpdiv : ((cyclotomic d ℤ).eval (-2)).natAbs ∣ 2 ^ a + 1 := by
    rw [← product_pieces ha]; exact Finset.dvd_prod_of_mem (fun d : ℕ => ((cyclotomic d ℤ).eval (-2)).natAbs) hd
  by_contra! hn
  have hlist : ∀ p ∈ (((cyclotomic d ℤ).eval (-2)).natAbs).primeFactorsList, p % 8 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hdiv := Nat.dvd_of_mem_primeFactorsList hp
    have hall := hdiv.trans hpdiv
    rcases hmod p hprime hall with hh | hh
    · exact hh
    · have hne : p ≠ 3 := by rintro rfl; exact h3 hdiv
      have hmem : p ∈ ((2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3)) := by
        exact Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors.mpr ⟨hprime,hall,by positivity⟩), hne, hh⟩
      exact False.elim (hn p hmem hdiv)
  have h1 := list_prod_one_mod _ hlist
  rw [Nat.prod_primeFactorsList (show ((cyclotomic d ℤ).eval (-2)).natAbs ≠ 0 by intro h; rw [h] at h8'; contradiction)] at h1
  omega

private lemma prime_unique_piece {a p d e : ℕ} (ha : Odd a) (hd : d ∈ a.divisors)
    (he : e ∈ a.divisors) (hp : ¬p * p ∣ 2 ^ a + 1) (hdp : p ∣ ((cyclotomic d ℤ).eval (-2)).natAbs) (hep : p ∣ ((cyclotomic e ℤ).eval (-2)).natAbs) :
    d = e := by
  by_contra hne
  have hsub : ({d,e} : Finset ℕ) ⊆ a.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair := Finset.prod_dvd_prod_of_subset {d,e} a.divisors (fun d : ℕ => ((cyclotomic d ℤ).eval (-2)).natAbs) hsub
  rw [Finset.prod_pair hne, product_pieces ha] at hpair
  exact hp ((mul_dvd_mul hdp hep).trans hpair)

private lemma nontrivial_subset {S : Finset ℕ} (hS0 : S ≠ ∅) (hS3 : S ≠ {3}) :
    ∃ q ∈ S, q ≠ 3 := by
  by_contra! h
  apply hS3
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
  have h3 : 3 ∈ S := (h r hr) ▸ hr
  ext p
  constructor
  · intro hp
    simpa only [Finset.mem_singleton] using h p hp
  · intro hp
    have he : p = 3 := Finset.mem_singleton.mp hp
    simpa [he] using h3

/-- Every subset other than the empty set and the singleton three supplies its own prime. -/
theorem subset_marks {a : ℕ} (ha : Odd a)
    (hmod : ∀ p, p.Prime → p ∣ 2^a+1 → p%8=1 ∨ p%8=3)
    (hsq : ∀ p, p.Prime → p ≠ 3 → ¬p*p ∣ 2^a+1)
    (F : Finset ℕ) (hF : F ⊆ a.primeFactors) :
    ((F.powerset.erase ∅).erase {3}).card ≤ (((2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3))).card := by
  classical
  let G := (F.powerset.erase ∅).erase {3}
  have hgood : ∀ S ∈ G, S ⊆ a.primeFactors ∧ S ≠ ∅ ∧ S ≠ {3} := by
    intro S hS
    obtain ⟨h3,hS'⟩ := Finset.mem_erase.mp hS
    obtain ⟨h0, hp⟩ := Finset.mem_erase.mp hS'
    exact ⟨(Finset.mem_powerset.mp hp).trans hF, h0, h3⟩
  have hcan : ∀ p ∈ a.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := ha
      omega
    exact ⟨hpp,by have := hpp.two_le; omega⟩
  have hdivs : ∀ S ∈ G, (∏ p ∈ S, p) ∈ a.divisors := by
    intro S hS
    have hprod := Finset.prod_dvd_prod_of_subset S a.primeFactors id (hgood S hS).1
    exact Nat.mem_divisors.mpr ⟨hprod.trans (Nat.prod_primeFactors_dvd a),ha.pos.ne'⟩
  have hmark : ∀ S ∈ G, ∃ p ∈ ((2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3)), p ∣ ((cyclotomic (∏ q ∈ S, q) ℤ).eval (-2)).natAbs := by
    intro S hS
    obtain ⟨hs,h0,h3⟩ := hgood S hS
    obtain ⟨hd, hd8, hd3⟩ := product_residues S (fun p hp => hcan p (hs hp))
      (nontrivial_subset h0 h3)
    exact has_mark ha (hdivs S hS) hd hd8 hd3 hmod
  let markedSet : Finset ℕ := (2 ^ a + 1 : ℕ).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3)
  let f : (S : G) → ↥markedSet := fun S =>
    ⟨(hmark S S.property).choose, (hmark S S.property).choose_spec.1⟩
  have finj : Function.Injective f := by
    intro S T heq
    have heq' := congrArg Subtype.val heq
    let p := (hmark S S.property).choose
    have hp : p ∈ ((2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3)) := (hmark S S.property).choose_spec.1
    obtain ⟨hpP,hpn,_⟩ := Finset.mem_filter.mp hp
    have hpS : p ∣ ((cyclotomic (∏ q ∈ S.val, q) ℤ).eval (-2)).natAbs := (hmark S S.property).choose_spec.2
    have hpT : p ∣ ((cyclotomic (∏ q ∈ T.val, q) ℤ).eval (-2)).natAbs := by
      change (hmark S S.property).choose = (hmark T T.property).choose at heq'
      rw [show p = (hmark T T.property).choose from heq']
      exact (hmark T T.property).choose_spec.2
    have hindexes := prime_unique_piece ha (hdivs S S.property) (hdivs T T.property)
      (hsq p (Nat.prime_of_mem_primeFactors hpP) hpn) hpS hpT
    exact Subtype.ext (product_index_injective
      (fun p hp => (hcan p ((hgood S S.property).1 hp)).1)
      (fun p hp => (hcan p ((hgood T T.property).1 hp)).1) hindexes)
  simpa [G,markedSet] using Fintype.card_le_of_injective f finj

/-- Four distinct prime divisors of the odd exponent force fourteen distinct primes
congruent to three modulo eight away from three. -/
theorem fourteen_marks {a : ℕ} (ha : Odd a)
    (hmod : ∀ p, p.Prime → p ∣ 2^a+1 → p%8=1 ∨ p%8=3)
    (hsq : ∀ p, p.Prime → p ≠ 3 → ¬p*p ∣ 2^a+1)
    (hfour : 4 ≤ a.primeFactors.card) : 14 ≤ (((2 ^ a + 1).primeFactors.filter (fun p => p ≠ 3 ∧ p % 8 = 3))).card := by
  classical
  obtain ⟨F, hF, hcard⟩ := Finset.exists_subset_card_eq hfour
  have hbound := subset_marks ha hmod hsq F hF
  have hc16 : F.powerset.card = 16 := by rw [Finset.card_powerset, hcard]; decide
  have hc1 := Finset.pred_card_le_card_erase (s := F.powerset) (a := ∅)
  have hc2 := Finset.pred_card_le_card_erase (s := F.powerset.erase ∅) (a := ({3} : Finset ℕ))
  omega

end EventMarks

namespace UnitaryOddSource

/-- The unitary-perfect balance excludes four distinct prime divisors of
the odd two-adic exponent in the exponent-eleven branch. -/
theorem three_prime_bound (n : ℕ) (hp : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (ho : padicValNat 2 n % 2 = 1) :
    (padicValNat 2 n).primeFactors.card ≤ 3 := by
  by_contra! hfour
  have hlo := EventMarks.fourteen_marks (Nat.odd_iff.mpr ho)
    (fun _ pr hd => source_mod_eight ho pr hd) (squarefree_source n hp hr ho) hfour
  have hhi := E1052Marked.source_card_le_eleven n hp hr he
  change 14 ≤ (((2^(padicValNat 2 n)+1).primeFactors).filter
    (fun p => p ≠ 3 ∧ p%8=3)).card at hlo
  omega

end UnitaryOddSource

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1

/-- The inherited bound restricted to exponents with at most one distinct prime factor. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 2 = 1 →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p%3=0)).length +
      ((padicValNat 2 n).primeFactorsList.filter (fun p => p%3=2)).length ≤ 6 →
    (¬ ∀ p ∈ (padicValNat 2 n).primeFactors, p ≤ 1000 ∧ p%3 ≠ 1) →
    (padicValNat 2 n).primeFactors.card ≤ 1 → padicValNat 2 n ≤ A

/-- The inherited bound restricted to exponents with exactly two distinct prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 2 = 1 →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p%3=0)).length +
      ((padicValNat 2 n).primeFactorsList.filter (fun p => p%3=2)).length ≤ 6 →
    (¬ ∀ p ∈ (padicValNat 2 n).primeFactors, p ≤ 1000 ∧ p%3 ≠ 1) →
    (padicValNat 2 n).primeFactors.card = 2 → padicValNat 2 n ≤ A

/-- The inherited bound restricted to exponents with exactly three distinct prime factors. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    padicValNat 2 n % 2 = 1 →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p%3=0)).length +
      ((padicValNat 2 n).primeFactorsList.filter (fun p => p%3=2)).length ≤ 6 →
    (¬ ∀ p ∈ (padicValNat 2 n).primeFactors, p ≤ 1000 ∧ p%3 ≠ 1) →
    (padicValNat 2 n).primeFactors.card = 3 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by

  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hp hr he s1 s2 s3 hf hl s4 ho hm hx
  have bound := UnitaryOddSource.three_prime_bound n hp hr he ho
  by_cases h1 : (padicValNat 2 n).primeFactors.card ≤ 1
  · exact (hA n hp hr he s1 s2 s3 hf hl s4 ho hm hx h1).trans (le_max_left _ _)
  by_cases h2 : (padicValNat 2 n).primeFactors.card = 2
  · exact (hB n hp hr he s1 s2 s3 hf hl s4 ho hm hx h2).trans ((le_max_left B C).trans (le_max_right A _))
  exact (hC n hp hr he s1 s2 s3 hf hl s4 ho hm hx (by omega)).trans ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1
