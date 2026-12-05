import OMAReductions.R_Erdos470_erdos_470_parts_i_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
An odd number with divisor-sum excess two supplies the core-gap witness.
For numbers equal to one modulo four, the divisor sum is exactly four
modulo eight. We prove that at most two prime exponents can be odd, and
every prime with an odd exponent is one modulo four.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3

open Finset ArithmeticFunction
open scoped BigOperators Function

private def oddExponentPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Odd (n.factorization p))

private def oddExponentPrimesThree (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))

private theorem prime_power_pair {p e : ℕ} (hp : p.Prime) (he : Odd e) :
    p+1 ∣ sigma 1 (p^e) := by
  obtain ⟨k,rfl⟩ := he
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp [Finset.sum_range_succ, Nat.add_comm]
  | succ k ih =>
    have index : 2*(k+1)+1+1 = 2*k+1+1+1+1 := by omega
    rw [index, Finset.sum_range_succ, Finset.sum_range_succ]
    have pair : p^(2*k+1+1)+p^(2*k+1+1+1) = p^(2*k+1+1)*(p+1) := by
      rw [pow_succ]
      ring
    rw [add_assoc,pair]
    exact dvd_add ih (dvd_mul_left _ _)

private theorem sigma_prime_factor_product {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) := by
  have fac : ∏ p ∈ n.primeFactors, p^n.factorization p = n := by
    simpa only [Finsupp.prod,Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← fac]
  refine IsMultiplicative.map_prod _ isMultiplicative_sigma _ ?_
  intro p hp q hq distinct
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr distinct).pow _ _

private theorem power_dvd_sigma {n a : ℕ} (hn : n ≠ 0) (s : Finset ℕ)
    (subset : s ⊆ n.primeFactors) (localDiv : ∀ p ∈ s, a ∣ sigma 1 (p^n.factorization p)) :
    a^s.card ∣ sigma 1 n := by
  calc
    a^s.card = ∏ _p ∈ s, a := (Finset.prod_const _).symm
    _ ∣ ∏ p ∈ s, sigma 1 (p^n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ localDiv
    _ ∣ ∏ p ∈ n.primeFactors, sigma 1 (p^n.factorization p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ subset
    _ = sigma 1 n := (sigma_prime_factor_product hn).symm

private theorem odd_divisor {d n : ℕ} (divides : d ∣ n) (hn : Odd n) : Odd d := by
  obtain ⟨q,rfl⟩ := divides
  have h := Nat.odd_iff.mp hn
  rw [Nat.mul_mod] at h
  apply Nat.odd_iff.mpr
  by_contra! bad
  have zero : d%2=0 := by omega
  simp [zero] at h

private theorem power_cast_four {p e : ℕ} (hp : Odd p) :
    (p : ZMod 4)^e = if p%4=3 ∧ Odd e then 3 else 1 := by
  have oddP := Nat.odd_iff.mp hp
  have castP : (p : ZMod 4) = ((p%4 : ℕ) : ZMod 4) := by simp
  have square : (3 : ZMod 4)^2 = 1 := by decide
  by_cases p3 : p%4=3
  · have pcast : (p : ZMod 4) = 3 := castP.trans (by simp [p3])
    rw [pcast]
    by_cases oe : Odd e
    · rw [if_pos ⟨p3,oe⟩]
      obtain ⟨k,rfl⟩ := oe
      rw [pow_succ,pow_mul,square,one_pow,one_mul]
    · have ep : e=2*(e/2) := by
        have : e%2≠1 := fun h => oe (Nat.odd_iff.mpr h)
        omega
      rw [if_neg (fun h => oe h.2),ep,pow_mul,square,one_pow]
  · have one : p%4=1 := by omega
    have pcast : (p : ZMod 4) = 1 := castP.trans (by simp [one])
    simp [pcast,p3]

private theorem factor_cast_four {n : ℕ} (hn : Odd n) :
    (n : ZMod 4) = 3^(oddExponentPrimesThree n).card := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  have fac : ∏ p ∈ n.primeFactors, p^n.factorization p = n := by
    simpa only [Finsupp.prod,Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn0
  have casted := congrArg (fun k : ℕ => (k : ZMod 4)) fac
  push_cast at casted
  rw [← casted]
  have terms (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p : ZMod 4)^n.factorization p =
        if p%4=3 ∧ Odd (n.factorization p) then 3 else 1 :=
    power_cast_four (odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn)
  rw [Finset.prod_congr rfl terms, Finset.prod_ite]
  simp [oddExponentPrimesThree]

/-- For this excess and residue, there are at most two odd prime exponents,
    and every prime whose exponent is odd is one modulo four. -/
theorem odd_exponents_in_residue_one {n : ℕ} (hn : Odd n) (residue : n%4=1)
    (balance : sigma 1 n = 2*n+2) :
    (oddExponentPrimes n).card ≤ 2 ∧ ∀ p ∈ oddExponentPrimes n, p%4=1 := by
  have hn0 : n ≠ 0 := by omega
  have s8 : sigma 1 n % 8 = 4 := by omega
  have d2 : 2^(oddExponentPrimes n).card ∣ sigma 1 n := by
    refine power_dvd_sigma hn0 _ (Finset.filter_subset _ _) ?_
    intro p mem
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp mem
    have op := Nat.odd_iff.mp (odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn)
    exact (Nat.dvd_iff_mod_eq_zero.mpr (show (p+1)%2=0 by omega)).trans
      (prime_power_pair (Nat.prime_of_mem_primeFactors hp) he)
  have d4 : 4^(oddExponentPrimesThree n).card ∣ sigma 1 n := by
    refine power_dvd_sigma hn0 _ (Finset.filter_subset _ _) ?_
    intro p mem
    obtain ⟨hp, p3, he⟩ := Finset.mem_filter.mp mem
    exact (Nat.dvd_iff_mod_eq_zero.mpr (show (p+1)%4=0 by omega)).trans
      (prime_power_pair (Nat.prime_of_mem_primeFactors hp) he)
  have c2 : (oddExponentPrimes n).card ≤ 2 := by
    by_contra! large
    have d8 : 8 ∣ sigma 1 n := (pow_dvd_pow 2 (show 3≤(oddExponentPrimes n).card by omega)).trans d2
    exact (by omega : ¬ sigma 1 n % 8 = 0) (Nat.dvd_iff_mod_eq_zero.mp d8)
  have c4 : (oddExponentPrimesThree n).card ≤ 1 := by
    by_contra! large
    have d16 : 16 ∣ sigma 1 n :=
      (pow_dvd_pow 4 (show 2≤(oddExponentPrimesThree n).card by omega)).trans d4
    have d8 : 8 ∣ sigma 1 n := (by decide : 8 ∣ 16).trans d16
    exact (by omega : ¬ sigma 1 n % 8 = 0) (Nat.dvd_iff_mod_eq_zero.mp d8)
  have zero : (oddExponentPrimesThree n).card = 0 := by
    by_contra! nz
    have one : (oddExponentPrimesThree n).card=1 := by omega
    have castN : (n : ZMod 4) = 1 := by
      calc (n : ZMod 4) = ((n%4 : ℕ) : ZMod 4) := by simp
           _ = 1 := by simp [residue]
    have eq := factor_cast_four hn
    rw [castN,one,pow_one] at eq
    exact (by decide : (1 : ZMod 4) ≠ 3) eq
  refine ⟨c2,fun p mem => ?_⟩
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp mem
  have op := Nat.odd_iff.mp (odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn)
  by_contra! neq
  have p3 : p%4=3 := by omega
  have contradiction : p ∈ oddExponentPrimesThree n :=
    Finset.mem_filter.mpr ⟨hp,p3,he⟩
  simp [Finset.card_eq_zero.mp zero] at contradiction

private theorem sigma_power_cast_when_one {p e modulus : ℕ} (hp : p.Prime)
    (pc : (p : ZMod modulus) = 1) :
    (sigma 1 (p^e) : ZMod modulus) = ((e+1 : ℕ) : ZMod modulus) := by
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  simp [pc]

private theorem sigma_power_odd {p e : ℕ} (hp : p.Prime) (op : Odd p)
    (even : e%2=0) : Odd (sigma 1 (p^e)) := by
  have pOne : (p : ZMod 2) = 1 :=
    (ZMod.natCast_eq_natCast_iff' p 1 2).mpr (by simpa using Nat.odd_iff.mp op)
  have eq := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp (sigma_power_cast_when_one (e:=e) hp pOne)
  exact Nat.odd_iff.mpr (by omega)

private theorem cast_square_eight {p : ℕ} (hp : Odd p) : (p : ZMod 8)^2 = 1 := by
  have oddP := Nat.odd_iff.mp hp
  have cases : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rw [show (p : ZMod 8) = ((p%8 : ℕ) : ZMod 8) by simp]
  rcases cases with h | h | h | h <;> rw [h] <;> decide

private theorem sigma_power_cast_eight {p : ℕ} (hp : p.Prime) (op : Odd p) (k : ℕ) :
    (sigma 1 (p^(2*k+1)) : ZMod 8) = ((k+1 : ℕ) : ZMod 8)*((p : ZMod 8)+1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  induction k with
  | zero => simp [Finset.sum_range_succ, add_comm]
  | succ k ih =>
    have index : 2*(k+1)+1+1 = 2*k+1+1+1+1 := by omega
    rw [index, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    have ev : (p : ZMod 8)^(2*k+1+1) = 1 := by
      rw [show 2*k+1+1=2*(k+1) by omega, pow_mul, cast_square_eight op, one_pow]
    rw [show (p : ZMod 8)^(2*k+1+1+1) = (p : ZMod 8)^(2*k+1+1)*p from pow_succ _ _, ev]
    ring

private theorem exponent_from_cast_eight {p k : ℕ} (p4 : p%4=1)
    (eq : ((k+1 : ℕ) : ZMod 8)*((p : ZMod 8)+1)=4) : (2*k+1)%8=3 := by
  let i : Fin 8 := ⟨k%8,Nat.mod_lt _ (by decide)⟩
  let j : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩
  have checked : ∀ i j : Fin 8, j.val%4=1 →
      ((i.val+1 : ℕ) : ZMod 8)*((j.val : ZMod 8)+1)=4 → (2*i.val+1)%8=3 := by
    decide +kernel
  have castEq : ((i.val+1 : ℕ) : ZMod 8)*((j.val : ZMod 8)+1)=4 := by
    simpa [i,j,Nat.cast_add] using eq
  have res := checked i j (by dsimp [j]; omega) castEq
  dsimp [i] at res
  omega

private theorem odd_remaining_product {n : ℕ} (hn : Odd n) (s : Finset ℕ)
    (subset : s ⊆ n.primeFactors) (evens : ∀ p ∈ s, (n.factorization p)%2=0) :
    Odd (∏ p ∈ s, sigma 1 (p^n.factorization p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s absent ih =>
    have hp := subset (Finset.mem_insert_self p s)
    have prime := Nat.prime_of_mem_primeFactors hp
    have oddP := odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn
    rw [Finset.prod_insert absent]
    exact (sigma_power_odd prime oddP (evens p (Finset.mem_insert_self p s))).mul
      (ih (fun q hq => subset (Finset.mem_insert_of_mem hq))
        (fun q hq => evens q (Finset.mem_insert_of_mem hq)))

private theorem four_mul_cast_of_odd {q : ℕ} (hq : Odd q) :
    4*(q : ZMod 8) = 4 := by
  have oddQ := Nat.odd_iff.mp hq
  have cases : q%8=1 ∨ q%8=3 ∨ q%8=5 ∨ q%8=7 := by omega
  rw [show (q : ZMod 8) = ((q%8 : ℕ) : ZMod 8) by simp]
  rcases cases with h | h | h | h <;> rw [h] <;> decide

/-- The candidate has either one odd exponent equal to three modulo eight,
    or two odd exponents each equal to one modulo four. -/
theorem residue_one_exponents {n : ℕ} (hn : Odd n) (residue : n%4=1)
    (balance : sigma 1 n = 2*n+2) :
    ((oddExponentPrimes n).card=1 ∧
      ∀ p ∈ oddExponentPrimes n, (n.factorization p)%8=3) ∨
    ((oddExponentPrimes n).card=2 ∧
      ∀ p ∈ oddExponentPrimes n, (n.factorization p)%4=1) := by
  have hn0 : n ≠ 0 := by omega
  have s8 : sigma 1 n % 8=4 := by omega
  have limits := odd_exponents_in_residue_one hn residue balance
  have none : (oddExponentPrimes n).Nonempty := by
    by_contra empty
    have allEven (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p%2=0 := by
      by_contra! nonzero
      have ho : Odd (n.factorization p) := Nat.odd_iff.mpr (by omega)
      have existsP : (oddExponentPrimes n).Nonempty :=
        ⟨p,Finset.mem_filter.mpr ⟨hp,ho⟩⟩
      exact empty existsP
    have oddSum := odd_remaining_product hn n.primeFactors (fun _ hp => hp) allEven
    rw [← sigma_prime_factor_product hn0] at oddSum
    have parity := Nat.odd_iff.mp oddSum
    omega
  have cardPos := Finset.card_pos.mpr none
  by_cases one : (oddExponentPrimes n).card=1
  · left
    refine ⟨one,fun p mem => ?_⟩
    obtain ⟨u,singleton⟩ := Finset.card_eq_one.mp one
    have equal : p=u := Finset.mem_singleton.mp (singleton ▸ mem)
    have singled : oddExponentPrimes n = {p} := by rwa [equal]
    obtain ⟨hp,ep⟩ := Finset.mem_filter.mp mem
    let s := n.primeFactors.erase p
    let q := ∏ a ∈ s, sigma 1 (a^n.factorization a)
    have oddQ : Odd q := by
      refine odd_remaining_product hn s (Finset.erase_subset _ _) ?_
      intro a ha
      obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
      by_contra! nonzero
      have ho : Odd (n.factorization a) := Nat.odd_iff.mpr (by omega)
      have inFilter : a ∈ oddExponentPrimes n := Finset.mem_filter.mpr ⟨ha,ho⟩
      exact ne (Finset.mem_singleton.mp (singled ▸ inFilter))
    have prod : q*sigma 1 (p^n.factorization p) = sigma 1 n := by
      rw [sigma_prime_factor_product hn0]
      exact Finset.prod_erase_mul _ _ hp
    have cast4 : (sigma 1 n : ZMod 8)=4 :=
      (ZMod.natCast_eq_natCast_iff' _ 4 8).mpr (by simpa using s8)
    have mult : (sigma 1 (p^n.factorization p) : ZMod 8)*(q : ZMod 8)=4 := by
      have castProd := congrArg (fun k : ℕ => (k : ZMod 8)) prod
      push_cast at castProd
      rw [mul_comm,castProd,cast4]
    have eq : (sigma 1 (p^n.factorization p) : ZMod 8)=4 := by
      calc
        _ = (sigma 1 (p^n.factorization p) : ZMod 8)*(q : ZMod 8)*(q : ZMod 8) := by
          rw [mul_assoc,← pow_two,cast_square_eight oddQ,mul_one]
        _ = 4 := by rw [mult,four_mul_cast_of_odd oddQ]
    obtain ⟨k,exp⟩ := ep
    have pp := Nat.prime_of_mem_primeFactors hp
    have op := odd_divisor (Nat.dvd_of_mem_primeFactors hp) hn
    rw [exp,sigma_power_cast_eight pp op k] at eq
    rw [exp]
    exact exponent_from_cast_eight (limits.2 p mem) eq
  · right
    have two : (oddExponentPrimes n).card=2 := by omega
    refine ⟨two,fun p mem => ?_⟩
    obtain ⟨hp,ep⟩ := Finset.mem_filter.mp mem
    have epOdd := Nat.odd_iff.mp ep
    by_contra! bad
    have ep3 : n.factorization p%4=3 := by omega
    have pOne : (p : ZMod 4)=1 :=
      (ZMod.natCast_eq_natCast_iff' p 1 4).mpr (by simpa using limits.2 p mem)
    have castS := sigma_power_cast_when_one (e := n.factorization p) (Nat.prime_of_mem_primeFactors hp) pOne
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ 4).mp castS
    have pFour : 4 ∣ sigma 1 (p^n.factorization p) :=
      Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have other : ∃ q ∈ oddExponentPrimes n, q≠p := by
      by_contra! all
      have subset : oddExponentPrimes n ⊆ ({p} : Finset ℕ) :=
        fun q hq => Finset.mem_singleton.mpr (all q hq)
      have impossible := Finset.card_le_card subset
      simp [two] at impossible
    obtain ⟨q,memQ,ne⟩ := other
    obtain ⟨hq,eq⟩ := Finset.mem_filter.mp memQ
    have qOdd := Nat.odd_iff.mp (odd_divisor (Nat.dvd_of_mem_primeFactors hq) hn)
    have qTwo : 2 ∣ sigma 1 (q^n.factorization q) :=
      (Nat.dvd_iff_mod_eq_zero.mpr (show (q+1)%2=0 by omega)).trans
        (prime_power_pair (Nat.prime_of_mem_primeFactors hq) eq)
    have pair : 8 ∣ ∏ a ∈ ({p,q} : Finset ℕ), sigma 1 (a^n.factorization a) := by
      simpa [ne.symm] using Nat.mul_dvd_mul pFour qTwo
    have subset : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have divides := pair.trans (Finset.prod_dvd_prod_of_subset _ _ _ subset)
    rw [← sigma_prime_factor_product hn0] at divides
    exact (by omega : ¬ sigma 1 n % 8=0) (Nat.dvd_iff_mod_eq_zero.mp divides)

/-- An exact prime power divisor must divide a small expression in the
    divisor sum of its coprime cofactor. -/
theorem prime_power_divisibility {b p e : ℕ} (prime : p.Prime) (cop : b.Coprime p)
    (balance : sigma 1 (b*p^e) = 2*(b*p^e)+2) :
    p^e ∣ sigma 1 b+2*(p-1) := by
  have copPower : b.Coprime (p^e) := cop.pow_right _
  rw [isMultiplicative_sigma.map_mul_of_coprime copPower] at balance
  have geo : sigma 1 (p^e)*(p-1)+1=p^(e+1) := by
    rw [sigma_one_apply_prime_pow prime]
    simpa only [Nat.sub_add_cancel prime.one_lt.le] using
      geom_sum_mul_add (p-1) (e+1)
  have identity :
      p^e*(sigma 1 b*p) =
        (2*b*(p-1))*p^e+(sigma 1 b+2*(p-1)) := by
    calc
      p^e*(sigma 1 b*p) = sigma 1 b*p^(e+1) := by rw [pow_succ]; ring
      _ = sigma 1 b*(sigma 1 (p^e)*(p-1)+1) := by rw [geo]
      _ = (sigma 1 b*sigma 1 (p^e))*(p-1)+sigma 1 b := by ring
      _ = (2*(b*p^e)+2)*(p-1)+sigma 1 b := by rw [balance]
      _ = _ := by ring
  exact (Nat.dvd_add_right (dvd_mul_left (p^e) (2*b*(p-1)))).mp
    (identity ▸ dvd_mul_right (p^e) (sigma 1 b*p))

private theorem sigma_ne_two (b : ℕ) : sigma 1 b ≠ 2 := by
  by_cases bz : b=0
  · subst b
    decide
  by_cases bo : b=1
  · subst b
    decide
  have hb : 1 < b := by omega
  have sub : ({1,b} : Finset ℕ) ⊆ b.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr bz
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl,bz⟩
  have low := Finset.sum_le_sum_of_subset (f:=id) sub
  have oneNe : 1 ≠ b := by omega
  simp [oneNe,← sigma_one_apply] at low
  omega

private theorem sigma_prime_step (p e : ℕ) (pp : p.Prime) :
    sigma 1 (p^(e+1)) = p*sigma 1 (p^e)+1 := by
  rw [sigma_one_apply_prime_pow pp, sigma_one_apply_prime_pow pp, Finset.sum_range_succ']
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  simp [mul_comm,add_comm]

private theorem remove_one_prime {b p e : ℕ} (pp : p.Prime) (pLarge : 2<p)
    (cop : b.Coprime p) (balance : sigma 1 (b*p^(e+1))=2*(b*p^(e+1))+2) :
    sigma 1 (b*p^e) < 2*(b*p^e) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (e+1)),
    sigma_prime_step p e pp] at balance
  have step : p*sigma 1 (b*p^e)+sigma 1 b=2*(b*p^e)*p+2 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right e)]
    simpa only [pow_succ,mul_add,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using balance
  by_contra! le
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have jp : p*j+sigma 1 b=2 := by
    rw [hj,mul_add] at step
    have exchange : p*(2*(b*p^e))=2*(b*p^e)*p := by ring
    omega
  have jzero : j=0 := by
    by_contra! nz
    have lower := Nat.mul_le_mul_left p (show 1≤j by omega)
    rw [Nat.mul_one] at lower
    omega
  exfalso
  exact sigma_ne_two b (by simpa [jzero] using jp)

private theorem abundancyIndex_lt_two_iff {n : ℕ} (hn : 0<n) :
    n.abundancyIndex < 2 ↔ sigma 1 n < 2*n := by
  rw [Nat.abundancyIndex,← sigma_one_apply,div_lt_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast Iff.rfl

/-- An odd number of excess two has deficient proper divisors.
    It suffices to show deficiency after removing one prime factor. -/
theorem proper_divisors_deficient {n : ℕ} (hn : Odd n)
    (balance : sigma 1 n=2*n+2) :
    ∀ d ∈ n.properDivisors, sigma 1 d < 2*d := by
  intro d hd
  have nn : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  obtain ⟨q,hq,nFactor⟩ := (Nat.mem_properDivisors_iff_exists nn).mp hd
  obtain ⟨p,pp,pq⟩ := Nat.exists_prime_and_dvd (show q≠1 by omega)
  have pn : p ∣ n := pq.trans ⟨d,by rw [nFactor,mul_comm]⟩
  have oddP := Nat.odd_iff.mp (odd_divisor pn hn)
  have pLarge : 2<p := by have := pp.two_le; omega
  obtain ⟨e,exp⟩ := Nat.exists_eq_succ_of_ne_zero (pp.factorization_pos_of_dvd nn pn).ne'
  let b := n / p^(n.factorization p)
  have exponent : n.factorization p = e+1 := exp
  have same : b*p^(e+1)=n := by
    rw [mul_comm,← exponent]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have cop : b.Coprime p := (Nat.coprime_ordCompl pp nn).symm
  have reduced := remove_one_prime pp pLarge cop (by rwa [same])
  have smallerPositive : 0<b*p^e := by
    have reconstructed : (b*p^e)*p=n := by rw [mul_assoc,← pow_succ,same]
    by_contra! z
    have hz : b*p^e=0 := by omega
    rw [hz,zero_mul] at reconstructed
    exact nn reconstructed.symm
  obtain ⟨j,qj⟩ := pq
  have divides : d ∣ b*p^e := by
    refine ⟨j, Nat.eq_of_mul_eq_mul_left pp.pos ?_⟩
    calc
      p*(b*p^e) = n := by rw [mul_left_comm,← pow_succ',same]
      _ = d*q := nFactor
      _ = p*(d*j) := by rw [qj]; ring
  exact (abundancyIndex_lt_two_iff (Nat.pos_of_mem_properDivisors hd)).mp
    ((Nat.abundancyIndex_le_of_dvd smallerPositive.ne' divides).trans_lt
      ((abundancyIndex_lt_two_iff smallerPositive).mpr reduced))

theorem two_not_divisor_sum {n : ℕ} (hn : Odd n) :
    ∀ s ⊆ n.divisors, ∑ d ∈ s, d ≠ 2 := by
  intro s sub eq
  have onlyOne : s ⊆ ({1} : Finset ℕ) := by
    intro d mem
    have upper : d ≤ 2 := by
      rw [← eq]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) mem
    have oddD := Nat.odd_iff.mp (odd_divisor (Nat.dvd_of_mem_divisors (sub mem)) hn)
    exact Finset.mem_singleton.mpr (by omega)
  have low := Finset.sum_le_sum_of_subset (f := id) onlyOne
  simp [eq] at low

private theorem residue_three_requires_prime {n : ℕ} (hn : Odd n) (residue : n%4=3) :
    (oddExponentPrimesThree n).Nonempty := by
  by_contra empty
  have zero : (oddExponentPrimesThree n).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
  have castN : (n : ZMod 4) = 3 :=
    (ZMod.natCast_eq_natCast_iff' n 3 4).mpr (by simpa using residue)
  have eq := factor_cast_four hn
  rw [castN,zero,pow_zero] at eq
  exact (by decide : (3 : ZMod 4) ≠ 1) eq

/-- A sum of distinct positive odd divisors cannot be two. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ∀ s ⊆ n.divisors, ∑ d ∈ s, d ≠ 2

/-- Find an odd number of excess two in either allowed residue class,
    with the corresponding necessary factorization restrictions. -/
def H2 : Prop := ∃ n : ℕ, sigma 1 n=2*n+2 ∧
  (∀ d ∈ n.properDivisors, sigma 1 d < 2*d) ∧
  ((n%4=1 ∧ (∀ p ∈ oddExponentPrimes n, p%4=1) ∧
    (((oddExponentPrimes n).card=1 ∧
       ∀ p ∈ oddExponentPrimes n, (n.factorization p)%8=3) ∨
     ((oddExponentPrimes n).card=2 ∧
       ∀ p ∈ oddExponentPrimes n, (n.factorization p)%4=1))) ∨
   (n%4=3 ∧ (oddExponentPrimesThree n).Nonempty))

/-- The residue and exponent filters preserve every odd solution of the balance. -/
theorem excess_two_criterion :
    H2 ↔ ∃ n : ℕ, Odd n ∧ sigma 1 n=2*n+2 := by
  constructor
  · rintro ⟨n,eq,_,residues⟩
    have hn : Odd n := Nat.odd_iff.mpr (by
      rcases residues with ⟨one,_,_⟩ | ⟨three,_⟩ <;> omega)
    exact ⟨n,hn,eq⟩
  · rintro ⟨n,hn,eq⟩
    have oddN := Nat.odd_iff.mp hn
    have deficient := proper_divisors_deficient hn eq
    rcases (show n%4=1 ∨ n%4=3 by omega) with one | three
    · exact ⟨n,eq,deficient,Or.inl ⟨one,(odd_exponents_in_residue_one hn one eq).2,
          residue_one_exponents hn one eq⟩⟩
    · exact ⟨n,eq,deficient,Or.inr ⟨three,residue_three_requires_prime hn three⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2.H2 := by
  intro gap hit
  obtain ⟨n,hn,eq⟩ := excess_two_criterion.mp hit
  refine ⟨n,1,2,hn,by decide,by simp,by decide,?_,by simp,gap n hn⟩
  simpa [sigma_one_apply] using eq

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R3
