import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# Imprimitive binary primes for a fixed one-prime-power core

The balance identity shows that the odd part of 1 + c is squarefree and coprime to the
binary source 2^a + 1. A prime dividing both a and the binary source must divide c,
with strictly smaller valuation in a. Thus their gcd is 1 or a proper prime-power
divisor of c. We take the finite maximum of the latter bounds.

The counted finset is computed from a and c alone. Every simple binary prime has
valuation one, misses a and is non-Wieferich to base 2. The exact_filter identity
proves that imposing these tests and eliminating S from the counted set is exact.

The balance decomposition and order dichotomy come from the merged parent chain,
including mattdorman's #52801. Desk note #286034 by stephentaylor-com identified
that binary primes away from the core enter with valuation one.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2 (factorization_prod_apply)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1 (u_eq_mul_of_single_pow)

private theorem simple_product {p : ℕ} (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  rw [factorization_prod_apply S (fun x => x) (fun x hx => (hp x hx).ne_zero)]
  calc ∑ q ∈ S, q.factorization p = ∑ q ∈ S, if q = p then 1 else 0 := by
         apply sum_congr rfl
         intro q hq
         rw [(hp q hq).factorization]
         by_cases h : q = p
         · subst q
           simp
         · rw [if_neg h, Finsupp.single_eq_of_ne (Ne.symm h)]
       _ = _ := by simp

private theorem odd_capacity {c a : ℕ} {S : Finset ℕ} (cp : 0 < c)
    (prime : ∀ q ∈ S, q.Prime)
    (balance : (1 + 2 ^ a) * (1 + c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    {p : ℕ} (_pp : p.Prime) (p2 : p ≠ 2) :
    (2 ^ a + 1).factorization p + (1 + c).factorization p ≤ c.factorization p + (if p ∈ S then 1 else 0) := by
  have nz : ∏ q ∈ S, q ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have dv : (2 ^ a + 1) * (1 + c) ∣ (2 * (2 ^ a * c)) * (∏ q ∈ S, q) := by
    rw [← balance, add_comm (2 ^ a) 1]
    exact dvd_mul_right _ _
  have fac := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr dv p
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) nz, Finsupp.add_apply, simple_product S prime,
    Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) cp.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_of_ne p2, Finsupp.single_eq_of_ne p2] at fac
  simpa using fac

/-- Odd prime capacities force disjoint binary and core source supports. They also
force the odd part of the core source to be squarefree. -/
theorem source_coprime {c a : ℕ} {S : Finset ℕ} (cp : 0 < c) (ap : 0 < a)
    (prime : ∀ q ∈ S, q.Prime)
    (balance : (1 + 2 ^ a) * (1 + c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (2 ^ a + 1).Coprime (1 + c) ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 1 + c := by
  have nodv {p : ℕ} (pp : p.Prime) (d : p ∣ 1 + c) : ¬ p ∣ c :=
    fun dc => pp.not_dvd_one ((Nat.dvd_add_left dc).mp d)
  constructor
  · apply Nat.coprime_of_dvd
    intro p pp hbin hc
    have p2 : p ≠ 2 := by
      rintro rfl
      have even := dvd_pow_self 2 ap.ne'
      omega
    have cap := odd_capacity cp prime balance pp p2
    have bi := pp.factorization_pos_of_dvd (by positivity : 2 ^ a + 1 ≠ 0) hbin
    have co := pp.factorization_pos_of_dvd (by positivity : 1 + c ≠ 0) hc
    rw [Nat.factorization_eq_zero_of_not_dvd (nodv pp hc)] at cap
    split at cap <;> omega
  · intro p pp p2 hs
    have hd := (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans hs
    have co := (pp.pow_dvd_iff_le_factorization (by positivity : 1 + c ≠ 0)).mp hs
    have cap := odd_capacity cp prime balance pp p2
    rw [Nat.factorization_eq_zero_of_not_dvd (nodv pp hd)] at cap
    split at cap <;> omega

/-- If p is an odd binary prime and also divides the exponent, its power in
the exponent is strictly smaller than its power in the repeated core. -/
theorem exponent_capacity {c a : ℕ} {S : Finset ℕ} (cp : 0 < c) (ap : 0 < a)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (balance : (1 + 2 ^ a) * (1 + c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (bin : p ∣ 2 ^ a + 1) (in_exp : p ∣ a) :
    p ∣ c ∧ a.factorization p < c.factorization p := by
  let : Fact p.Prime := ⟨pp⟩
  have p_odd := pp.odd_of_ne_two p2
  let d := a / p ^ a.factorization p
  have split_a : a = d * p ^ a.factorization p := (Nat.ordProj_mul_ordCompl_eq_self a p).symm.trans (mul_comm _ _)
  have root : p ∣ 2 ^ d + 1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ p).mpr bin
    push_cast at hh
    have hx : (2:ZMod p) ^ a =  - 1 := eq_neg_of_add_eq_zero_left hh
    rw [split_a, pow_mul] at hx
    have frob : ∀ (x : ZMod p) (k : ℕ), x ^ (p ^ k) = x := by
      intro x k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    rw [frob] at hx
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hx, neg_add_cancel]
  have pnot2 : ¬ p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have dnon : ¬ p ∣ 2 ^ d := fun h => pnot2 (pp.dvd_of_dvd_pow h)
  have lte := padicValNat.pow_add_pow p_odd root dnon (p_odd.pow (n := a.factorization p))
  rw [one_pow, ← pow_mul, ← split_a] at lte
  rw [← Nat.factorization_def _ pp, ← Nat.factorization_def _ pp, ← Nat.factorization_def _ pp,
    pp.factorization_pow, Finsupp.single_eq_same] at lte
  have base := pp.factorization_pos_of_dvd (by positivity : 2 ^ d + 1 ≠ 0) root
  have pos := pp.factorization_pos_of_dvd ap.ne' in_exp
  have cap := odd_capacity cp (fun q hq => (prime q hq).1) balance pp p2
  have core : p ∣ c := by
    by_contra nc
    rw [Nat.factorization_eq_zero_of_not_dvd nc] at cap
    split at cap <;> omega
  have out : p ∉ S := fun h => (prime p h).2 (dvd_mul_of_dvd_right core (2 ^ a))
  rw [if_neg out] at cap
  exact ⟨core, by omega⟩

/-- GCD values are divisors of the fixed core; a further copy of each of
their prime factors still fits in the core. -/
theorem gcd_capacity {c a : ℕ} {S : Finset ℕ} (cp : 0 < c) (ap : 0 < a)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (balance : (1 + 2 ^ a) * (1 + c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    let z := a.gcd (2 ^ a + 1)
    z ∣ c ∧ ∀ p ∈ z.primeFactors, p * z ∣ c := by
  let z := a.gcd (2 ^ a + 1)
  have nz : z ≠ 0 := Nat.gcd_ne_zero_left ap.ne'
  have va : ∀p, z.factorization p ≤ a.factorization p :=
    (Nat.factorization_le_iff_dvd nz ap.ne').mpr (Nat.gcd_dvd_left _ _)
  have strict {p : ℕ} (mem : p ∈ z.primeFactors) : z.factorization p < c.factorization p := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have div := Nat.dvd_of_mem_primeFactors mem
    have da := div.trans (Nat.gcd_dvd_left _ _)
    have db := div.trans (Nat.gcd_dvd_right _ _)
    have p2 : p ≠ 2 := by
      rintro rfl
      have ev := dvd_pow_self 2 ap.ne'
      omega
    exact lt_of_le_of_lt (va p) (exponent_capacity cp ap prime balance pp p2 db da).2
  have leq (p : ℕ) : z.factorization p ≤ c.factorization p := by
    by_cases mem : p ∈ z.primeFactors
    · exact (strict mem).le
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at mem
      rw [mem]
      exact Nat.zero_le _
  refine ⟨(Nat.factorization_le_iff_dvd nz cp.ne').mp leq, ?_⟩
  intro p mem
  have pp := Nat.prime_of_mem_primeFactors mem
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero pp.ne_zero nz) cp.ne').mp
  intro q
  rw [Nat.factorization_mul pp.ne_zero nz, Finsupp.add_apply, pp.factorization]
  by_cases eq : q = p
  · subst q
    rw [Finsupp.single_eq_same]
    have := strict mem
    omega
  · rw [Finsupp.single_eq_of_ne eq, zero_add]
    exact leq q

/-- In particular two distinct primes in gcd(a,2^a+1) exclude this single-core case. -/
theorem no_two_collisions {c a : ℕ} {S : Finset ℕ} (cp : 0 < c) (ap : 0 < a)
    (single : c.primeFactors.card = 1)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (balance : (1 + 2 ^ a) * (1 + c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (a.gcd (2 ^ a + 1)).primeFactors.card ≤ 1 := by
  have sub := Nat.primeFactors_mono (gcd_capacity cp ap prime balance).1 cp.ne'
  exact (Finset.card_le_card sub).trans single.le

/-- A simple binary source misses the exponent and is not a base-2
Wieferich prime. This uses the exact prime capacity, not an assumption about
the distribution of Wieferich primes. -/
theorem simple_sieve {c a : ℕ} {S : Finset ℕ} (cp : 0 < c) (ap : 0 < a)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (balance : (1 + 2 ^ a) * (1 + c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    {p : ℕ} (pm : p ∈ S) (bin : p ∣ 2 ^ a + 1) :
    ¬ p ∣ a ∧ (2 ^ a + 1).factorization p = 1 ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  obtain ⟨pp, nbase⟩ := prime p pm
  have p2 : p ≠ 2 := by
    rintro rfl
    exact nbase (dvd_mul_of_dvd_left (dvd_pow_self 2 ap.ne') c)
  have not2 : ¬ p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have nc : ¬ p ∣ c := fun h => nbase (dvd_mul_of_dvd_right h (2 ^ a))
  have na : ¬ p ∣ a := fun ha => nc (exponent_capacity cp ap prime balance pp p2 bin ha).1
  have cap := odd_capacity cp (fun q hq => (prime q hq).1) balance pp p2
  rw [if_pos pm, Nat.factorization_eq_zero_of_not_dvd nc] at cap
  have bpos := pp.factorization_pos_of_dvd (by positivity : 2 ^ a + 1 ≠ 0) bin
  have beq : (2 ^ a + 1).factorization p = 1 := by omega
  refine ⟨na, beq, ?_⟩
  let : Fact p.Prime := ⟨pp⟩
  have pgt := pp.two_le
  have ppred : 0 < p - 1 := by omega
  have npred : ¬ p ∣ p - 1 := fun h => (by have := Nat.le_of_dvd ppred h; omega)
  have two_a : 1 < 2 ^ a := Nat.one_lt_pow ap.ne' (by decide)
  have two_double : 1 < 2 ^ (2 * a) := Nat.one_lt_pow (by omega) (by decide)
  have diff : 2 ^ (2 * a) - 1 = (2 ^ a + 1) * (2 ^ a - 1) := by
    rw [mul_comm 2 a, pow_mul]
    simpa using Nat.pow_two_sub_pow_two (2 ^ a) 1
  have minus : ¬ p ∣ 2 ^ a - 1 := by
    intro old
    have d2 := Nat.dvd_sub bin old
    rw [show 2 ^ a + 1 - (2 ^ a - 1) = 2 by omega] at d2
    exact not2 d2
  have dw : p ∣ 2 ^ (2 * a) - 1 := by rw [diff]; exact dvd_mul_of_dvd_left bin _
  have val : (2 ^ (2 * a) - 1).factorization p = 1 := by
    rw [diff, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply, beq,
      Nat.factorization_eq_zero_of_not_dvd minus, add_zero]
  have lte := padicValNat.pow_sub_pow (pp.odd_of_ne_two p2) (y := 1) two_double dw
    (fun h => not2 (pp.dvd_of_dvd_pow h)) ppred.ne'
  rw [one_pow, ← pow_mul, ← Nat.factorization_def _ pp, ← Nat.factorization_def _ pp, ← Nat.factorization_def _ pp,
    val, Nat.factorization_eq_zero_of_not_dvd npred, add_zero] at lte
  intro bad
  have dbl : p ^ 2 ∣ 2 ^ ((2 * a) * (p - 1)) - 1 := bad.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left _ _))
  have h := (pp.pow_dvd_iff_le_factorization (by
    have gt : 1 < 2 ^ ((2 * a) * (p - 1)) := Nat.one_lt_pow (Nat.mul_pos (by omega) ppred).ne' (by decide)
    omega)).mp dbl
  omega

/-- On a balanced instance the counted finset is an arithmetic function of
a and c. Both membership in the unknown set S and all half-order tests can
be eliminated. -/
theorem exact_filter {c a : ℕ} {S : Finset ℕ} (cp : 0 < c) (ap : 0 < a)
    (prime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (balance : (1 + 2 ^ a) * (1 + c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2:ZMod p) < 2 * a ∧
      orderOf (2:ZMod p) / 2 ∣ a ∧ 3 * (orderOf (2:ZMod p) / 2) ≤ a ∧ p ∣ 2 ^ (orderOf (2:ZMod p) / 2) + 1) =
    (2 ^ a + 1).primeFactors.filter (fun p => orderOf (2:ZMod p) < 2 * a ∧ ¬ p ∣ c ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) := by
  ext p
  constructor
  · intro inS
    obtain ⟨pm, bin, lt, _, _, _⟩ := mem_filter.mp inS
    obtain ⟨na, _, nw⟩ := simple_sieve cp ap prime balance pm bin
    obtain ⟨pp, pn⟩ := prime p pm
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, bin, by positivity⟩, lt,
      fun d => pn (dvd_mul_of_dvd_right d _), na, nw⟩
  · intro inB
    obtain ⟨pb, lt, nc, _, _⟩ := mem_filter.mp inB
    have pp := Nat.prime_of_mem_primeFactors pb
    have bin := Nat.dvd_of_mem_primeFactors pb
    have p2 : p ≠ 2 := by
      rintro rfl
      have ev := dvd_pow_self 2 ap.ne'
      omega
    have pm : p ∈ S := by
      by_contra ns
      have cap := odd_capacity cp (fun q hq => (prime q hq).1) balance pp p2
      rw [if_neg ns, Nat.factorization_eq_zero_of_not_dvd nc] at cap
      have pos := pp.factorization_pos_of_dvd (by positivity : 2 ^ a + 1 ≠ 0) bin
      omega
    obtain ⟨_, cases⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1.simple_fermat_order_dichotomy
      pp p2 bin ap
    rcases cases with ⟨bad, _, _⟩|⟨_, d, m, h, _⟩
    · omega
    · exact mem_filter.mpr ⟨pm, bin, lt, d, m, h⟩

/-- The binary support is coprime to the exponent. Bound the explicit
arithmetic count on feasible exponents for each admissible core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 1 + c) →
    ∃ M : ℕ,
    ∀ a : ℕ, 5 ≤ a → 3 * 2 ^ a.factorization 2 ≤ a →
      a.gcd (2 ^ a + 1) = 1 → (2 ^ a + 1).Coprime (1 + c) →
      (∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + c)) ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) ∧
        (1 + 2 ^ a) * (1 + c) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) ∧
        S.card + (1 + c).factorization 2 ≤ a + 1) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2:ZMod p) < 2 * a ∧
        ¬ p ∣ c ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)).card ≤ M

/-- Fix one nontrivial collision prime power before choosing the bound.
There are only finitely many choices for each fixed core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 1 + c) →
    ∀ g : {g // g ∈ c.properDivisors.filter (fun g => 1 < g ∧ g.primeFactors.card = 1 ∧
      ∀ p ∈ g.primeFactors, p * g ∣ c)}, ∃ M : ℕ,
    ∀ a : ℕ, 5 ≤ a → 3 * 2 ^ a.factorization 2 ≤ a →
      a.gcd (2 ^ a + 1) = g.val → (2 ^ a + 1).Coprime (1 + c) →
      (∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + c)) ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) ∧
        (1 + 2 ^ a) * (1 + c) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) ∧
        S.card + (1 + c).factorization 2 ≤ a + 1) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2:ZMod p) < 2 * a ∧
        ¬ p ∣ c ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  intro one many c odd powerful single notnine large
  have cp := odd.pos
  by_cases square : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ^ 2 ∣ 1 + c
  · obtain ⟨M, hM⟩ := one c odd powerful single notnine large square
    choose K hK using many c odd powerful single notnine large square
    refine ⟨max M (Finset.univ.sup K), fun a S => ?_⟩
    dsimp only
    intro five four sub prime balance size shape
    have ap : 0 < a := by omega
    have u := u_eq_mul_of_single_pow odd single five
    dsimp only at u
    rw [u] at sub balance
    have cop := (source_coprime cp ap (fun q hq => (prime q hq).1) balance).1
    rw [exact_filter cp ap prime balance]
    by_cases no_collision : a.gcd (2 ^ a + 1) = 1
    · exact (hM a five shape no_collision cop ⟨S, four, sub, prime, balance, size⟩).trans (le_max_left _ _)
    · let z := a.gcd (2 ^ a + 1)
      have nz : z ≠ 0 := Nat.gcd_ne_zero_left ap.ne'
      have not_one : z ≠ 1 := no_collision
      obtain ⟨p, pp, pz⟩ := Nat.exists_prime_and_dvd not_one
      have pm : p ∈ z.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, pz, nz⟩
      obtain ⟨zc, more⟩ := gcd_capacity cp ap prime balance
      have fit := Nat.le_of_dvd cp (more p pm)
      have lt : z < p * z := by simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt (Nat.pos_of_ne_zero nz)
      have upper := no_two_collisions cp ap single prime balance
      have lower := Finset.card_pos.mpr (show z.primeFactors.Nonempty from ⟨p, pm⟩)
      change z.primeFactors.card ≤ 1 at upper
      have mk : z ∈ c.properDivisors.filter (fun g => 1 < g ∧ g.primeFactors.card = 1 ∧ ∀ t ∈ g.primeFactors, t * g ∣ c) :=
        Finset.mem_filter.mpr ⟨Nat.mem_properDivisors.mpr ⟨zc, lt_of_lt_of_le lt fit⟩, by omega, by omega, more⟩
      let g : {g // g ∈ c.properDivisors.filter (fun g => 1 < g ∧ g.primeFactors.card = 1 ∧
          ∀ p ∈ g.primeFactors, p * g ∣ c)} := ⟨z, mk⟩
      exact (hK g a five shape rfl cop ⟨S, four, sub, prime, balance, size⟩).trans
        ((Finset.le_sup (f := K) (Finset.mem_univ g)).trans (le_max_right _ _))
  · refine ⟨0, fun a S => ?_⟩
    dsimp only
    intro five _ _ prime balance _ _
    have u := u_eq_mul_of_single_pow odd single five
    dsimp only at u
    rw [u] at balance
    exact False.elim (square (source_coprime cp (by omega) (fun q hq => (prime q hq).1) balance).2)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
