import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3
-- Credit: @archittyagi06


/-!
The normalized balance has two odd prime factors congruent to two modulo three
available to seed factors congruent to three modulo eight. They are eleven and
the unique simple component whose successor supplies the remaining factor of
three. Distinct seed factors cannot consume the same prime, since each of
these primes appears once on the right of the balance.

If eleven divides the seed, the count modulo eight rules out every further
seed prime congruent to three modulo eight, apart from three itself. Applying
the same count to the seed with exponent divided by five yields a contradiction.
Otherwise there is exactly one additional seed prime congruent to three modulo
eight. Every prime divisor of the exponent requires such a prime. The gcd
identity for powers of two shows that two distinct prime divisors cannot
share it. The open bounds concern prime exponents and proper prime powers.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1

private theorem member_of_left_dvd {U : Finset ℕ} {b C x p : ℕ}
    (hU : ∀ q ∈ U, q.Prime) (hp : p.Prime) (hp2 : p ≠ 2) (hpC : ¬p ∣ C)
    (heq : x * (∏ q ∈ U, (q + 1)) = (2 ^ b * C) * ∏ q ∈ U, q)
    (hd : p ∣ x * ∏ q ∈ U, (q + 1)) : p ∈ U := by
  rw [heq] at hd
  have hpow : ¬ p ∣ 2 ^ b := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hprod := (hp.dvd_mul.mp hd).resolve_left fun h =>
    (hp.dvd_mul.mp h).elim hpow hpC
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hU q hq)).mp hpq]

private theorem odd_multiple_lift {a d q : ℕ}
    (ha : Odd a) (hd : d ∣ a) (hq : q ∣ 2 ^ d + 1) : q ∣ 2 ^ a + 1 := by
  obtain ⟨w, rfl⟩ := hd
  have hw := (Nat.odd_mul.mp ha).2
  rw [pow_mul]
  exact hq.trans (by simpa using
    (Odd.nat_add_dvd_pow_add_pow (x := 2 ^ d) (y := 1) hw))

theorem seed_excludes_eleven_and_thirteen {a b : ℕ} {U : Finset ℕ}
    (ha : Odd a) (hU : ∀ q ∈ U, q.Prime)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q) :
    ¬11 ∣ a ∧ ¬13 ∣ a := by
  have hm : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ 9 * 367 * 11 * 13 * 19 →
      p ∣ (2 ^ a + 1) * ∏ q ∈ U, (q + 1) → p ∈ U :=
    fun p hp hp2 hpC hd => member_of_left_dvd hU hp hp2 hpC heq hd
  have h683 : 683 ∉ U := by
    intro hu
    have htwo : 2 ≤ (683 + 1 : ℕ).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
    have hle : (683 + 1 : ℕ).factorization 3 ≤ ∑ q ∈ U, (q + 1).factorization 3 :=
      Finset.single_le_sum (f := fun q : ℕ => (q + 1).factorization 3)
        (fun _ _ => Nat.zero_le _) hu
    omega
  constructor
  · intro h11
    exact h683 (hm 683 (by norm_num) (by decide) (by decide)
      ((odd_multiple_lift ha h11 (by decide : 683 ∣ 2 ^ 11 + 1)).trans (dvd_mul_right _ _)))
  · intro h13
    have hp : 2731 ∈ U := hm 2731 (by norm_num) (by decide) (by decide)
      ((odd_multiple_lift ha h13 (by decide : 2731 ∣ 2 ^ 13 + 1)).trans (dvd_mul_right _ _))
    have hd : 683 ∣ ∏ q ∈ U, (q + 1) :=
      (by decide : 683 ∣ 2731 + 1).trans (Finset.dvd_prod_of_mem _ hp)
    exact h683 (hm 683 (by norm_num) (by decide) (by decide) (hd.trans (dvd_mul_left _ _)))

theorem seed_excludes_more_indices {a b : ℕ} {U : Finset ℕ}
    (ha : Odd a) (hU : ∀ q ∈ U, q.Prime)
    (h5 : 5 ∉ U) (h7 : 7 ∉ U)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q) :
    ¬17 ∣ a ∧ ¬19 ∣ a ∧ ¬23 ∣ a ∧ ¬25 ∣ a ∧ ¬29 ∣ a ∧ ¬37 ∣ a := by
  have seed {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpC : ¬p ∣ 9 * 367 * 11 * 13 * 19)
      (hd : d ∣ a) (hdp : p ∣ 2 ^ d + 1) : p ∈ U :=
    member_of_left_dvd hU hp hp2 hpC heq
      ((odd_multiple_lift ha hd hdp).trans (dvd_mul_right _ _))
  have child {q p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hpC : ¬p ∣ 9 * 367 * 11 * 13 * 19) (hq : q ∈ U) (hpq : p ∣ q + 1) : p ∈ U :=
    member_of_left_dvd hU hp hp2 hpC heq
      ((hpq.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).trans (dvd_mul_left _ _))
  have blocked {q : ℕ} (hd : 9 ∣ q + 1) (hq : q ∈ U) : False := by
    have htwo : 2 ≤ (q + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hd
    have hle : (q + 1).factorization 3 ≤ ∑ x ∈ U, (x + 1).factorization 3 :=
      Finset.single_le_sum (f := fun x : ℕ => (x + 1).factorization 3)
        (fun _ _ => Nat.zero_le _) hq
    omega
  have from43691 (hq : 43691 ∈ U) : False := by
    have h331 := child (p := 331) (by norm_num) (by decide) (by decide) hq (by decide)
    have h83 := child (p := 83) (by norm_num) (by decide) (by decide) h331 (by decide)
    exact h7 (child (p := 7) (by norm_num) (by decide) (by decide) h83 (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact from43691 (seed (p := 43691) (by norm_num) (by decide) (by decide) h (by decide))
  · intro h
    have hq := seed (p := 174763) (by norm_num) (by decide) (by decide) h (by decide)
    exact from43691 (child (p := 43691) (by norm_num) (by decide) (by decide) hq (by decide))
  · intro h
    have hq := seed (p := 2796203) (by norm_num) (by decide) (by decide) h (by decide)
    have h5419 := child (p := 5419) (by norm_num) (by decide) (by decide) hq (by decide)
    exact h5 (child (p := 5) (by norm_num) (by decide) (by decide) h5419 (by decide))
  · intro h
    exact blocked (q := 251) (by decide)
      (seed (p := 251) (by norm_num) (by decide) (by decide) h (by decide))
  · intro h
    have h59 := seed (p := 59) (by norm_num) (by decide) (by decide) h (by decide)
    exact h5 (child (p := 5) (by norm_num) (by decide) (by decide) h59 (by decide))
  · intro h
    have h1777 := seed (p := 1777) (by norm_num) (by decide) (by decide) h (by decide)
    exact h7 (child (p := 7) (by norm_num) (by decide) (by decide) h1777 (by decide))

theorem eleven_source_split {a b : ℕ} {U : Finset ℕ}
    (hU : ∀ q ∈ U, q.Prime) (h11 : 11 ∉ U)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q) :
    ((11 ∣ 2 ^ a + 1) ∧ ∀ q ∈ U, ¬11 ∣ q + 1) ∨
      ((¬11 ∣ 2 ^ a + 1) ∧ ∃! q, q ∈ U ∧ 11 ∣ q + 1) := by
  have hp : Nat.Prime 11 := by norm_num
  have hm : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      11 * (2 ^ b * (9 * 367 * 13 * 19) * ∏ q ∈ U, q) := by
    rw [heq]
    ac_rfl
  have hpow : ¬ 11 ∣ 2 ^ b := fun h => (by decide : ¬ 11 ∣ 2) (hp.dvd_of_dvd_pow h)
  have hC : ¬ 11 ∣ 9 * 367 * 13 * 19 := by decide
  have hrhs : ¬ 11 ∣ 2 ^ b * (9 * 367 * 13 * 19) * ∏ q ∈ U, q := by
    intro h
    have hd := (hp.dvd_mul.mp h).resolve_left fun h' => (hp.dvd_mul.mp h').elim hpow hC
    obtain ⟨q, hq, hq11⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
    have he : 11 = q := (Nat.prime_dvd_prime_iff_eq hp (hU q hq)).mp hq11
    exact h11 (he.symm ▸ hq)
  have hnoSquare : ¬ 11 * 11 ∣ (2 ^ a + 1) * ∏ q ∈ U, (q + 1) := by
    intro hsq
    rw [hm] at hsq
    exact hrhs ((Nat.mul_dvd_mul_iff_left (by decide : 0 < (11 : ℕ))).mp hsq)
  by_cases hseed : 11 ∣ 2 ^ a + 1
  · left
    exact ⟨hseed, fun q hq hqd => hnoSquare
      (Nat.mul_dvd_mul hseed (hqd.trans (Finset.dvd_prod_of_mem _ hq)))⟩
  · right
    have hprod : 11 ∣ (2 ^ a + 1) * ∏ q ∈ U, (q + 1) := by
      rw [hm]
      exact dvd_mul_right _ _
    obtain ⟨q, hq, hqd⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q + 1)).mp
      ((hp.dvd_mul.mp hprod).resolve_left hseed)
    refine ⟨hseed, q, ⟨hq, hqd⟩, fun r hr => ?_⟩
    by_contra hne
    have hsub : ({r, q} : Finset ℕ) ⊆ U := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hr.1
      · exact hq
    have hpair : (r + 1) * (q + 1) ∣ ∏ k ∈ U, (k + 1) := by
      simpa [Finset.prod_insert, hne] using
        (Finset.prod_dvd_prod_of_subset _ _ (fun k => k + 1) hsub)
    exact hnoSquare ((Nat.mul_dvd_mul hr.2 hqd).trans
      (hpair.trans (dvd_mul_left _ _)))


private theorem pow_two_period {m k : ℕ} (hm : 1 < m) (hk : (2 ^ k : ℕ) % m = 1) (a : ℕ) :
    (2 ^ a : ℕ) % m = (2 ^ (a % k) : ℕ) % m := by
  let r := a % k
  let q := a / k
  have he : a = r + k * q := (Nat.mod_add_div a k).symm
  have hp : ((2 ^ k) ^ q : ℕ) % m = 1 := by
    rw [Nat.pow_mod, hk, one_pow, Nat.mod_eq_of_lt hm]
  calc
    (2 ^ a : ℕ) % m = (2 ^ r * (2 ^ k) ^ q) % m := by rw [he, pow_add, pow_mul]
    _ = (2 ^ r : ℕ) % m := by rw [Nat.mul_mod, hp, mul_one, Nat.mod_mod]

private theorem seed_eleven_iff (a : ℕ) (ha : Odd a) : 11 ∣ 2 ^ a + 1 ↔ 5 ∣ a := by
  have ht : ∀ r : Fin 10, ((2 ^ (r : ℕ) + 1 : ℕ) % 11 = 0 ↔ (r : ℕ) = 5) := by decide
  have hr := ht ⟨a % 10, Nat.mod_lt _ (by decide)⟩
  change ((2 ^ (a % 10) + 1 : ℕ) % 11 = 0 ↔ a % 10 = 5) at hr
  have hrem : (2 ^ a + 1 : ℕ) % 11 = (2 ^ (a % 10) + 1 : ℕ) % 11 := by
    have h := pow_two_period (m := 11) (k := 10) (by decide) (by decide) a
    exact Nat.ModEq.add_right 1 h
  rw [Nat.dvd_iff_mod_eq_zero, hrem, hr, Nat.dvd_iff_mod_eq_zero]
  obtain ⟨t, ht'⟩ := ha
  omega

private theorem seed_three_exact {a : ℕ} (ha : Odd a) (ha3 : ¬ 3 ∣ a) :
    3 ∣ 2 ^ a + 1 ∧ ¬ 9 ∣ 2 ^ a + 1 := by
  have h3 := odd_multiple_lift ha (one_dvd a) (by decide : 3 ∣ 2 ^ 1 + 1)
  refine ⟨h3, ?_⟩
  have ht : ∀ r : Fin 6, ((2 ^ (r : ℕ) + 1 : ℕ) % 9 = 0 ↔ (r : ℕ) = 3) := by decide
  have hr := ht ⟨a % 6, Nat.mod_lt _ (by decide)⟩
  change ((2 ^ (a % 6) + 1 : ℕ) % 9 = 0 ↔ a % 6 = 3) at hr
  have hrem : (2 ^ a + 1 : ℕ) % 9 = (2 ^ (a % 6) + 1 : ℕ) % 9 := by
    have h := pow_two_period (m := 9) (k := 6) (by decide) (by decide) a
    exact Nat.ModEq.add_right 1 h
  rw [Nat.dvd_iff_mod_eq_zero, hrem, hr]
  omega

private theorem seed_not_nineteen {a : ℕ} (ha3 : ¬ 3 ∣ a) : ¬ 19 ∣ 2 ^ a + 1 := by
  have ht : ∀ r : Fin 18, ((2 ^ (r : ℕ) + 1 : ℕ) % 19 = 0 ↔ (r : ℕ) = 9) := by decide
  have hr := ht ⟨a % 18, Nat.mod_lt _ (by decide)⟩
  change ((2 ^ (a % 18) + 1 : ℕ) % 19 = 0 ↔ a % 18 = 9) at hr
  have hrem : (2 ^ a + 1 : ℕ) % 19 = (2 ^ (a % 18) + 1 : ℕ) % 19 := by
    have h := pow_two_period (m := 19) (k := 18) (by decide) (by decide) a
    exact Nat.ModEq.add_right 1 h
  rw [Nat.dvd_iff_mod_eq_zero, hrem, hr]
  omega

-- The quadratic reciprocity argument follows the parent reduction.
private theorem prime_classes_odd_seed {a q : ℕ} (ha : Odd a) (hq : q.Prime)
    (hq2 : q ≠ 2) (hdvd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  obtain ⟨k, hk⟩ : ∃ k, a = k + k + 1 := ⟨a / 2, by obtain ⟨t, ht⟩ := ha; omega⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  rw [hk, pow_succ, pow_add] at hz
  refine ⟨(2 : ZMod q) ^ k * 2, ?_⟩
  linear_combination -2 * hz

private theorem fixed_prime_cases {p : ℕ} (hp : p.Prime)
    (hd : p ∣ 9 * 367 * 11 * 13 * 19) :
    p = 3 ∨ p = 367 ∨ p = 11 ∨ p = 13 ∨ p = 19 := by
  rw [show (9 : ℕ) = 3 * 3 by decide] at hd
  simpa only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 367),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19), or_self, or_assoc] using hd

private theorem normalized_no_square {p b x : ℕ} {U : Finset ℕ}
    (hU : ∀ q ∈ U, q.Prime) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpC : ¬p ∣ 9 * 367 * 11 * 13 * 19) (hpU : p ∈ U)
    (heq : x * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q) :
    ¬ p * p ∣ x * ∏ q ∈ U, (q + 1) := by
  classical
  intro hsq
  rw [heq, ← Finset.mul_prod_erase U (fun q => q) hpU, mul_left_comm] at hsq
  have h := (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  have hpow : ¬ p ∣ 2 ^ b := fun h' =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
  have hleft : ¬ p ∣ 2 ^ b * (9 * 367 * 11 * 13 * 19) :=
    fun h' => (hp.dvd_mul.mp h').elim hpow hpC
  obtain ⟨q, hq, hqd⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp
    ((hp.dvd_mul.mp h).resolve_left hleft)
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (hU _ (Finset.mem_of_mem_erase hq))).mp hqd
  subst q
  exact Finset.notMem_erase p U hq

private theorem pair_successor_dvd {q r : ℕ} {U : Finset ℕ}
    (hq : q ∈ U) (hr : r ∈ U) (hne : q ≠ r) :
    (q + 1) * (r + 1) ∣ ∏ z ∈ U, (z + 1) := by
  have hsub : ({q, r} : Finset ℕ) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hq
    · exact hr
  simpa [Finset.prod_insert, hne] using
    (Finset.prod_dvd_prod_of_subset _ _ (fun z => z + 1) hsub)

private theorem only_one_two_mod_three {q r : ℕ} {U : Finset ℕ}
    (h3 : (∑ z ∈ U, (z + 1).factorization 3) = 1)
    (hq : q ∈ U) (hr : r ∈ U) (hq3 : q % 3 = 2) (hr3 : r % 3 = 2) : q = r := by
  by_contra hne
  have hsub : ({q, r} : Finset ℕ) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hq
    · exact hr
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun z : ℕ => (z + 1).factorization 3) (fun _ _ _ => Nat.zero_le _)
  simp [Finset.sum_insert, hne] at hs
  have hqpos := Nat.prime_three.factorization_pos_of_dvd (by omega : q + 1 ≠ 0)
    (by omega : 3 ∣ q + 1)
  have hrpos := Nat.prime_three.factorization_pos_of_dvd (by omega : r + 1 ≠ 0)
    (by omega : 3 ∣ r + 1)
  omega

private theorem product_mod_one (xs : List ℕ) (m : ℕ) (hm : 1 < m)
    (h : ∀ q ∈ xs, q % m = 1) : xs.prod % m = 1 := by
  induction xs with
  | nil => exact Nat.mod_eq_of_lt hm
  | cons q qs ih =>
    rw [List.prod_cons, Nat.mul_mod, h q (by simp), ih (fun p hp => h p (by simp [hp])),
      one_mul, Nat.mod_eq_of_lt hm]

private theorem two_mod_three_factor {x : ℕ} (hx : x % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p % 3 = 2 := by
  by_contra! hn
  have hx0 : x ≠ 0 := by omega
  have hall : ∀ p ∈ x.primeFactorsList, p % 3 = 1 := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactorsList hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hp2 := hn p hpp hpd
    have hp0 : p % 3 ≠ 0 := by
      intro h
      have hh := (Nat.dvd_of_mod_eq_zero h).trans hpd
      omega
    omega
  have hprod := product_mod_one x.primeFactorsList 3 (by decide) hall
  rw [Nat.prod_primeFactorsList hx0] at hprod
  omega

private theorem seed_other_than_eleven_supplier_unique {a b : ℕ} {U : Finset ℕ}
    (hU : ∀ q ∈ U, q.Prime) (hu2 : ∀ q ∈ U, q ≠ 2)
    (huC : ∀ q ∈ U, ¬ q ∣ 9 * 367 * 11 * 13 * 19)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q)
    {q s : ℕ} (hq : q ∈ U) (hs : s ∈ U)
    (hq8 : q % 8 = 3) (hs8 : s % 8 = 3)
    (hqd : q ∣ 2 ^ a + 1) (hsd : s ∣ 2 ^ a + 1)
    (h11q : ¬ 11 ∣ q + 1) (h11s : ¬ 11 ∣ s + 1) : q = s := by
  have successor {q : ℕ} (hq : q ∈ U) (hq8 : q % 8 = 3) (hq3 : q % 3 = 1)
      (h11q : ¬ 11 ∣ q + 1) :
      ∃ r ∈ U, r % 3 = 2 ∧ r ∣ q + 1 := by
    have hk : q + 1 = 4 * ((q + 1) / 4) := by omega
    have hmod : ((q + 1) / 4) % 3 = 2 := by omega
    obtain ⟨r, hr, hrd, hr3⟩ := two_mod_three_factor hmod
    have hro : r ≠ 2 := by
      rintro rfl
      have hodd : ((q + 1) / 4) % 2 = 1 := by omega
      omega
    have hrq : r ∣ q + 1 := by
      nth_rw 1 [hk]
      exact hrd.trans (dvd_mul_left _ _)
    have hrc : ¬ r ∣ 9 * 367 * 11 * 13 * 19 := by
      intro hd
      rcases fixed_prime_cases hr hd with h | h | h | h | h
      · omega
      · omega
      · exact h11q (h ▸ hrq)
      · omega
      · omega
    have hrprod : r ∣ ∏ z ∈ U, (z + 1) :=
      hrq.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hq)
    exact ⟨r, member_of_left_dvd hU hr hro hrc heq (hrprod.trans (dvd_mul_left _ _)),
      hr3, hrq⟩
  have mod_cases {x : ℕ} (hx : x ∈ U) : x % 3 = 1 ∨ x % 3 = 2 := by
    have hn : ¬ 3 ∣ x := by
      intro hd
      have hx3 : 3 = x := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hU x hx)).mp hd
      exact huC x hx (hx3 ▸ (by decide : 3 ∣ 9 * 367 * 11 * 13 * 19))
    omega
  have noSquare {r : ℕ} (hr : r ∈ U) :
      ¬ r * r ∣ (2 ^ a + 1) * ∏ z ∈ U, (z + 1) :=
    normalized_no_square hU (hU r hr) (hu2 r hr) (huC r hr) hr heq
  have mixed {r t : ℕ} (hr : r ∈ U) (ht : t ∈ U) (hrd : r ∣ 2 ^ a + 1)
      (hrt : r ∣ t + 1) : False :=
    noSquare hr (Nat.mul_dvd_mul hrd (hrt.trans (Finset.dvd_prod_of_mem _ ht)))
  rcases mod_cases hq with hq3 | hq3
  · obtain ⟨r, hr, hr3, hrq⟩ := successor hq hq8 hq3 h11q
    rcases mod_cases hs with hs3 | hs3
    · obtain ⟨t, ht, ht3, hts⟩ := successor hs hs8 hs3 h11s
      have he : r = t := only_one_two_mod_three h3 hr ht hr3 ht3
      subst t
      by_contra hne
      exact noSquare hr ((Nat.mul_dvd_mul hrq hts).trans
        ((pair_successor_dvd hq hs hne).trans (dvd_mul_left _ _)))
    · have he : r = s := only_one_two_mod_three h3 hr hs hr3 hs3
      subst r
      exact (mixed hs hq hsd hrq).elim
  · rcases mod_cases hs with hs3 | hs3
    · obtain ⟨r, hr, hr3, hrs⟩ := successor hs hs8 hs3 h11s
      have he : r = q := only_one_two_mod_three h3 hr hq hr3 hq3
      subst r
      exact (mixed hq hs hqd hrs).elim
    · exact only_one_two_mod_three h3 hq hs hq3 hs3

private theorem seed_one_extra_at_most {a b : ℕ} {U : Finset ℕ}
    (hU : ∀ q ∈ U, q.Prime) (hu2 : ∀ q ∈ U, q ≠ 2)
    (huC : ∀ q ∈ U, ¬ q ∣ 9 * 367 * 11 * 13 * 19)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (h11 : ∀ q ∈ U, ¬ 11 ∣ q + 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q)
    {q s : ℕ} (hq : q ∈ U) (hs : s ∈ U)
    (hq8 : q % 8 = 3) (hs8 : s % 8 = 3)
    (hqd : q ∣ 2 ^ a + 1) (hsd : s ∣ 2 ^ a + 1) : q = s :=
  seed_other_than_eleven_supplier_unique hU hu2 huC h3 heq hq hs hq8 hs8 hqd hsd
    (h11 q hq) (h11 s hs)

private theorem seed_eleven_no_square {a b : ℕ} {U : Finset ℕ}
    (hU : ∀ q ∈ U, q.Prime) (h11 : 11 ∉ U)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q) :
    ¬ 11 * 11 ∣ 2 ^ a + 1 := by
  intro h
  have hp : Nat.Prime 11 := by norm_num
  have hm : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      11 * (2 ^ b * (9 * 367 * 13 * 19) * ∏ q ∈ U, q) := by
    rw [heq]
    ac_rfl
  have hsq := h.trans (dvd_mul_right (2 ^ a + 1) (∏ q ∈ U, (q + 1)))
  rw [hm] at hsq
  have hrest := (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  have hd := (hp.dvd_mul.mp hrest).resolve_left (fun hx => (hp.dvd_mul.mp hx).elim
    (fun hy => (by decide : ¬ 11 ∣ 2) (hp.dvd_of_dvd_pow hy)) (by decide))
  obtain ⟨q, hq, hq11⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  have he : 11 = q := (Nat.prime_dvd_prime_iff_eq hp (hU q hq)).mp hq11
  exact h11 (he.symm ▸ hq)

private theorem seed_mod8 {a : ℕ} (ha : 3 ≤ a) : (2 ^ a + 1 : ℕ) % 8 = 1 := by
  obtain ⟨k, hk⟩ : 8 ∣ 2 ^ a := pow_dvd_pow 2 ha
  omega

private theorem seed_without_extra {a b : ℕ} {U : Finset ℕ}
    (ha : Odd a) (ha3 : ¬ 3 ∣ a) (hal : 3 ≤ a)
    (hU : ∀ q ∈ U, q.Prime) (hu2 : ∀ q ∈ U, q ≠ 2)
    (huC : ∀ q ∈ U, ¬ q ∣ 9 * 367 * 11 * 13 * 19)
    (h11U : 11 ∉ U) (h11seed : 11 ∣ 2 ^ a + 1)
    (h11 : ∀ q ∈ U, ¬ 11 ∣ q + 1)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q)
    {p : ℕ} (hp : p.Prime) (hpd : p ∣ 2 ^ a + 1) (hp8 : p % 8 = 3) :
    p = 3 ∨ p = 11 := by
  have hthree := seed_three_exact ha ha3
  have h112 := seed_eleven_no_square hU h11U heq
  obtain ⟨z, hz⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3 11) hthree.1 h11seed
  change 2 ^ a + 1 = 33 * z at hz
  have hz0 : z ≠ 0 := by omega
  have hz8 : z % 8 = 1 := by
    have hm := seed_mod8 hal
    rw [hz] at hm
    omega
  have extra {q : ℕ} (hq : q.Prime) (hqd : q ∣ z) (hq8 : q % 8 = 3) : q ∈ U := by
    have htop : q ∣ 2 ^ a + 1 := by rw [hz]; exact hqd.trans (dvd_mul_left _ _)
    have hqC : ¬ q ∣ 9 * 367 * 11 * 13 * 19 := by
      intro hd
      rcases fixed_prime_cases hq hd with h | h | h | h | h
      · subst q
        apply hthree.2
        rw [hz]
        exact Nat.mul_dvd_mul (by decide : 3 ∣ 33) hqd
      · omega
      · subst q
        apply h112
        rw [hz]
        exact Nat.mul_dvd_mul (by decide : 11 ∣ 33) hqd
      · omega
      · subst q
        exact seed_not_nineteen ha3 htop
    exact member_of_left_dvd hU hq (by omega) hqC heq (htop.trans (dvd_mul_right _ _))
  by_contra! hne
  have hpz : p ∣ z := by
    rw [hz] at hpd
    apply (hp.dvd_mul.mp hpd).resolve_left
    intro h
    change p ∣ 3 * 11 at h
    exact (hp.dvd_mul.mp h).elim
      (fun h' => hne.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h'))
      (fun h' => hne.2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp h'))
  have hpU := extra hp hpz hp8
  obtain ⟨w, hw⟩ := hpz
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hz0 hw
  have hall : ∀ q ∈ w.primeFactorsList, q % 8 = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqw := Nat.dvd_of_mem_primeFactorsList hq
    have hqz : q ∣ z := by rw [hw]; exact hqw.trans (dvd_mul_left _ _)
    have hqa : q ∣ 2 ^ a + 1 := by rw [hz]; exact hqz.trans (dvd_mul_left _ _)
    have hq2 : q ≠ 2 := by
      rintro rfl
      rw [Nat.dvd_iff_mod_eq_zero] at hqa
      have hm := seed_mod8 hal
      omega
    rcases prime_classes_odd_seed ha hqp hq2 hqa with h | h
    · exact h
    · have hqU := extra hqp hqz h
      have he := seed_one_extra_at_most hU hu2 huC h3 h11 heq hpU hqU hp8 h hpd hqa
      subst q
      exfalso
      have hsq : p * p ∣ 2 ^ a + 1 := by
        rw [hz, hw]
        exact (Nat.mul_dvd_mul (dvd_refl p) hqw).trans (dvd_mul_left _ _)
      exact normalized_no_square hU hp (hu2 p hpU) (huC p hpU) hpU heq
        (hsq.trans (dvd_mul_right _ _))
  have hw8 := product_mod_one w.primeFactorsList 8 (by decide) hall
  rw [Nat.prod_primeFactorsList hw0] at hw8
  rw [hw, Nat.mul_mod, hp8, hw8] at hz8
  omega

theorem no_eleven_seed_for_large_exponent {a b : ℕ} {U : Finset ℕ}
    (ha : Odd a) (ha3 : ¬ 3 ∣ a) (hal : 23 ≤ a) (ha25 : ¬ 25 ∣ a)
    (hU : ∀ q ∈ U, q.Prime) (hu2 : ∀ q ∈ U, q ≠ 2)
    (huC : ∀ q ∈ U, ¬ q ∣ 9 * 367 * 11 * 13 * 19)
    (h11U : 11 ∉ U) (h11seed : 11 ∣ 2 ^ a + 1)
    (h11 : ∀ q ∈ U, ¬ 11 ∣ q + 1)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q) : False := by
  obtain ⟨d, hd⟩ := (seed_eleven_iff a ha).mp h11seed
  have hda : d ∣ a := by rw [hd]; exact dvd_mul_left _ _
  have hdodd : Odd d := (Nat.odd_mul.mp (hd ▸ ha)).2
  have hd3 : ¬ 3 ∣ d := fun h => ha3 (h.trans hda)
  have hd5 : ¬ 5 ∣ d := by
    intro h
    exact ha25 (hd ▸ Nat.mul_dvd_mul (dvd_refl 5) h)
  have hdm : 3 ≤ d := by omega
  obtain ⟨w, hw⟩ := (seed_three_exact hdodd hd3).1
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hw
    exact Nat.succ_ne_zero _ hw
  have hw8 : w % 8 = 3 := by
    have hm := seed_mod8 hdm
    rw [hw] at hm
    omega
  have hall : ∀ p ∈ w.primeFactorsList, p % 8 = 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hpw := Nat.dvd_of_mem_primeFactorsList hp
    have hpd : p ∣ 2 ^ d + 1 := by rw [hw]; exact hpw.trans (dvd_mul_left _ _)
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [Nat.dvd_iff_mod_eq_zero] at hpd
      have hm := seed_mod8 hdm
      omega
    rcases prime_classes_odd_seed hdodd hpp hp2 hpd with h | h
    · exact h
    · have hpa := odd_multiple_lift ha hda hpd
      rcases seed_without_extra ha ha3 (by omega) hU hu2 huC h11U h11seed h11 h3 heq hpp hpa h with h3p | h11p
      · subst p
        exfalso
        apply (seed_three_exact hdodd hd3).2
        rw [hw]
        exact Nat.mul_dvd_mul (dvd_refl 3) hpw
      · subst p
        exact (hd5 ((seed_eleven_iff d hdodd).mp hpd)).elim
  have hm := product_mod_one w.primeFactorsList 8 (by decide) hall
  rw [Nat.prod_primeFactorsList hw0] at hm
  omega

private theorem successor_branch_unique_extra_seed {a b : ℕ} {U : Finset ℕ}
    (ha : Odd a) (ha3 : ¬ 3 ∣ a) (hal : 3 ≤ a)
    (hU : ∀ q ∈ U, q.Prime) (hu2 : ∀ q ∈ U, q ≠ 2)
    (huC : ∀ q ∈ U, ¬ q ∣ 9 * 367 * 11 * 13 * 19)
    (h11seed : ¬ 11 ∣ 2 ^ a + 1)
    (h11 : ∃! q, q ∈ U ∧ 11 ∣ q + 1)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ a + 1) (hqd : q ∣ 2 ^ a + 1)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hp3 : p ≠ 3) (hq3 : q ≠ 3) : p = q := by
  have as_member {r : ℕ} (hr : r.Prime) (hrd : r ∣ 2 ^ a + 1)
      (hr8 : r % 8 = 3) (hr3 : r ≠ 3) : r ∈ U := by
    have hrc : ¬ r ∣ 9 * 367 * 11 * 13 * 19 := by
      intro hc
      rcases fixed_prime_cases hr hc with h | h | h | h | h
      · exact hr3 h
      · omega
      · exact h11seed (h ▸ hrd)
      · omega
      · exact seed_not_nineteen ha3 (h ▸ hrd)
    exact member_of_left_dvd hU hr (by omega) hrc heq (hrd.trans (dvd_mul_right _ _))
  have hpU := as_member hp hpd hp8 hp3
  have hqU := as_member hq hqd hq8 hq3
  obtain ⟨u, _, huu⟩ := h11
  have same_other {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) (hx8 : x % 8 = 3)
      (hy8 : y % 8 = 3) (hxd : x ∣ 2 ^ a + 1) (hyd : y ∣ 2 ^ a + 1)
      (hx11 : ¬ 11 ∣ x + 1) (hy11 : ¬ 11 ∣ y + 1) : x = y :=
    seed_other_than_eleven_supplier_unique hU hu2 huC h3 heq hx hy hx8 hy8 hxd hyd hx11 hy11
  have same_eleven {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U)
      (hx11 : 11 ∣ x + 1) (hy11 : 11 ∣ y + 1) : x = y :=
    (huu x ⟨hx, hx11⟩).trans (huu y ⟨hy, hy11⟩).symm
  by_contra hpq
  obtain ⟨y, hy⟩ := (seed_three_exact ha ha3).1
  have hy8 : y % 8 = 3 := by
    have hz := seed_mod8 hal
    rw [hy] at hz
    omega
  have in_quotient {r : ℕ} (hr : r.Prime) (hrd : r ∣ 2 ^ a + 1) (hr3 : r ≠ 3) : r ∣ y := by
    rw [hy] at hrd
    exact (hr.dvd_mul.mp hrd).resolve_left (fun h =>
      hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h))
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd.mpr (fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)))
  obtain ⟨z, hz⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (in_quotient hp hpd hp3) (in_quotient hq hqd hq3)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hz
    rw [hz] at hy8
    omega
  have hmod : ∀ r ∈ z.primeFactorsList, r % 8 = 1 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactorsList hr
    have hrz := Nat.dvd_of_mem_primeFactorsList hr
    have hry : r ∣ y := by rw [hz]; exact hrz.trans (dvd_mul_left _ _)
    have hrd : r ∣ 2 ^ a + 1 := by rw [hy]; exact hry.trans (dvd_mul_left _ _)
    have hr2 : r ≠ 2 := by
      intro he
      subst r
      have hm := seed_mod8 hal
      rw [Nat.dvd_iff_mod_eq_zero] at hrd
      omega
    rcases prime_classes_odd_seed ha hrp hr2 hrd with hm | hm
    · exact hm
    have hr3 : r ≠ 3 := by
      intro he
      subst r
      apply (seed_three_exact ha ha3).2
      rw [hy]
      exact Nat.mul_dvd_mul (dvd_refl 3) hry
    have hrU := as_member hrp hrd hm hr3
    have r_ne_p : r ≠ p := by
      intro he
      subst r
      have hsq : p * p ∣ 2 ^ a + 1 := by
        rw [hy, hz]
        have h : p * p ∣ p * (q * z) :=
          Nat.mul_dvd_mul (dvd_refl p) (hrz.trans (dvd_mul_left _ _))
        exact (by simpa only [mul_assoc] using h : p * p ∣ p * q * z).trans (dvd_mul_left _ _)
      exact normalized_no_square hU hp (hu2 p hpU) (huC p hpU) hpU heq
        (hsq.trans (dvd_mul_right _ _))
    have r_ne_q : r ≠ q := by
      intro he
      subst r
      have hsq : q * q ∣ 2 ^ a + 1 := by
        rw [hy, hz, Nat.mul_comm p q]
        have h : q * q ∣ q * (p * z) :=
          Nat.mul_dvd_mul (dvd_refl q) (hrz.trans (dvd_mul_left _ _))
        exact (by simpa only [mul_assoc] using h : q * q ∣ q * p * z).trans (dvd_mul_left _ _)
      exact normalized_no_square hU hq (hu2 q hqU) (huC q hqU) hqU heq
        (hsq.trans (dvd_mul_right _ _))
    exfalso
    by_cases hp11 : 11 ∣ p + 1
    · by_cases hr11 : 11 ∣ r + 1
      · exact r_ne_p (same_eleven hrU hpU hr11 hp11)
      · have hq11 : ¬ 11 ∣ q + 1 := fun h => hpq (same_eleven hpU hqU hp11 h)
        exact r_ne_q (same_other hrU hqU hm hq8 hrd hqd hr11 hq11)
    · by_cases hq11 : 11 ∣ q + 1
      · by_cases hr11 : 11 ∣ r + 1
        · exact r_ne_q (same_eleven hrU hqU hr11 hq11)
        · exact r_ne_p (same_other hrU hpU hm hp8 hrd hpd hr11 hp11)
      · exact hpq (same_other hpU hqU hp8 hq8 hpd hqd hp11 hq11)
  have hz8 := product_mod_one z.primeFactorsList 8 (by decide) hmod
  rw [Nat.prod_primeFactorsList hz0] at hz8
  rw [hz, Nat.mul_mod, Nat.mul_mod p q 8, hp8, hq8, hz8] at hy8
  omega

private theorem lower_seed_has_extra {d : ℕ} (hd : Odd d) (hd3 : ¬ 3 ∣ d) (hdm : 3 ≤ d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ d + 1 ∧ p % 8 = 3 ∧ p ≠ 3 := by
  obtain ⟨w, hw⟩ := (seed_three_exact hd hd3).1
  have hw8 : w % 8 = 3 := by
    have hm := seed_mod8 hdm
    rw [hw] at hm
    omega
  have hw0 : w ≠ 0 := by omega
  by_contra! hn
  have hall : ∀ p ∈ w.primeFactorsList, p % 8 = 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hpw := Nat.dvd_of_mem_primeFactorsList hp
    have hpd : p ∣ 2 ^ d + 1 := by rw [hw]; exact hpw.trans (dvd_mul_left _ _)
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [Nat.dvd_iff_mod_eq_zero] at hpd
      have hm := seed_mod8 hdm
      omega
    rcases prime_classes_odd_seed hd hpp hp2 hpd with h | h
    · exact h
    · have he := hn p hpp hpd h
      subst p
      exfalso
      apply (seed_three_exact hd hd3).2
      rw [hw]
      exact Nat.mul_dvd_mul (dvd_refl 3) hpw
  have hm := product_mod_one w.primeFactorsList 8 (by decide) hall
  rw [Nat.prod_primeFactorsList hw0] at hm
  omega

-- The gcd computation follows the root injectivity lemma in the ancestor reduction.
private theorem lower_seed_extra_disjoint {r s p : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (hp : p.Prime) (hp3 : p ≠ 3) (hpr : p ∣ 2 ^ r + 1) (hps : p ∣ 2 ^ s + 1) : False := by
  have hsq (d : ℕ) (hd : p ∣ 2 ^ d + 1) : p ∣ 2 ^ (2 * d) - 1 := by
    have hmul : 2 ^ (2 * d) - 1 = (2 ^ d + 1) * (2 ^ d - 1) := by
      have h := Nat.sq_sub_sq (2 ^ d) 1
      rw [mul_comm 2 d, pow_mul]
      simpa using h
    rw [hmul]
    exact hd.mul_right _
  have hg := Nat.dvd_gcd (hsq r hpr) (hsq s hps)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left,
    (Nat.coprime_primes hr hs).mpr hne] at hg
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by simpa using hg))

theorem successor_branch_prime_power {a b : ℕ} {U : Finset ℕ}
    (ha : Odd a) (ha3 : ¬ 3 ∣ a) (hal : 3 ≤ a)
    (hU : ∀ q ∈ U, q.Prime) (hu2 : ∀ q ∈ U, q ≠ 2)
    (huC : ∀ q ∈ U, ¬ q ∣ 9 * 367 * 11 * 13 * 19)
    (h11seed : ¬ 11 ∣ 2 ^ a + 1)
    (h11 : ∃! q, q ∈ U ∧ 11 ∣ q + 1)
    (h3 : (∑ q ∈ U, (q + 1).factorization 3) = 1)
    (heq : (2 ^ a + 1) * (∏ q ∈ U, (q + 1)) =
      (2 ^ b * (9 * 367 * 11 * 13 * 19)) * ∏ q ∈ U, q) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ a = p ^ k := by
  have hfact {r : ℕ} (hr : r.Prime) (hrd : r ∣ a) :
      ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ r + 1 ∧ q % 8 = 3 ∧ q ≠ 3 := by
    obtain ⟨d, hd⟩ := hrd
    have hro : Odd r := (Nat.odd_mul.mp (hd ▸ ha)).1
    have hrc : ¬ 3 ∣ r := fun h => ha3 (h.trans (show r ∣ a from ⟨d, hd⟩))
    have hrl : 3 ≤ r := by
      have hn := hr.two_le
      obtain ⟨v, hv⟩ := hro
      omega
    exact lower_seed_has_extra hro hrc hrl
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨q, hq, hqseed, hq8, hq3⟩ := hfact hp hpd
  have huniq {r : ℕ} (hr : r.Prime) (hrd : r ∣ a) : r = p := by
    obtain ⟨s, hs, hsseed, hs8, hs3⟩ := hfact hr hrd
    have he := successor_branch_unique_extra_seed ha ha3 hal hU hu2 huC h11seed h11 h3 heq
      hs hq (odd_multiple_lift ha hrd hsseed) (odd_multiple_lift ha hpd hqseed) hs8 hq8 hs3 hq3
    subst s
    by_contra hne
    exact lower_seed_extra_disjoint hr hp hne hq hq3 hsseed hqseed
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : a ≠ 0) (p := p) @huniq
  refine ⟨p, a.primeFactorsList.length, hp, ?_, he⟩
  by_contra! hk
  rw [show a.primeFactorsList.length = 0 by omega, pow_zero] at he
  omega

/-- Bounds the normalized models with prime seed exponent. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (b : ℕ) (U : Finset ℕ), ¬ 3 ∣ 23 + b →
    ((∀ q ∈ U, q.Prime ∧ q ∉ ({2, 3, 5, 7, 11, 13, 19, 23, 31, 61, 367, 5503} : Finset ℕ)) ∧
      b = ∑ q ∈ U, (q + 1).factorization 2 ∧
      b % 2 = 0 ∧ (∑ q ∈ U, (q + 1).factorization 3) = 1 ∧
      (2 ^ (23 + b) + 1) * (∏ q ∈ U, (q + 1)) =
        2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ q ∈ U, q) →
    (¬11 ∣ 23 + b ∧ ¬13 ∣ 23 + b ∧ ¬17 ∣ 23 + b ∧ ¬19 ∣ 23 + b ∧
      ¬23 ∣ 23 + b ∧ ¬25 ∣ 23 + b ∧ ¬29 ∣ 23 + b ∧ ¬37 ∣ 23 + b) →
    ((¬11 ∣ 2 ^ (23 + b) + 1) ∧ (∃! q, q ∈ U ∧ 11 ∣ q + 1)) →
    (23 + b).Prime → b ≤ B

/-- Bounds the normalized models with a proper prime power seed exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (b : ℕ) (U : Finset ℕ), ¬ 3 ∣ 23 + b →
    ((∀ q ∈ U, q.Prime ∧ q ∉ ({2, 3, 5, 7, 11, 13, 19, 23, 31, 61, 367, 5503} : Finset ℕ)) ∧
      b = ∑ q ∈ U, (q + 1).factorization 2 ∧
      b % 2 = 0 ∧ (∑ q ∈ U, (q + 1).factorization 3) = 1 ∧
      (2 ^ (23 + b) + 1) * (∏ q ∈ U, (q + 1)) =
        2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ q ∈ U, q) →
    (¬11 ∣ 23 + b ∧ ¬13 ∣ 23 + b ∧ ¬17 ∣ 23 + b ∧ ¬19 ∣ 23 + b ∧
      ¬23 ∣ 23 + b ∧ ¬25 ∣ 23 + b ∧ ¬29 ∣ 23 + b ∧ ¬37 ∣ 23 + b) →
    ((¬11 ∣ 2 ^ (23 + b) + 1) ∧ (∃! q, q ∈ U ∧ 11 ∣ q + 1)) →
    (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ 23 + b = p ^ k) → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H3 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, fun b U hdiv hpack => ?_⟩
  have ha : Odd (23 + b) := ⟨b / 2 + 11, by have := hpack.2.2.1; omega⟩
  have hp : ∀ q ∈ U, q.Prime := fun q hq => (hpack.1 q hq).1
  have h11 : 11 ∉ U := fun h =>
    (hpack.1 11 h).2 (by decide)
  obtain ⟨h11a, h13a⟩ := seed_excludes_eleven_and_thirteen ha hp hpack.2.2.2.1 hpack.2.2.2.2
  obtain ⟨h17a, h19a, h23a, h25a, h29a, h37a⟩ :=
    seed_excludes_more_indices ha hp
      (fun h => (hpack.1 5 h).2 (by decide))
      (fun h => (hpack.1 7 h).2 (by decide))
      hpack.2.2.2.1 hpack.2.2.2.2
  have hs : ¬11 ∣ 23 + b ∧ ¬13 ∣ 23 + b ∧ ¬17 ∣ 23 + b ∧ ¬19 ∣ 23 + b ∧
      ¬23 ∣ 23 + b ∧ ¬25 ∣ 23 + b ∧ ¬29 ∣ 23 + b ∧ ¬37 ∣ 23 + b :=
    ⟨h11a, h13a, h17a, h19a, h23a, h25a, h29a, h37a⟩
  have h2 : ∀ q ∈ U, q ≠ 2 := by
    intro q hq he
    subst q
    exact (hpack.1 2 hq).2 (by decide)
  have hc : ∀ q ∈ U, ¬ q ∣ 9 * 367 * 11 * 13 * 19 := by
    intro q hq hd
    rcases fixed_prime_cases (hp q hq) hd with h | h | h | h | h
    all_goals
      subst q
      exact (hpack.1 _ hq).2 (by decide)
  rcases eleven_source_split hp h11 hpack.2.2.2.2 with hseed | hsucc
  · exact (no_eleven_seed_for_large_exponent ha hdiv (by omega) h25a
      hp h2 hc h11 hseed.1 hseed.2 hpack.2.2.2.1 hpack.2.2.2.2).elim
  · obtain ⟨p, k, hpp, hk, he⟩ := successor_branch_prime_power ha hdiv (by omega)
      hp h2 hc hsucc.1 hsucc.2 hpack.2.2.2.1 hpack.2.2.2.2
    by_cases hk1 : k = 1
    · have hprime : (23 + b).Prime := by simpa [he, hk1] using hpp
      exact (hB1 b U hdiv hpack hs hsucc hprime).trans (le_max_left _ _)
    · exact (hB2 b U hdiv hpack hs hsucc ⟨p, k, hpp, by omega, he⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1
