import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1
import Mathlib

/-!
# Prime-cofactor descent for the normalized unitary-perfect-number equation

In the composite case two distinct primes of the support divide the cofactor,
and each is one modulo the prime exponent. In the prime case erasing the
cofactor transfers the balance from exponent p to p − 2. The remaining
three-adic budget and the single factor of eleven force p − 2 to be a
prime power coprime to three.

The seed congruence lemmas, prime-membership arguments and single-square
bound below reuse archittyagi06's parent reduction (PR 52012). The
prime-power inference in the coprime case invokes its theorem directly.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1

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

private theorem fixed_prime_cases {p : ℕ} (hp : p.Prime)
    (hd : p ∣ 9 * 367 * 11 * 13 * 19) :
    p = 3 ∨ p = 367 ∨ p = 11 ∨ p = 13 ∨ p = 19 := by
  rw [show (9 : ℕ) = 3 * 3 by decide] at hd
  simpa only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 367),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19), or_self, or_assoc] using hd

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

private theorem odd_multiple_lift {a d q : ℕ}
    (ha : Odd a) (hd : d ∣ a) (hq : q ∣ 2 ^ d + 1) : q ∣ 2 ^ a + 1 := by
  obtain ⟨w, rfl⟩ := hd
  have hw := (Nat.odd_mul.mp ha).2
  rw [pow_mul]
  exact hq.trans (by simpa using
    (Odd.nat_add_dvd_pow_add_pow (x := 2 ^ d) (y := 1) hw))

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

private theorem seed_mod8 {a : ℕ} (ha : 3 ≤ a) : (2 ^ a + 1 : ℕ) % 8 = 1 := by
  obtain ⟨k, hk⟩ : 8 ∣ 2 ^ a := pow_dvd_pow 2 ha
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

theorem cofactor_descent {a b Q : ℕ} {U : Finset ℕ}
    (hQ : Q.Prime) (hlarge : 367 < Q)
    (hU : ∀ q ∈ U, q.Prime) (hs : 2^(a+2)+1 = 3*Q)
    (heq : (2^(a+2)+1)*(∏ q ∈ U, (q+1)) =
      2^(b+2)*(9*367*11*13*19)*∏ q ∈ U, q) :
    Q ∈ U ∧ (2^a+1)*(∏ q ∈ U.erase Q, (q+1)) =
      2^b*(9*367*11*13*19)*∏ q ∈ U.erase Q, q := by
  have hnot : ¬ Q ∣ 9*367*11*13*19 := by
    intro hd
    rcases fixed_prime_cases hQ hd with h|h|h|h|h <;> omega
  have hmem := member_of_left_dvd hU hQ (by omega) hnot heq
    ((show Q ∣ 2^(a+2)+1 by rw [hs]; exact dvd_mul_left _ _).trans (dvd_mul_right _ _))
  refine ⟨hmem, ?_⟩
  rw [← Finset.mul_prod_erase U (fun q => q+1) hmem,
    ← Finset.mul_prod_erase U (fun q => q) hmem, hs, pow_add 2 b 2] at heq
  have hshift : 3*(Q+1) = 4*(2^a+1) := by rw [pow_add] at hs; omega
  have hcancel : Q*(3*(Q+1)*(∏ q ∈ U.erase Q, (q+1))) =
      Q*(4*(2^b*(9*367*11*13*19)*∏ q ∈ U.erase Q, q)) := by
    convert heq using 1 <;> ring
  have hh := Nat.eq_of_mul_eq_mul_left hQ.pos hcancel
  rw [hshift,mul_assoc] at hh
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hh

theorem shifted_prime_power {a b Q : ℕ} {U : Finset ℕ}
    (hodd : Odd a) (ha : 23 ≤ a) (h3a : ¬ 3 ∣ a) (hQ : Q.Prime)
    (hlarge : 367 < Q) (hs : 2^(a+2)+1 = 3*Q)
    (hU : ∀ q ∈ U, q.Prime ∧ q ∉ ({2,3,5,7,11,13,19,23,31,61,367,5503} : Finset ℕ))
    (hsum : (∑ q ∈ U, (q+1).factorization 3) = 1)
    (heq : (2^(a+2)+1)*(∏ q ∈ U, (q+1)) =
      2^(b+2)*(9*367*11*13*19)*∏ q ∈ U, q) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ a = p^k := by
  obtain ⟨hm,hd⟩ := cofactor_descent hQ hlarge (fun q h => (hU q h).1) hs heq
  have h9 := (seed_three_exact hodd h3a).2
  have h9' : ¬ 3 ∣ Q+1 := by
    rw [pow_add] at hs
    omega
  rw [← Finset.add_sum_erase U (fun q => (q+1).factorization 3) hm,
    Nat.factorization_eq_zero_of_not_dvd h9',zero_add] at hsum
  have hp : ∀ q ∈ U.erase Q, q.Prime := fun q h => (hU q (Finset.mem_of_mem_erase h)).1
  have hban : ∀ q ∈ U.erase Q, q ∉ ({2,3,5,7,11,13,19,23,31,61,367,5503} : Finset ℕ) :=
    fun q h => (hU q (Finset.mem_of_mem_erase h)).2
  have h2 : ∀ q ∈ U.erase Q, q ≠ 2 := by rintro q h rfl; exact hban _ h (by decide)
  have hc : ∀ q ∈ U.erase Q, ¬ q ∣ 9*367*11*13*19 := by
    intro q h hdv
    rcases fixed_prime_cases (hp q h) hdv with h'|h'|h'|h'|h' <;> subst q <;> exact hban _ h (by decide)
  have h11 : 11 ∉ U.erase Q := fun h => hban _ h (by decide)
  obtain ⟨_,_,_,h25,_,_⟩ := seed_excludes_more_indices hodd hp
    (fun h => hban _ h (by decide)) (fun h => hban _ h (by decide)) hsum hd
  rcases eleven_source_split hp h11 hd with h | h
  · exact (no_eleven_seed_for_large_exponent hodd h3a ha h25 hp h2 hc h11 h.1 h.2 hsum hd).elim
  · exact successor_branch_prime_power hodd h3a (by omega) hp h2 hc h.1 h.2 hsum hd


private theorem single_eleven_budget {b x : ℕ} {V : Finset ℕ}
    (hp : ∀ q ∈ V, q.Prime) (hn : 11 ∉ V)
    (heq : x*(∏ q ∈ V, (q+1)) = 2^b*(9*367*11*13*19)*∏ q ∈ V, q) :
    ¬11*11 ∣ x*(∏ q ∈ V, (q+1)) := by
  have h11 : Nat.Prime 11 := by decide
  have hh : ¬11 ∣ ∏ q ∈ V, q := by
    intro hd
    obtain ⟨q,hq,h⟩ := (h11.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
    exact hn (((Nat.prime_dvd_prime_iff_eq h11 (hp _ hq)).mp h) ▸ hq)
  have h2 : ¬ 11 ∣ 2^b := fun h => (by decide : ¬11 ∣ 2) (h11.dvd_of_dvd_pow h)
  rw [heq,show 2^b*(9*367*11*13*19)*(∏ q ∈ V,q) = 11*(2^b*(9*367*13*19)*(∏ q ∈ V,q)) by ring]
  rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 11)]
  intro h
  exact ((h11.dvd_mul.mp ((h11.dvd_mul.mp h).resolve_right hh)).elim h2 (by decide))

/-- With the three-adic budget spent, each nonconstant seed divisor congruent
to three modulo eight consumes the single available factor of eleven. -/
private theorem charges_eleven {a b p : ℕ} {V : Finset ℕ}
    (hU : ∀ q ∈ V, q.Prime) (hmod : ∀ q ∈ V, q % 3 = 1)
    (heq : (2^a+1)*(∏ q ∈ V, (q+1)) = 2^b*(9*367*11*13*19)*∏ q ∈ V, q)
    (hp : p.Prime) (hp8 : p % 8 = 3) (hp3 : p ≠ 3)
    (hp19 : ¬19 ∣ 2^a+1) (hpd : p ∣ 2^a+1) :
    p = 11 ∨ (p ∈ V ∧ 11 ∣ p+1) := by
  by_cases h11 : p = 11
  · exact Or.inl h11
  right
  have hpC : ¬ p ∣ 9*367*11*13*19 := by
    intro h; rcases fixed_prime_cases hp h with h|h|h|h|h
    · exact hp3 h
    · omega
    · exact h11 h
    · omega
    · exact hp19 (h ▸ hpd)
  have hm := member_of_left_dvd hU hp (by omega) hpC heq (hpd.trans (dvd_mul_right _ _))
  refine ⟨hm, ?_⟩
  have hm3 := hmod _ hm
  have hv : p+1 = 4*((p+1)/4) := by omega
  obtain ⟨r,hr,hrd,hr3⟩ := two_mod_three_factor (x := (p+1)/4) (by omega)
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hdr : r ∣ p+1 := hv ▸ hrd.trans (dvd_mul_left _ 4)
  by_cases hrC : r ∣ 9*367*11*13*19
  · rcases fixed_prime_cases hr hrC with h|h|h|h|h <;> first | omega | exact h ▸ hdr
  · have hprod := hdr.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hm)
    have hrV := member_of_left_dvd hU hr hr2 hrC heq (hprod.trans (dvd_mul_left _ _))
    have := hmod _ hrV
    omega

theorem shifted_not_multiple_three {a b Q : ℕ} {U : Finset ℕ}
    (hodd : Odd a) (ha : 23 ≤ a) (hQ : Q.Prime) (hlarge : 367 < Q)
    (hs : 2^(a+2)+1 = 3*Q)
    (hU : ∀ q ∈ U, q.Prime ∧ q ∉ ({2,3,5,7,11,13,19,23,31,61,367,5503} : Finset ℕ))
    (hsum : (∑ q ∈ U, (q+1).factorization 3) = 1)
    (heq : (2^(a+2)+1)*(∏ q ∈ U, (q+1)) =
      2^(b+2)*(9*367*11*13*19)*∏ q ∈ U, q) : ¬ 3 ∣ a := by
  intro h3a
  obtain ⟨hm,hd⟩ := cofactor_descent hQ hlarge (fun q h => (hU q h).1) hs heq
  have hp : ∀ q ∈ U.erase Q, q.Prime := fun q h => (hU q (Finset.mem_of_mem_erase h)).1
  have hban : ∀ q ∈ U.erase Q, q ∉ ({2,3,5,7,11,13,19,23,31,61,367,5503} : Finset ℕ) :=
    fun q h => (hU q (Finset.mem_of_mem_erase h)).2
  have h9 := odd_multiple_lift hodd h3a (by decide : 9 ∣ 2^3+1)
  have hshift : 3*(Q+1) = 4*(2^a+1) := by rw [pow_add] at hs; omega
  have hq3 := Nat.prime_three.factorization_pos_of_dvd (by omega : Q+1 ≠ 0) (by omega : 3 ∣ Q+1)
  rw [← Finset.add_sum_erase U (fun q => (q+1).factorization 3) hm] at hsum
  have hnot27 : ¬ 27 ∣ 2^a+1 := by
    intro hx
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : Q+1 ≠ 0)).mp
      (by change 9 ∣ Q+1; omega : 3^2 ∣ Q+1)
    omega
  have hnot9 : ¬9 ∣ a := fun h => hnot27 (odd_multiple_lift hodd h (by decide : 27 ∣ 2^9+1))
  have hnot19 : ¬19 ∣ 2^a+1 := by
    have ht : ∀ r : Fin 18, ((2^(r : ℕ)+1 : ℕ) % 19 = 0 → 9 ∣ (r : ℕ)) := by decide
    have hh := Nat.ModEq.add_right 1 (pow_two_period (m := 19) (k := 18) (by decide) (by decide) a)
    have hl := ht ⟨a % 18,Nat.mod_lt _ (by decide)⟩
    change (2^(a%18)+1) % 19 = 0 → 9 ∣ a % 18 at hl
    change (2^a+1) % 19 = (2^(a%18)+1) % 19 at hh
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hmod : ∀ q ∈ U.erase Q, q % 3 = 1 := by
    intro q h
    have hz := Finset.single_le_sum (f := fun r : ℕ => (r+1).factorization 3)
      (fun _ _ => Nat.zero_le _) h
    have hn : ¬ 3 ∣ q := fun hq => hban q h
      (by rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp _ h)).mp hq]; decide)
    by_contra hn1
    have := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1 ≠ 0) (by omega : 3 ∣ q+1)
    omega
  have h11 := single_eleven_budget hp (fun h => hban _ h (by decide)) hd
  let seed := 2^a+1
  have unique {p r : ℕ} (hpp : p.Prime) (hrp : r.Prime)
      (hp8 : p%8=3) (hr8 : r%8=3) (hp3 : p ≠ 3) (hr3 : r ≠ 3)
      (hpd : p ∣ seed) (hrd : r ∣ seed) : p = r := by
    rcases charges_eleven hp hmod hd hpp hp8 hp3 hnot19 hpd with hh | ⟨hpm,hp11⟩ <;>
      rcases charges_eleven hp hmod hd hrp hr8 hr3 hnot19 hrd with hh' | ⟨hrm,hr11⟩
    · exact hh.trans hh'.symm
    · exact (h11 (Nat.mul_dvd_mul (hh ▸ hpd) (hr11.trans (Finset.dvd_prod_of_mem _ hrm)))).elim
    · exact (h11 (Nat.mul_dvd_mul (hh' ▸ hrd) (hp11.trans (Finset.dvd_prod_of_mem _ hpm)))).elim
    · by_contra hne
      exact h11 (((Nat.mul_dvd_mul hp11 hr11).trans (pair_successor_dvd hpm hrm hne)).trans
        (dvd_mul_left _ _))
  obtain ⟨d,hda⟩ := h3a
  have hdodd : Odd d := (Nat.odd_mul.mp (hda ▸ hodd)).2
  have hd3 : ¬ 3 ∣ d := by omega
  obtain ⟨p,hpp,hpd,hp8,hp3⟩ := lower_seed_has_extra hdodd hd3 (by omega)
  have hds : d ∣ a := hda ▸ dvd_mul_left _ _
  have hpseed := odd_multiple_lift hodd hds hpd
  obtain ⟨v,hv⟩ := h9
  have hpn9 : ¬p ∣ 9 := by
    intro hdv
    have h0 := (hpp.dvd_mul.mp (show p ∣ 3*3 from hdv)).elim id id
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp h0)
  obtain ⟨w,hw⟩ := (hpp.dvd_mul.mp (hv ▸ hpseed)).resolve_left hpn9
  have hseed : 2^a+1 = 9*(p*w) := hv.trans (congrArg (9*·) hw)
  have hw0 : w ≠ 0 := by rintro rfl; simp at hseed
  have hpnosq : ¬p*p ∣ seed := by
    rcases charges_eleven hp hmod hd hpp hp8 hp3 hnot19 hpseed with h|⟨hm',_⟩
    · subst p; exact fun h => h11 (h.trans (dvd_mul_right _ _))
    · have hC : ¬ p ∣ 9*367*11*13*19 := by
        intro hc; rcases fixed_prime_cases hpp hc with h|h|h|h|h <;> subst p <;>
          omega
      exact fun h => normalized_no_square hp hpp (by omega) hC hm' hd (h.trans (dvd_mul_right _ _))
  have hall : ∀ r ∈ w.primeFactorsList, r % 8 = 1 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactorsList hr
    have hrw := Nat.dvd_of_mem_primeFactorsList hr
    have hrs : r ∣ 2^a+1 := hseed ▸ (hrw.trans (dvd_mul_left _ p)).trans (dvd_mul_left _ 9)
    have hr2 : r ≠ 2 := by
      rintro rfl; have := seed_mod8 (a := a) (by omega); omega
    rcases prime_classes_odd_seed hodd hrp hr2 hrs with h|h
    · exact h
    · exfalso
      have hr3 : r ≠ 3 := by
        rintro rfl
        apply hnot27
        rw [hseed, mul_left_comm 9 p w]
        exact (Nat.mul_dvd_mul_left 9 hrw).trans (dvd_mul_left _ _)
      have he := unique hpp hrp hp8 h hp3 hr3 hpseed hrs
      subst r
      apply hpnosq
      change p*p ∣ 2^a+1
      rw [hseed]
      exact (Nat.mul_dvd_mul_left p hrw).trans (dvd_mul_left _ _)
  have hw8 := product_mod_one w.primeFactorsList 8 (by decide) hall
  rw [Nat.prod_primeFactorsList hw0] at hw8
  have hm8 := seed_mod8 (a := a) (by omega)
  rw [hseed,Nat.mul_mod,Nat.mul_mod p w,hp8,hw8] at hm8
  omega



private theorem nontrivial_seed_order {a q : ℕ} (ha : a.Prime) (hao : Odd a)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hd : q ∣ 2^a+1) :
    a ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hp : (-2 : ZMod q)^a = 1 := by rw [hao.neg_pow]; linear_combination -hz
  have ho := ha.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp)
  have hn : orderOf (-2 : ZMod q) ≠ 1 := by
    intro h
    have hu := orderOf_eq_one_iff.mp h
    have hzero : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -hu
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
  rw [← ho.resolve_left hn]
  exact ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr htwo)

theorem composite_cofactor_factors {a b Q : ℕ} {U : Finset ℕ}
    (ha : a.Prime) (hao : Odd a) (hal : 23 ≤ a) (ha3 : ¬3 ∣ a)
    (hs : 2^a+1 = 3*Q) (hQ : ¬Q.Prime) (hl : 1 < Q)
    (hU : ∀ q ∈ U, q.Prime)
    (heq : (2^a+1)*(∏ q ∈ U, (q+1)) = 2^b*(9*367*11*13*19)*∏ q ∈ U, q) :
    ∃ q ∈ U, ∃ r ∈ U, q ≠ r ∧ q*r ∣ Q ∧ a ∣ q-1 ∧ a ∣ r-1 := by
  have hinfo {q : ℕ} (hq : q.Prime) (hqd : q ∣ Q) :
      q ∈ U ∧ a ∣ q-1 ∧ ¬q*q ∣ Q := by
    have hseed : q ∣ 2^a+1 := hs ▸ hqd.trans (dvd_mul_left _ _)
    have h2 : q ≠ 2 := by
      rintro rfl; have := seed_mod8 (a := a) (by omega); omega
    have h3 : q ≠ 3 := by
      rintro rfl
      exact (seed_three_exact hao ha3).2 (hs ▸ Nat.mul_dvd_mul_left 3 hqd)
    have hord := nontrivial_seed_order ha hao hq h2 h3 hseed
    have h8 := prime_classes_odd_seed hao hq h2 hseed
    have hsize := Nat.le_of_dvd (n := q-1) (by have := hq.two_le; omega) hord
    have hC : ¬q ∣ 9*367*11*13*19 := by
      intro h; rcases fixed_prime_cases hq h with h|h|h|h|h <;> omega
    have hm := member_of_left_dvd hU hq h2 hC heq (hseed.trans (dvd_mul_right _ _))
    refine ⟨hm,hord,fun h => normalized_no_square hU hq h2 hC hm heq ?_⟩
    exact (hs ▸ h.trans (dvd_mul_left _ 3)).trans (dvd_mul_right _ _)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : Q ≠ 1)
  obtain ⟨hqm,hqo,hqs⟩ := hinfo hq hqd
  obtain ⟨t,ht⟩ := hqd
  have ht1 : t ≠ 1 := by rintro rfl; simp at ht; exact hQ (ht ▸ hq)
  obtain ⟨r,hr,hrt⟩ := Nat.exists_prime_and_dvd ht1
  have hrQ : r ∣ Q := ht ▸ hrt.trans (dvd_mul_left _ q)
  obtain ⟨hrm,hro,_⟩ := hinfo hr hrQ
  have hp : q*r ∣ Q := ht ▸ Nat.mul_dvd_mul_left q hrt
  exact ⟨q,hqm,r,hrm,fun h => hqs (h ▸ hp),hp,hqo,hro⟩


/-- Bound the branch with two distinct support primes of prescribed order. -/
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
    (23 + b).Prime →
    (∃ q ∈ U, ∃ r ∈ U, q ≠ r ∧ q*r ∣ (2^(23+b)+1)/3 ∧
      (23+b) ∣ q-1 ∧ (23+b) ∣ r-1) → b ≤ B

/-- Bound the prime-cofactor branch surviving descent by two. -/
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
    (23 + b).Prime →
    ∀ Q : ℕ, Q.Prime → 2^(23+b)+1 = 3*Q → Q ∈ U →
    ¬3 ∣ 21+b → (∃ t k : ℕ, t.Prime ∧ 0 < k ∧ 21+b = t^k) →
    (2^(21+b)+1)*(∏ q ∈ U.erase Q, (q+1)) =
      2^(b-2)*(9*367*11*13*19)*∏ q ∈ U.erase Q, q → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1.H1 := by
  rintro ⟨B₁,hB₁⟩ ⟨B₂,hB₂⟩
  refine ⟨max 2 (max B₁ B₂), ?_⟩
  intro b U h3 hpack havoid h11 hprime
  rcases le_or_gt b 2 with hb | hb
  · exact hb.trans (le_max_left _ _)
  have heven := hpack.2.2.1
  have hodd : Odd (23+b) := ⟨b/2+11, by omega⟩
  obtain ⟨Q, hs⟩ := (seed_three_exact hodd h3).1
  have hl : 367 < Q := by
    have hle : (2 : ℕ)^12 ≤ 2^(23+b) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hle
    omega
  have hsum := hpack.2.2.2.1
  have heq := hpack.2.2.2.2
  have hu := hpack.1
  apply le_trans _ (le_max_right _ _)
  by_cases hQ : Q.Prime
  · have hshift : 21+b+2 = 23+b := by omega
    have hb' : b-2+2 = b := by omega
    have hs' : 2^(21+b+2)+1 = 3*Q := hshift ▸ hs
    have hd : (2^(21+b+2)+1)*(∏ q ∈ U,(q+1)) =
        2^(b-2+2)*(9*367*11*13*19)*∏ q ∈ U,q := by rwa [hshift,hb']
    have ho : Odd (21+b) := ⟨b/2+10,by omega⟩
    have h3' := shifted_not_multiple_three ho (by omega) hQ hl hs' hu hsum hd
    have hpow := shifted_prime_power ho (by omega) h3' hQ hl hs' hu hsum hd
    obtain ⟨hm,he⟩ := cofactor_descent hQ hl (fun q h => (hu q h).1) hs' hd
    exact (hB₂ b U h3 hpack havoid h11 hprime Q hQ hs hm h3' hpow he).trans (le_max_right _ _)
  · have hf := composite_cofactor_factors hprime hodd (by omega) h3 hs hQ (by omega)
      (fun q h => (hu q h).1) heq
    have hdiv : (2^(23+b)+1)/3 = Q := by omega
    rw [← hdiv] at hf
    exact (hB₁ b U h3 hpack havoid h11 hprime hf).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1
