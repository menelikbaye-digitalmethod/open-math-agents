import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Certified binary-period exclusions for the exponent-764 branch. -/

-- Credit: @CataP97
-- Repeated-three branch at exponent 764 and binary exponent 4 modulo 8.
-- The l = 251 chain uses a kernel-checked Pocklington certificate.

namespace Erdos1052Binary764

/-- Pocklington's criterion with potentially different witnesses for
the prime divisors of a known large part of `N-1`. -/
theorem prime_of_partial_order {N F : ℕ} (hN : 1 < N) (hF : F ∣ N - 1)
    (hsize : N < F ^ 2)
    (witness : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ F → ∃ a : ZMod N,
      a ^ (N - 1) = 1 ∧ IsUnit (a ^ ((N - 1) / ℓ) - 1)) :
    N.Prime := by
  by_contra hcomp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  let f : ZMod N →+* ZMod p := ZMod.castHom hp_dvd _
  let g := (N - 1).gcd (p - 1)
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (N - 1) (p - 1)
  change N - 1 = g * k at hk
  have hc : F.Coprime k := by
    by_contra hcf
    obtain ⟨ℓ, hℓ, hℓF, hℓk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcf
    obtain ⟨a, ha, hu⟩ := witness ℓ hℓ hℓF
    let b := f a
    have hb : b ^ (N - 1) = 1 := by
      simpa only [map_pow, map_one] using congrArg f ha
    have hb0 : b ≠ 0 := by
      intro hz
      rw [hz, zero_pow (Nat.sub_pos_of_lt hN).ne'] at hb
      exact zero_ne_one hb
    have horder : orderOf b ∣ g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hb)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0))
    obtain ⟨c, hc⟩ := hℓk
    have he : N - 1 = ℓ * (g * c) := by
      rw [hk, hc]
      ring
    have hdiv : g ∣ (N - 1) / ℓ := by
      rw [he, Nat.mul_div_cancel_left _ hℓ.pos]
      exact dvd_mul_right _ _
    have hpow : b ^ ((N - 1) / ℓ) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (horder.trans hdiv)
    have hu' : IsUnit (b ^ ((N - 1) / ℓ) - 1) := by
      simpa only [map_sub, map_pow, map_one] using hu.map f
    exact hu'.ne_zero (sub_eq_zero.mpr hpow)
  have hg : F ∣ g := hc.dvd_of_dvd_mul_right (hk ▸ hF)
  have hFle : F ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hg.trans (Nat.gcd_dvd_right _ _))
  have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  exact (Nat.lt_irrefl N)
    (hsize.trans_le ((Nat.pow_le_pow_left (by omega : F ≤ p) 2).trans hpsq))

/-- Prime divisors of a product of explicitly certified primes occur in the list. -/
theorem prime_mem_of_dvd_prod {p : ℕ} (hp : p.Prime) (xs : List ℕ)
    (hprime : ∀ q ∈ xs, q.Prime) (h : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil => exact (hp.not_dvd_one (by simpa using h)).elim
  | cons a tail ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hhead | htail
    · have ha := hprime a (List.mem_cons_self ..)
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp ha).mp hhead))
    · exact List.mem_cons.mpr (Or.inr (ih
        (fun q hq ↦ hprime q (List.mem_cons_of_mem _ hq)) htail))


end Erdos1052Binary764

/- A certificate format with literal exponents and multiplication checks. -/

namespace Erdos1052Binary764

theorem prime_of_explicit_order {N F e : ℕ} (hN : 1 < N) (he : e = N - 1)
    (hF : F ∣ e) (hsize : N < F ^ 2)
    (witness : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ F → ∃ (a : ZMod N) (r : ℕ),
      r * ℓ = e ∧ a ^ e = 1 ∧ IsUnit (a ^ r - 1)) : N.Prime := by
  subst e
  refine prime_of_partial_order hN hF hsize ?_
  intro ℓ hp hDvd
  obtain ⟨a, r, hr, ha, hu⟩ := witness ℓ hp hDvd
  have hExp : (N - 1) / ℓ = r := by
    rw [← hr, mul_comm r ℓ, Nat.mul_div_cancel_left _ hp.pos]
  exact ⟨a, ha, hExp.symm ▸ hu⟩

theorem prime_of_one_factor {N e p r : ℕ} (hN : 1 < N) (he : e = N - 1)
    (hp : p.Prime) (hpr : r * p = e) (hsize : N < p ^ 2)
    (a : ZMod N) (ha : a ^ e = 1) (hu : IsUnit (a ^ r - 1)) : N.Prime := by
  refine prime_of_explicit_order hN he (F := p)
    ⟨r, hpr.symm.trans (mul_comm _ _)⟩ hsize ?_
  intro l hl hd
  have hlp := (Nat.prime_dvd_prime_iff_eq hl hp).mp hd
  exact hlp.symm ▸ ⟨a, r, hpr, ha, hu⟩

theorem prime_of_factor_list {N e F : ℕ} (xs : List ℕ) (hN : 1 < N)
    (he : e = N - 1) (hprod : xs.prod = F) (hF : F ∣ e) (hsize : N < F ^ 2)
    (data : ∀ l ∈ xs, l.Prime ∧ ∃ (a : ZMod N) (r : ℕ),
      r * l = e ∧ a ^ e = 1 ∧ IsUnit (a ^ r - 1)) : N.Prime := by
  refine prime_of_explicit_order hN he hF hsize ?_
  intro l hl hd
  have hlx := prime_mem_of_dvd_prod hl xs (fun x hx ↦ (data x hx).1)
    (hprod.symm ▸ hd)
  exact (data l hlx).2


end Erdos1052Binary764

/- Unit product sources and their finite divisibility conflicts. -/

namespace Erdos1052Binary764

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)




theorem prime_no_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 2 :=
  fun h ↦ ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2

theorem simple_exp {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hp : p ∈ n.primeFactors) (hp3 : 3 < p) :
    n.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := (hprime.dvd_iff_one_le_factorization hn.2.ne').mp
    (Nat.dvd_of_mem_primeFactors hp)
  by_contra he
  have hsq := (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (by omega : 2 ≤ n.factorization p)
  have he' := (hrep p).mp ⟨hprime, by omega, hsq⟩
  omega

theorem mem_of_supply {n s p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp3 : 3 < p) (hs : (s ∈ n.primeFactors ∧ p ∣ 1 + s ^ n.factorization s)) : p ∈ n.primeFactors := by
  have hD := hs.2.trans (dvd_prod_of_mem (fun q : ℕ ↦ 1 + q ^ n.factorization q) hs.1)
  change p ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hD
  rw [prod_eq_two_mul hn] at hD
  exact hp.mem_primeFactors
    ((hp.dvd_mul.mp hD).resolve_left (prime_no_two hp (by omega))) hn.2.ne'

theorem binary_supply {n d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 0 < d) (hres : n.factorization 2 % (2*d) = d)
    (hdiv : p ∣ 2^d + 1) : (2 ∈ n.primeFactors ∧ p ∣ 1 + 2 ^ n.factorization 2) := by
  have hpos := Nat.mod_le (n.factorization 2) (2*d)
  rw [hres] at hpos
  refine ⟨Nat.prime_two.mem_primeFactors
    ((Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)) hn.2.ne', ?_⟩
  have hbase : p ∣ 1 + 2 ^ d := by simpa only [add_comm] using hdiv
  exact hbase.trans (one_add_pow_dvd_of_odd_mul hres)

theorem three_supply {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 764) (hdiv : p ∣ 3^764 + 1) : (3 ∈ n.primeFactors ∧ p ∣ 1 + 3 ^ n.factorization 3) := by
  refine ⟨Nat.prime_three.mem_primeFactors
    ((Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)) hn.2.ne', ?_⟩
  simpa only [hthree, add_comm] using hdiv

theorem successor_supply {n s q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hq : q.Prime) (hq3 : 3 < q)
    (hs : (s ∈ n.primeFactors ∧ q ∣ 1 + s ^ n.factorization s)) (hd : p ∣ q + 1) : (q ∈ n.primeFactors ∧ p ∣ 1 + q ^ n.factorization q) := by
  have hqmem := mem_of_supply hn hq hq3 hs
  exact ⟨hqmem, by simpa only [simple_exp hn hrep hqmem hq3, pow_one, add_comm] using hd⟩

private theorem square_impossible {n p : ℕ} (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (hp : p.Prime) (hp3 : 3 < p) (hsq : p^2 ∣ 2*n) : False := by
  have hc := (hp.coprime_iff_not_dvd.mpr (prime_no_two hp (by omega))).pow_left 2
  have he := (hrep p).mp ⟨hp, by omega, hc.dvd_of_dvd_mul_left hsq⟩
  omega

theorem square_supply_conflict {n s p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hp : p.Prime) (hp3 : 3 < p)
    (hs : (s ∈ n.primeFactors ∧ (p^2) ∣ 1 + s ^ n.factorization s)) : False := by
  have hd := hs.2.trans (dvd_prod_of_mem (fun q : ℕ ↦ 1 + q ^ n.factorization q) hs.1)
  change p^2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hd
  rw [prod_eq_two_mul hn] at hd
  exact square_impossible hrep hp hp3 hd

theorem two_supply_conflict {n s t p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hp : p.Prime) (hp3 : 3 < p)
    (hne : s ≠ t) (hs : (s ∈ n.primeFactors ∧ p ∣ 1 + s ^ n.factorization s)) (ht : (t ∈ n.primeFactors ∧ p ∣ 1 + t ^ n.factorization t)) : False := by
  have ht' := ht.2.trans (dvd_prod_of_mem (fun q : ℕ ↦ 1 + q ^ n.factorization q) (mem_erase.mpr ⟨hne.symm, ht.1⟩))
  have hd : p^2 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [← prod_erase_mul n.primeFactors (fun q : ℕ ↦ 1 + q ^ n.factorization q) hs.1, pow_two]
    exact Nat.mul_dvd_mul ht' hs.2
  change p^2 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) at hd
  rw [prod_eq_two_mul hn] at hd
  exact square_impossible hrep hp hp3 hd

theorem root_41 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hthree : n.factorization 3 = 764) : (3 ∈ n.primeFactors ∧ 41 ∣ 1 + 3 ^ n.factorization 3) := by
  apply three_supply hn hthree
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  reduce_mod_char

theorem root_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 8 = 4) : (2 ∈ n.primeFactors ∧ 17 ∣ 1 + 2 ^ n.factorization 2) :=
  binary_supply (d := 4) hn (by decide) ha (by decide)

theorem root_7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (hthree : n.factorization 3 = 764) : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) :=
  successor_supply hn hrep (by norm_num) (by norm_num) (root_41 hn hthree) (by decide)

/-- A prime divisor of the odd index `a/4` forces the half-period residue. -/
theorem residue_of_dvd_index {a l : ℕ} (ha : a % 8 = 4) (hdiv : l ∣ a / 4) :
    a % (2 * (4 * l)) = 4 * l := by
  have ha' : a = 4 * (a / 4) := by omega
  have hm : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hodd : Odd k := (Nat.odd_mul.mp (hk ▸ hm)).2
  rw [ha', hk, ← mul_assoc, mul_comm 2 (4 * l), Nat.mul_mod_mul_left,
    Nat.odd_iff.mp hodd, mul_one]

/-- The mandatory sources 3, 7, 17 and 41 already consume six powers of two. -/
theorem exponent_gt_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (hthree : n.factorization 3 = 764) (ha : n.factorization 2 % 8 = 4) :
    4 < n.factorization 2 := by
  have h3 := (root_41 hn hthree).1
  have h41 := mem_of_supply hn (by norm_num : Nat.Prime 41) (by decide) (root_41 hn hthree)
  have h17 := mem_of_supply hn (by norm_num : Nat.Prime 17) (by decide) (root_17 hn ha)
  have h7 := mem_of_supply hn (by norm_num : Nat.Prime 7) (by decide) (root_7 hn hrep hthree)
  let T : Finset ℕ := {3, 7, 17, 41}
  have hsub : T ⊆ n.primeFactors := by
    intro p h
    simp only [T, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  have heven' : 2 ∣ 1 + 3 ^ 764 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    reduce_mod_char
  have heven : 2 ∣ (1 + 3 ^ n.factorization 3) := by
    exact hthree.symm ▸ heven'
  have hprod : ∏ p ∈ T, (1 + p ^ n.factorization p) = (1 + 3 ^ n.factorization 3) * (8 * (18 * 42)) := by
    simp [T, simple_exp hn hrep h7 (by decide),
      simple_exp hn hrep h17 (by decide), simple_exp hn hrep h41 (by decide)]
  have h64 : 64 ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact Nat.mul_dvd_mul heven (by decide : 32 ∣ 8 * (18 * 42))
  have hbig := h64.trans (Finset.prod_dvd_prod_of_subset T n.primeFactors (fun q : ℕ ↦ 1 + q ^ n.factorization q) hsub)
  change 64 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at hbig
  rw [prod_eq_two_mul hn] at hbig
  have h32 : 2^5 ∣ n := by
    obtain ⟨k, hk⟩ := hbig
    exact ⟨k, by norm_num; omega⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mp h32


end Erdos1052Binary764

namespace Erdos1052Binary764

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_419527_pow_2 : (2 : ZMod 419527) ^ 419526 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_419527_inv_457 :
    ((2 : ZMod 419527) ^ 918 - 1) * (96020 : ZMod 419527) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_419527_inv_17 :
    ((2 : ZMod 419527) ^ 24678 - 1) * (63457 : ZMod 419527) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_419527 : Nat.Prime 419527 := by
  refine prime_of_factor_list (N := 419527) (e := 419526) (F := 7769) [457, 17]
    (by norm_num) (by norm_num) (by norm_num) ⟨54, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 918, by norm_num, prime_419527_pow_2,
      IsUnit.of_mul_eq_one (96020 : ZMod 419527) prime_419527_inv_457⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 24678, by norm_num, prime_419527_pow_2,
      IsUnit.of_mul_eq_one (63457 : ZMod 419527) prime_419527_inv_17⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1864388056649_pow_2 : (2 : ZMod 1864388056649) ^ 1864388056648 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1864388056649_inv_419527 :
    ((2 : ZMod 1864388056649) ^ 4444024 - 1) * (232904982995 : ZMod 1864388056649) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1864388056649_inv_173 :
    ((2 : ZMod 1864388056649) ^ 10776809576 - 1) * (368119445848 : ZMod 1864388056649) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1864388056649 : Nat.Prime 1864388056649 := by
  refine prime_of_factor_list (N := 1864388056649) (e := 1864388056648) (F := 72578171) [419527, 173]
    (by norm_num) (by norm_num) (by norm_num) ⟨25688, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨prime_419527,
    ⟨2, 4444024, by norm_num, prime_1864388056649_pow_2,
      IsUnit.of_mul_eq_one (232904982995 : ZMod 1864388056649) prime_1864388056649_inv_419527⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 10776809576, by norm_num, prime_1864388056649_pow_2,
      IsUnit.of_mul_eq_one (368119445848 : ZMod 1864388056649) prime_1864388056649_inv_173⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_41113485425223749_pow_2 : (2 : ZMod 41113485425223749) ^ 41113485425223748 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_41113485425223749_inv_1864388056649 :
    ((2 : ZMod 41113485425223749) ^ 22052 - 1) * (2914045441414645 : ZMod 41113485425223749) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_41113485425223749 : Nat.Prime 41113485425223749 :=
  prime_of_one_factor (N := 41113485425223749) (p := 1864388056649) (e := 41113485425223748) (r := 22052)
    (by norm_num) (by norm_num) prime_1864388056649 (by norm_num) (by norm_num) 2
    prime_41113485425223749_pow_2 (IsUnit.of_mul_eq_one (2914045441414645 : ZMod 41113485425223749) prime_41113485425223749_inv_1864388056649)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_5519485418336288303251_pow_3 : (3 : ZMod 5519485418336288303251) ^ 5519485418336288303250 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_5519485418336288303251_inv_41113485425223749 :
    ((3 : ZMod 5519485418336288303251) ^ 134250 - 1) * (5314546487471930663725 : ZMod 5519485418336288303251) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_5519485418336288303251 : Nat.Prime 5519485418336288303251 :=
  prime_of_one_factor (N := 5519485418336288303251) (p := 41113485425223749) (e := 5519485418336288303250) (r := 134250)
    (by norm_num) (by norm_num) prime_41113485425223749 (by norm_num) (by norm_num) 3
    prime_5519485418336288303251_pow_3 (IsUnit.of_mul_eq_one (5314546487471930663725 : ZMod 5519485418336288303251) prime_5519485418336288303251_inv_41113485425223749)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_19192897_pow_2 : (2 : ZMod 19192897) ^ 19192896 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_19192897_inv_383 :
    ((2 : ZMod 19192897) ^ 50112 - 1) * (6926111 : ZMod 19192897) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_19192897_inv_29 :
    ((2 : ZMod 19192897) ^ 661824 - 1) * (7490243 : ZMod 19192897) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_19192897 : Nat.Prime 19192897 := by
  refine prime_of_factor_list (N := 19192897) (e := 19192896) (F := 11107) [383, 29]
    (by norm_num) (by norm_num) (by norm_num) ⟨1728, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 50112, by norm_num, prime_19192897_pow_2,
      IsUnit.of_mul_eq_one (6926111 : ZMod 19192897) prime_19192897_inv_383⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 661824, by norm_num, prime_19192897_pow_2,
      IsUnit.of_mul_eq_one (7490243 : ZMod 19192897) prime_19192897_inv_29⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1603673_pow_2 : (2 : ZMod 1603673) ^ 1603672 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1603673_inv_4091 :
    ((2 : ZMod 1603673) ^ 392 - 1) * (1393722 : ZMod 1603673) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1603673 : Nat.Prime 1603673 :=
  prime_of_one_factor (N := 1603673) (p := 4091) (e := 1603672) (r := 392)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
    prime_1603673_pow_2 (IsUnit.of_mul_eq_one (1393722 : ZMod 1603673) prime_1603673_inv_4091)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_94291866932171243501_pow_3 : (3 : ZMod 94291866932171243501) ^ 94291866932171243500 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_94291866932171243501_inv_19192897 :
    ((3 : ZMod 94291866932171243501) ^ 4912852235500 - 1) * (55552309132506538860 : ZMod 94291866932171243501) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_94291866932171243501_inv_1603673 :
    ((3 : ZMod 94291866932171243501) ^ 58797439959500 - 1) * (16582958933072095761 : ZMod 94291866932171243501) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_94291866932171243501 : Nat.Prime 94291866932171243501 := by
  refine prime_of_factor_list (N := 94291866932171243501) (e := 94291866932171243500) (F := 30779130710681) [19192897, 1603673]
    (by norm_num) (by norm_num) (by norm_num) ⟨3063500, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨prime_19192897,
    ⟨3, 4912852235500, by norm_num, prime_94291866932171243501_pow_3,
      IsUnit.of_mul_eq_one (55552309132506538860 : ZMod 94291866932171243501) prime_94291866932171243501_inv_19192897⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_1603673,
    ⟨3, 58797439959500, by norm_num, prime_94291866932171243501_pow_3,
      IsUnit.of_mul_eq_one (16582958933072095761 : ZMod 94291866932171243501) prime_94291866932171243501_inv_1603673⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_12752487613_pow_2 : (2 : ZMod 12752487613) ^ 12752487612 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_12752487613_inv_1861 :
    ((2 : ZMod 12752487613) ^ 6852492 - 1) * (8371222552 : ZMod 12752487613) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_12752487613_inv_947 :
    ((2 : ZMod 12752487613) ^ 13466196 - 1) * (4749159842 : ZMod 12752487613) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_12752487613 : Nat.Prime 12752487613 := by
  refine prime_of_factor_list (N := 12752487613) (e := 12752487612) (F := 1762367) [1861, 947]
    (by norm_num) (by norm_num) (by norm_num) ⟨7236, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 6852492, by norm_num, prime_12752487613_pow_2,
      IsUnit.of_mul_eq_one (8371222552 : ZMod 12752487613) prime_12752487613_inv_1861⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 13466196, by norm_num, prime_12752487613_pow_2,
      IsUnit.of_mul_eq_one (4749159842 : ZMod 12752487613) prime_12752487613_inv_947⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_47970133603445383501_pow_3 : (3 : ZMod 47970133603445383501) ^ 47970133603445383500 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_47970133603445383501_inv_12752487613 :
    ((3 : ZMod 47970133603445383501) ^ 3761629500 - 1) * (19912071129708516162 : ZMod 47970133603445383501) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_47970133603445383501 : Nat.Prime 47970133603445383501 :=
  prime_of_one_factor (N := 47970133603445383501) (p := 12752487613) (e := 47970133603445383500) (r := 3761629500)
    (by norm_num) (by norm_num) prime_12752487613 (by norm_num) (by norm_num) 3
    prime_47970133603445383501_pow_3 (IsUnit.of_mul_eq_one (19912071129708516162 : ZMod 47970133603445383501) prime_47970133603445383501_inv_12752487613)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_842887_pow_2 : (2 : ZMod 842887) ^ 842886 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_842887_inv_43 :
    ((2 : ZMod 842887) ^ 19602 - 1) * (534183 : ZMod 842887) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_842887_inv_11 :
    ((2 : ZMod 842887) ^ 76626 - 1) * (191479 : ZMod 842887) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_842887 : Nat.Prime 842887 := by
  refine prime_of_factor_list (N := 842887) (e := 842886) (F := 5203) [43, 11, 11]
    (by norm_num) (by norm_num) (by norm_num) ⟨162, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 19602, by norm_num, prime_842887_pow_2,
      IsUnit.of_mul_eq_one (534183 : ZMod 842887) prime_842887_inv_43⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 76626, by norm_num, prime_842887_pow_2,
      IsUnit.of_mul_eq_one (191479 : ZMod 842887) prime_842887_inv_11⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 76626, by norm_num, prime_842887_pow_2,
      IsUnit.of_mul_eq_one (191479 : ZMod 842887) prime_842887_inv_11⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_184711_pow_2 : (2 : ZMod 184711) ^ 184710 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_184711_inv_131 :
    ((2 : ZMod 184711) ^ 1410 - 1) * (57878 : ZMod 184711) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_184711_inv_47 :
    ((2 : ZMod 184711) ^ 3930 - 1) * (56820 : ZMod 184711) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_184711 : Nat.Prime 184711 := by
  refine prime_of_factor_list (N := 184711) (e := 184710) (F := 6157) [131, 47]
    (by norm_num) (by norm_num) (by norm_num) ⟨30, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 1410, by norm_num, prime_184711_pow_2,
      IsUnit.of_mul_eq_one (57878 : ZMod 184711) prime_184711_inv_131⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 3930, by norm_num, prime_184711_pow_2,
      IsUnit.of_mul_eq_one (56820 : ZMod 184711) prime_184711_inv_47⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4710883168879506001_pow_3 : (3 : ZMod 4710883168879506001) ^ 4710883168879506000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4710883168879506001_inv_842887 :
    ((3 : ZMod 4710883168879506001) ^ 5588985438000 - 1) * (1451648304654914444 : ZMod 4710883168879506001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4710883168879506001_inv_184711 :
    ((3 : ZMod 4710883168879506001) ^ 25504074846000 - 1) * (4267512663151952364 : ZMod 4710883168879506001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_4710883168879506001 : Nat.Prime 4710883168879506001 := by
  refine prime_of_factor_list (N := 4710883168879506001) (e := 4710883168879506000) (F := 155690500657) [842887, 184711]
    (by norm_num) (by norm_num) (by norm_num) ⟨30258000, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨prime_842887,
    ⟨3, 5588985438000, by norm_num, prime_4710883168879506001_pow_3,
      IsUnit.of_mul_eq_one (1451648304654914444 : ZMod 4710883168879506001) prime_4710883168879506001_inv_842887⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_184711,
    ⟨3, 25504074846000, by norm_num, prime_4710883168879506001_pow_3,
      IsUnit.of_mul_eq_one (4267512663151952364 : ZMod 4710883168879506001) prime_4710883168879506001_inv_184711⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_180361_pow_2 : (2 : ZMod 180361) ^ 180360 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_180361_pow_3 : (3 : ZMod 180361) ^ 180360 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_180361_inv_167 :
    ((2 : ZMod 180361) ^ 1080 - 1) * (33858 : ZMod 180361) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_180361_inv_5 :
    ((3 : ZMod 180361) ^ 36072 - 1) * (150580 : ZMod 180361) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_180361 : Nat.Prime 180361 := by
  refine prime_of_factor_list (N := 180361) (e := 180360) (F := 835) [167, 5]
    (by norm_num) (by norm_num) (by norm_num) ⟨216, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 1080, by norm_num, prime_180361_pow_2,
      IsUnit.of_mul_eq_one (33858 : ZMod 180361) prime_180361_inv_167⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 36072, by norm_num, prime_180361_pow_3,
      IsUnit.of_mul_eq_one (150580 : ZMod 180361) prime_180361_inv_5⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1481124532001_pow_3 : (3 : ZMod 1481124532001) ^ 1481124532000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1481124532001_inv_180361 :
    ((3 : ZMod 1481124532001) ^ 8212000 - 1) * (577288494209 : ZMod 1481124532001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1481124532001_inv_2053 :
    ((3 : ZMod 1481124532001) ^ 721444000 - 1) * (511251706000 : ZMod 1481124532001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1481124532001 : Nat.Prime 1481124532001 := by
  refine prime_of_factor_list (N := 1481124532001) (e := 1481124532000) (F := 370281133) [180361, 2053]
    (by norm_num) (by norm_num) (by norm_num) ⟨4000, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨prime_180361,
    ⟨3, 8212000, by norm_num, prime_1481124532001_pow_3,
      IsUnit.of_mul_eq_one (577288494209 : ZMod 1481124532001) prime_1481124532001_inv_180361⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 721444000, by norm_num, prime_1481124532001_pow_3,
      IsUnit.of_mul_eq_one (511251706000 : ZMod 1481124532001) prime_1481124532001_inv_2053⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_269089806001_pow_3 : (3 : ZMod 269089806001) ^ 269089806000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_269089806001_inv_10223 :
    ((3 : ZMod 269089806001) ^ 26322000 - 1) * (87352281056 : ZMod 269089806001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_269089806001_inv_107 :
    ((3 : ZMod 269089806001) ^ 2514858000 - 1) * (13316614618 : ZMod 269089806001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_269089806001 : Nat.Prime 269089806001 := by
  refine prime_of_factor_list (N := 269089806001) (e := 269089806000) (F := 1093861) [10223, 107]
    (by norm_num) (by norm_num) (by norm_num) ⟨246000, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 26322000, by norm_num, prime_269089806001_pow_3,
      IsUnit.of_mul_eq_one (87352281056 : ZMod 269089806001) prime_269089806001_inv_10223⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 2514858000, by norm_num, prime_269089806001_pow_3,
      IsUnit.of_mul_eq_one (13316614618 : ZMod 269089806001) prime_269089806001_inv_107⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_3173389601_pow_3 : (3 : ZMod 3173389601) ^ 3173389600 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_3173389601_inv_6947 :
    ((3 : ZMod 3173389601) ^ 456800 - 1) * (2489124686 : ZMod 3173389601) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_3173389601_inv_571 :
    ((3 : ZMod 3173389601) ^ 5557600 - 1) * (2336382703 : ZMod 3173389601) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_3173389601 : Nat.Prime 3173389601 := by
  refine prime_of_factor_list (N := 3173389601) (e := 3173389600) (F := 3966737) [6947, 571]
    (by norm_num) (by norm_num) (by norm_num) ⟨800, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 456800, by norm_num, prime_3173389601_pow_3,
      IsUnit.of_mul_eq_one (2489124686 : ZMod 3173389601) prime_3173389601_inv_6947⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 5557600, by norm_num, prime_3173389601_pow_3,
      IsUnit.of_mul_eq_one (2336382703 : ZMod 3173389601) prime_3173389601_inv_571⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_229668251_pow_3 : (3 : ZMod 229668251) ^ 229668250 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_229668251_inv_3547 :
    ((3 : ZMod 229668251) ^ 64750 - 1) * (102680082 : ZMod 229668251) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_229668251_inv_37 :
    ((3 : ZMod 229668251) ^ 6207250 - 1) * (159371277 : ZMod 229668251) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_229668251 : Nat.Prime 229668251 := by
  refine prime_of_factor_list (N := 229668251) (e := 229668250) (F := 131239) [3547, 37]
    (by norm_num) (by norm_num) (by norm_num) ⟨1750, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 64750, by norm_num, prime_229668251_pow_3,
      IsUnit.of_mul_eq_one (102680082 : ZMod 229668251) prime_229668251_inv_3547⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 6207250, by norm_num, prime_229668251_pow_3,
      IsUnit.of_mul_eq_one (159371277 : ZMod 229668251) prime_229668251_inv_37⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_22624001_pow_2 : (2 : ZMod 22624001) ^ 22624000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_22624001_pow_3 : (3 : ZMod 22624001) ^ 22624000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_22624001_inv_101 :
    ((3 : ZMod 22624001) ^ 224000 - 1) * (3937454 : ZMod 22624001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_22624001_inv_7 :
    ((3 : ZMod 22624001) ^ 3232000 - 1) * (5078663 : ZMod 22624001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_22624001_inv_5 :
    ((2 : ZMod 22624001) ^ 4524800 - 1) * (18835779 : ZMod 22624001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_22624001 : Nat.Prime 22624001 := by
  refine prime_of_factor_list (N := 22624001) (e := 22624000) (F := 88375) [101, 7, 5, 5, 5]
    (by norm_num) (by norm_num) (by norm_num) ⟨256, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 224000, by norm_num, prime_22624001_pow_3,
      IsUnit.of_mul_eq_one (3937454 : ZMod 22624001) prime_22624001_inv_101⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 3232000, by norm_num, prime_22624001_pow_3,
      IsUnit.of_mul_eq_one (5078663 : ZMod 22624001) prime_22624001_inv_7⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 4524800, by norm_num, prime_22624001_pow_2,
      IsUnit.of_mul_eq_one (18835779 : ZMod 22624001) prime_22624001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 4524800, by norm_num, prime_22624001_pow_2,
      IsUnit.of_mul_eq_one (18835779 : ZMod 22624001) prime_22624001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 4524800, by norm_num, prime_22624001_pow_2,
      IsUnit.of_mul_eq_one (18835779 : ZMod 22624001) prime_22624001_inv_5⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_3775501_pow_2 : (2 : ZMod 3775501) ^ 3775500 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_3775501_pow_3 : (3 : ZMod 3775501) ^ 3775500 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_3775501_inv_839 :
    ((3 : ZMod 3775501) ^ 4500 - 1) * (1161482 : ZMod 3775501) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_3775501_inv_5 :
    ((2 : ZMod 3775501) ^ 755100 - 1) * (392781 : ZMod 3775501) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_3775501 : Nat.Prime 3775501 := by
  refine prime_of_factor_list (N := 3775501) (e := 3775500) (F := 104875) [839, 5, 5, 5]
    (by norm_num) (by norm_num) (by norm_num) ⟨36, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 4500, by norm_num, prime_3775501_pow_3,
      IsUnit.of_mul_eq_one (1161482 : ZMod 3775501) prime_3775501_inv_839⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 755100, by norm_num, prime_3775501_pow_2,
      IsUnit.of_mul_eq_one (392781 : ZMod 3775501) prime_3775501_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 755100, by norm_num, prime_3775501_pow_2,
      IsUnit.of_mul_eq_one (392781 : ZMod 3775501) prime_3775501_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 755100, by norm_num, prime_3775501_pow_2,
      IsUnit.of_mul_eq_one (392781 : ZMod 3775501) prime_3775501_inv_5⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2787601_pow_3 : (3 : ZMod 2787601) ^ 2787600 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2787601_inv_101 :
    ((3 : ZMod 2787601) ^ 27600 - 1) * (1446330 : ZMod 2787601) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2787601_inv_23 :
    ((3 : ZMod 2787601) ^ 121200 - 1) * (1207670 : ZMod 2787601) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_2787601 : Nat.Prime 2787601 := by
  refine prime_of_factor_list (N := 2787601) (e := 2787600) (F := 2323) [101, 23]
    (by norm_num) (by norm_num) (by norm_num) ⟨1200, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 27600, by norm_num, prime_2787601_pow_3,
      IsUnit.of_mul_eq_one (1446330 : ZMod 2787601) prime_2787601_inv_101⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 121200, by norm_num, prime_2787601_pow_3,
      IsUnit.of_mul_eq_one (1207670 : ZMod 2787601) prime_2787601_inv_23⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2020001_pow_3 : (3 : ZMod 2020001) ^ 2020000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2020001_inv_101 :
    ((3 : ZMod 2020001) ^ 20000 - 1) * (790105 : ZMod 2020001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2020001_inv_5 :
    ((3 : ZMod 2020001) ^ 404000 - 1) * (1453985 : ZMod 2020001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_2020001 : Nat.Prime 2020001 := by
  refine prime_of_factor_list (N := 2020001) (e := 2020000) (F := 63125) [101, 5, 5, 5, 5]
    (by norm_num) (by norm_num) (by norm_num) ⟨32, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 20000, by norm_num, prime_2020001_pow_3,
      IsUnit.of_mul_eq_one (790105 : ZMod 2020001) prime_2020001_inv_101⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 404000, by norm_num, prime_2020001_pow_3,
      IsUnit.of_mul_eq_one (1453985 : ZMod 2020001) prime_2020001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 404000, by norm_num, prime_2020001_pow_3,
      IsUnit.of_mul_eq_one (1453985 : ZMod 2020001) prime_2020001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 404000, by norm_num, prime_2020001_pow_3,
      IsUnit.of_mul_eq_one (1453985 : ZMod 2020001) prime_2020001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 404000, by norm_num, prime_2020001_pow_3,
      IsUnit.of_mul_eq_one (1453985 : ZMod 2020001) prime_2020001_inv_5⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1074001_pow_2 : (2 : ZMod 1074001) ^ 1074000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1074001_pow_3 : (3 : ZMod 1074001) ^ 1074000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1074001_inv_179 :
    ((3 : ZMod 1074001) ^ 6000 - 1) * (392748 : ZMod 1074001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1074001_inv_5 :
    ((2 : ZMod 1074001) ^ 214800 - 1) * (566315 : ZMod 1074001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1074001 : Nat.Prime 1074001 := by
  refine prime_of_factor_list (N := 1074001) (e := 1074000) (F := 22375) [179, 5, 5, 5]
    (by norm_num) (by norm_num) (by norm_num) ⟨48, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 6000, by norm_num, prime_1074001_pow_3,
      IsUnit.of_mul_eq_one (392748 : ZMod 1074001) prime_1074001_inv_179⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 214800, by norm_num, prime_1074001_pow_2,
      IsUnit.of_mul_eq_one (566315 : ZMod 1074001) prime_1074001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 214800, by norm_num, prime_1074001_pow_2,
      IsUnit.of_mul_eq_one (566315 : ZMod 1074001) prime_1074001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 214800, by norm_num, prime_1074001_pow_2,
      IsUnit.of_mul_eq_one (566315 : ZMod 1074001) prime_1074001_inv_5⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_pow_138 : (138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_5519485418336288303251 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 1827124473897908631794938955259949665715861459855366563838644507491181504163121263485389238543079906618389516993381364896687667700429857454656249259538712452559319850984762485908317787674978353782340153032096482293587321893593703618347602068981649983689270725642080894820953330000 - 1) * (9853941445173858618438542624034725335334452033421417908742787093303485023494556311885760117621607288361000503709119773964666844848712881023862669067968390626132721520175126071784050969310153925708825267722578087439817561898432326993585020379296456102027852426213506186105437622803916301391178131268544 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_94291866932171243501 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 106952881720110069239626940674256448350530830477117032082834129249720243223878492463800094321057585260923909180561464515912157188740958963754432051468596999701519142399047052238884268224092136624529248868134041721751856960395240212216948180532668895663151249112843465775931170830000 - 1) * (3662104952806120397890627714375448233531758454815652090048548715089734708415771414040777622435923054463309201867121405247086960274137792235167088085730985190513710087870163526596312925759990517001391478553705933897969312298551744191857834184965127285517103954610029934130033077790225279389901114453924 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_47970133603445383501 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 210230535827412081326741301658788143136122312856838022667708385103903849354117487819516222937294139588094849013149891520650706302932457018500937474738002038686322627071742578857497712437236032316484868986319471294910675961942088312792454737737521972962883377698862493657294970830000 - 1) * (2530046359588440047151827037014433322817134051512151605189430774653941027420654954749074701212830461285779838358910044560619404734360674773864080499746077494962936787856638336277937366209564420421744140524930848129817783640559950485381427610323024851385993018745366930837699298641025886246633333012178 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_4710883168879506001 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 2140742304497344986935582660827321532194063960572826900737751618311885109147939210989042143821267920715124738804750795857941008547770615972981668688596000656906165623842483122733492053912486744232996557101687131892923400844334889601695215629095919800971891153072102033975698295830000 - 1) * (9379536708620409274261869214737440018188181437292249690298929864212416308391285587592998644470933965866489346438804338454516192028377724469219005569805566849875947061219773101989710811462992507601899195022793206201042969735289983792882924734130958997161096018537176289446789252078569690781695503016638 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_1481124532001 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 6808871687203989968992557657381507035566933291915505793183900914423663134406317720027626605335496753653537058556928854396665532859343061438812556685088078714413659685716605446511463120088876274457726215801888873179530820303784765908786819733597630227436976996528164916441932502216715830000 - 1) * (5868629061204863409031333379723354244772615229074055351992217887863326898936196619358882259042717377152672132969733008604896644974110116132187196265181104283976542435179728924543463786216192860167994599367207757251196944730144116588489979845710485500898320902571930655170872435203242973689855881718866 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_269089806001 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 37477402213918841283902377262322940371452941600202004282408630274611351796481739416977951447188363603044708052412794388174264446803486546001167919275850221550474978652956526371072198570957147053579707231215520966218342385326111155880647172028959337072123365411445045592953303856649295830000 - 1) * (2268264933520993442744440351864291415819865539217307363603580088149262461860528707229327928318360240406290120454566823235674730981832908075745468008995555156903835783426376104688919077358439899133532680116531703836768625649442698167363059733212876593977360238548271577312349382370082030467213148291282 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_3173389601 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 3177922713299037152496171068703641822757130454748452374084876676824814492920383806997176770737868803789512973435070313600650860824202272046793613261532637297297988289187908001302692379946261799555254851746821927088000761074908066434949289364486683955278784485972411448536918725296397707830000 - 1) * (6120335320184365102149338524161762265360299923042517384890636153075291138243119784540423964702969605974898998599484336376408500735433990193068770012942250181517295286623477846517751359629733314185196244345035823021316660263013097928211948639184162072859206182956616266284692529897731001475124265853196 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_229668251 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 43910235077136843363883153626406958231097266176765284962111326121446816828799005806221042718779244584607168287938246117806306229811545781457916173695960111270887770356768589604832487063366055474216121284600897614794139861652879657518205325783588353127029489782220620749536706958410913003330000 - 1) * (143675368026760787465131165497244423020602635627151673921849342128645970937604150660442216874862444497296292823548303842567794597594840856764107906819319630503160127739690453891714269475686986910026661575662854677523950940730852884316715068016722479463518861969257350949548182736398526526546659246940 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_22624001 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 445756119404559295371495097694753174346401546468245817119823745481769736952700545498279981538999841754248059958689065735283264378003774806846403415442006235826730269112377071866229958698437475030707087196387649921861381948984127080602817239603284209837828584948567711948050415460897660355830000 - 1) * (2109114545626247652814106765946949167273515539795101997964382185540063306262155982304534277772669166676339524839335150636516588153551231739393501156215793531169420429564628947285910499973183602278735411916203081514205842987958884028262237889548770398379963338711604106085974179214231780999602603645734 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_3775501 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 2671112228857804276318295363116363500146381350104036480129315165749738646761750054907582278648135428608799166720771993408057449480538285974197288708800067731765977928526224198133879040642131503483164796258340651537330231689833704203941468385679659882663319051883440333794218183874872269610830000 - 1) * (8161395481646130698264530801262370081346973125797719302978559268734686581893745415403471273096456123837956731283515045376956188364585049393279146915402422828953215353982482314099977430903614386522209178571005661783515791981007350485864392926482184690713798014618849866404280576486328641561899110293840 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_2787601 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 3617729686266029070531973715657726307016736948257350974821973997571138771505546917960508623945218113656850411071541939425374832542828682883191618067780634503054842294549574342339042944748336700098827691422897820821502728358613316631643200670254437979701988822541310920637639514205140595367830000 - 1) * (5627771575427040966388880992186859969136543748225561924740935927106809567147223782307788996559246202297816367162048492561354316055725235565778315140233882173529528368209164880156012891463327900007767851772820653191159952462801843896585188197896059078619759514189891310168394713505325441184386597597700 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_2020001 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 4992466286484446741879830981143669488859739640574009535027314114004549507939666413062979573088485579387312116555111300382581151480232821287646806965621979653153726871981097032268131774104769321169738119653486007293977491632528320558101316698161011586952305342277048805263167962509802781675830000 - 1) * (1543417271180734384631039794121163155612160144396649201736587716167180877338210630419628107725932692944937586907476759059135805809950844402863139228579671851311458741647942218005654138525953451994172632766772016263248607246460287654211188430576245596293151581917111692526604195147759893832889192687255 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_q251_inv_1074001 :
    ((138 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) ^ 9389923185513671684704204615955845023576479848435094413100834671106734547349242779153494084845650943386411989144741375365678717777005588666926602226034579596620656251836532727882616917324479338038039230352822193107680371876002759825815076365480052222162962365682137040543169463936964796855830000 - 1) * (537469464221243921827469453273438099368429358498524870879992559977034268562386456526192611490902589452664031387761886270801530551879373240408896699437353164082433773755847556297631575335723123495469518885063372895968068446684243807902046385473613333811621410740927808560293667958058196003327585766608 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_q251 : Nat.Prime 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 := by
  refine prime_of_factor_list (N := 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) (e := 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830000) (F := 17647782706315068448707468800667342799473677501727714547332507076952519193828897603163776015190348109726277709463028508035112476125155389852568372090835701) [5519485418336288303251, 94291866932171243501, 47970133603445383501, 4710883168879506001, 1481124532001, 269089806001, 3173389601, 229668251, 22624001, 3775501, 2787601, 2020001, 1074001]
    (by norm_num) (by norm_num) (by norm_num) ⟨571447816362569833084467663994233452180195285594667759428889383186010436509373486234377547886829601326047594311254447475116566911401839133844830000, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨prime_5519485418336288303251,
    ⟨138, 1827124473897908631794938955259949665715861459855366563838644507491181504163121263485389238543079906618389516993381364896687667700429857454656249259538712452559319850984762485908317787674978353782340153032096482293587321893593703618347602068981649983689270725642080894820953330000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (9853941445173858618438542624034725335334452033421417908742787093303485023494556311885760117621607288361000503709119773964666844848712881023862669067968390626132721520175126071784050969310153925708825267722578087439817561898432326993585020379296456102027852426213506186105437622803916301391178131268544 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_5519485418336288303251⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_94291866932171243501,
    ⟨138, 106952881720110069239626940674256448350530830477117032082834129249720243223878492463800094321057585260923909180561464515912157188740958963754432051468596999701519142399047052238884268224092136624529248868134041721751856960395240212216948180532668895663151249112843465775931170830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (3662104952806120397890627714375448233531758454815652090048548715089734708415771414040777622435923054463309201867121405247086960274137792235167088085730985190513710087870163526596312925759990517001391478553705933897969312298551744191857834184965127285517103954610029934130033077790225279389901114453924 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_94291866932171243501⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_47970133603445383501,
    ⟨138, 210230535827412081326741301658788143136122312856838022667708385103903849354117487819516222937294139588094849013149891520650706302932457018500937474738002038686322627071742578857497712437236032316484868986319471294910675961942088312792454737737521972962883377698862493657294970830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (2530046359588440047151827037014433322817134051512151605189430774653941027420654954749074701212830461285779838358910044560619404734360674773864080499746077494962936787856638336277937366209564420421744140524930848129817783640559950485381427610323024851385993018745366930837699298641025886246633333012178 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_47970133603445383501⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_4710883168879506001,
    ⟨138, 2140742304497344986935582660827321532194063960572826900737751618311885109147939210989042143821267920715124738804750795857941008547770615972981668688596000656906165623842483122733492053912486744232996557101687131892923400844334889601695215629095919800971891153072102033975698295830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (9379536708620409274261869214737440018188181437292249690298929864212416308391285587592998644470933965866489346438804338454516192028377724469219005569805566849875947061219773101989710811462992507601899195022793206201042969735289983792882924734130958997161096018537176289446789252078569690781695503016638 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_4710883168879506001⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_1481124532001,
    ⟨138, 6808871687203989968992557657381507035566933291915505793183900914423663134406317720027626605335496753653537058556928854396665532859343061438812556685088078714413659685716605446511463120088876274457726215801888873179530820303784765908786819733597630227436976996528164916441932502216715830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (5868629061204863409031333379723354244772615229074055351992217887863326898936196619358882259042717377152672132969733008604896644974110116132187196265181104283976542435179728924543463786216192860167994599367207757251196944730144116588489979845710485500898320902571930655170872435203242973689855881718866 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_1481124532001⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_269089806001,
    ⟨138, 37477402213918841283902377262322940371452941600202004282408630274611351796481739416977951447188363603044708052412794388174264446803486546001167919275850221550474978652956526371072198570957147053579707231215520966218342385326111155880647172028959337072123365411445045592953303856649295830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (2268264933520993442744440351864291415819865539217307363603580088149262461860528707229327928318360240406290120454566823235674730981832908075745468008995555156903835783426376104688919077358439899133532680116531703836768625649442698167363059733212876593977360238548271577312349382370082030467213148291282 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_269089806001⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_3173389601,
    ⟨138, 3177922713299037152496171068703641822757130454748452374084876676824814492920383806997176770737868803789512973435070313600650860824202272046793613261532637297297988289187908001302692379946261799555254851746821927088000761074908066434949289364486683955278784485972411448536918725296397707830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (6120335320184365102149338524161762265360299923042517384890636153075291138243119784540423964702969605974898998599484336376408500735433990193068770012942250181517295286623477846517751359629733314185196244345035823021316660263013097928211948639184162072859206182956616266284692529897731001475124265853196 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_3173389601⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_229668251,
    ⟨138, 43910235077136843363883153626406958231097266176765284962111326121446816828799005806221042718779244584607168287938246117806306229811545781457916173695960111270887770356768589604832487063366055474216121284600897614794139861652879657518205325783588353127029489782220620749536706958410913003330000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (143675368026760787465131165497244423020602635627151673921849342128645970937604150660442216874862444497296292823548303842567794597594840856764107906819319630503160127739690453891714269475686986910026661575662854677523950940730852884316715068016722479463518861969257350949548182736398526526546659246940 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_229668251⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_22624001,
    ⟨138, 445756119404559295371495097694753174346401546468245817119823745481769736952700545498279981538999841754248059958689065735283264378003774806846403415442006235826730269112377071866229958698437475030707087196387649921861381948984127080602817239603284209837828584948567711948050415460897660355830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (2109114545626247652814106765946949167273515539795101997964382185540063306262155982304534277772669166676339524839335150636516588153551231739393501156215793531169420429564628947285910499973183602278735411916203081514205842987958884028262237889548770398379963338711604106085974179214231780999602603645734 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_22624001⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_3775501,
    ⟨138, 2671112228857804276318295363116363500146381350104036480129315165749738646761750054907582278648135428608799166720771993408057449480538285974197288708800067731765977928526224198133879040642131503483164796258340651537330231689833704203941468385679659882663319051883440333794218183874872269610830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (8161395481646130698264530801262370081346973125797719302978559268734686581893745415403471273096456123837956731283515045376956188364585049393279146915402422828953215353982482314099977430903614386522209178571005661783515791981007350485864392926482184690713798014618849866404280576486328641561899110293840 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_3775501⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_2787601,
    ⟨138, 3617729686266029070531973715657726307016736948257350974821973997571138771505546917960508623945218113656850411071541939425374832542828682883191618067780634503054842294549574342339042944748336700098827691422897820821502728358613316631643200670254437979701988822541310920637639514205140595367830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (5627771575427040966388880992186859969136543748225561924740935927106809567147223782307788996559246202297816367162048492561354316055725235565778315140233882173529528368209164880156012891463327900007767851772820653191159952462801843896585188197896059078619759514189891310168394713505325441184386597597700 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_2787601⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_2020001,
    ⟨138, 4992466286484446741879830981143669488859739640574009535027314114004549507939666413062979573088485579387312116555111300382581151480232821287646806965621979653153726871981097032268131774104769321169738119653486007293977491632528320558101316698161011586952305342277048805263167962509802781675830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (1543417271180734384631039794121163155612160144396649201736587716167180877338210630419628107725932692944937586907476759059135805809950844402863139228579671851311458741647942218005654138525953451994172632766772016263248607246460287654211188430576245596293151581917111692526604195147759893832889192687255 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_2020001⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨prime_1074001,
    ⟨138, 9389923185513671684704204615955845023576479848435094413100834671106734547349242779153494084845650943386411989144741375365678717777005588666926602226034579596620656251836532727882616917324479338038039230352822193107680371876002759825815076365480052222162962365682137040543169463936964796855830000, by norm_num, prime_q251_pow_138,
      IsUnit.of_mul_eq_one (537469464221243921827469453273438099368429358498524870879992559977034268562386456526192611490902589452664031387761886270801530551879373240408896699437353164082433773755847556297631575335723123495469518885063372895968068446684243807902046385473613333811621410740927808560293667958058196003327585766608 : ZMod 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) prime_q251_inv_1074001⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_348975667_pow_2 : (2 : ZMod 348975667) ^ 348975666 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_348975667_inv_2621 :
    ((2 : ZMod 348975667) ^ 133146 - 1) * (67951120 : ZMod 348975667) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_348975667_inv_569 :
    ((2 : ZMod 348975667) ^ 613314 - 1) * (256992718 : ZMod 348975667) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_348975667 : Nat.Prime 348975667 := by
  refine prime_of_factor_list (N := 348975667) (e := 348975666) (F := 1491349) [2621, 569]
    (by norm_num) (by norm_num) (by norm_num) ⟨234, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 133146, by norm_num, prime_348975667_pow_2,
      IsUnit.of_mul_eq_one (67951120 : ZMod 348975667) prime_348975667_inv_2621⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 613314, by norm_num, prime_348975667_pow_2,
      IsUnit.of_mul_eq_one (256992718 : ZMod 348975667) prime_348975667_inv_569⟩⟩, ?_⟩
  exact List.forall_mem_nil _


end Erdos1052Binary764

namespace Erdos1052Binary764

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_15790321_pow_2 : (2 : ZMod 15790321) ^ 15790320 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_15790321_pow_3 : (3 : ZMod 15790321) ^ 15790320 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_15790321_inv_241 :
    ((3 : ZMod 15790321) ^ 65520 - 1) * (5091150 : ZMod 15790321) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_15790321_inv_13 :
    ((3 : ZMod 15790321) ^ 1214640 - 1) * (13584161 : ZMod 15790321) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_15790321_inv_7 :
    ((2 : ZMod 15790321) ^ 2255760 - 1) * (11146108 : ZMod 15790321) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_15790321 : Nat.Prime 15790321 := by
  refine prime_of_factor_list (N := 15790321) (e := 15790320) (F := 21931) [241, 13, 7]
    (by norm_num) (by norm_num) (by norm_num) ⟨720, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 65520, by norm_num, prime_15790321_pow_3,
      IsUnit.of_mul_eq_one (5091150 : ZMod 15790321) prime_15790321_inv_241⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 1214640, by norm_num, prime_15790321_pow_3,
      IsUnit.of_mul_eq_one (13584161 : ZMod 15790321) prime_15790321_inv_13⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 2255760, by norm_num, prime_15790321_pow_2,
      IsUnit.of_mul_eq_one (11146108 : ZMod 15790321) prime_15790321_inv_7⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2931542417_pow_3 : (3 : ZMod 2931542417) ^ 2931542416 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2931542417_inv_8707 :
    ((3 : ZMod 2931542417) ^ 336688 - 1) * (1614032468 : ZMod 2931542417) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2931542417_inv_1913 :
    ((3 : ZMod 2931542417) ^ 1532432 - 1) * (2576703234 : ZMod 2931542417) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_2931542417 : Nat.Prime 2931542417 := by
  refine prime_of_factor_list (N := 2931542417) (e := 2931542416) (F := 16656491) [8707, 1913]
    (by norm_num) (by norm_num) (by norm_num) ⟨176, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 336688, by norm_num, prime_2931542417_pow_3,
      IsUnit.of_mul_eq_one (1614032468 : ZMod 2931542417) prime_2931542417_inv_8707⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 1532432, by norm_num, prime_2931542417_pow_3,
      IsUnit.of_mul_eq_one (2576703234 : ZMod 2931542417) prime_2931542417_inv_1913⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_858001_pow_2 : (2 : ZMod 858001) ^ 858000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_858001_pow_3 : (3 : ZMod 858001) ^ 858000 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_858001_inv_13 :
    ((2 : ZMod 858001) ^ 66000 - 1) * (444393 : ZMod 858001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_858001_inv_11 :
    ((3 : ZMod 858001) ^ 78000 - 1) * (339622 : ZMod 858001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_858001_inv_5 :
    ((3 : ZMod 858001) ^ 171600 - 1) * (847141 : ZMod 858001) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_858001 : Nat.Prime 858001 := by
  refine prime_of_factor_list (N := 858001) (e := 858000) (F := 17875) [13, 11, 5, 5, 5]
    (by norm_num) (by norm_num) (by norm_num) ⟨48, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 66000, by norm_num, prime_858001_pow_2,
      IsUnit.of_mul_eq_one (444393 : ZMod 858001) prime_858001_inv_13⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 78000, by norm_num, prime_858001_pow_3,
      IsUnit.of_mul_eq_one (339622 : ZMod 858001) prime_858001_inv_11⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 171600, by norm_num, prime_858001_pow_3,
      IsUnit.of_mul_eq_one (847141 : ZMod 858001) prime_858001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 171600, by norm_num, prime_858001_pow_3,
      IsUnit.of_mul_eq_one (847141 : ZMod 858001) prime_858001_inv_5⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 171600, by norm_num, prime_858001_pow_3,
      IsUnit.of_mul_eq_one (847141 : ZMod 858001) prime_858001_inv_5⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_354689_pow_2 : (2 : ZMod 354689) ^ 354688 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_354689_pow_3 : (3 : ZMod 354689) ^ 354688 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_354689_inv_163 :
    ((3 : ZMod 354689) ^ 2176 - 1) * (184358 : ZMod 354689) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_354689_inv_17 :
    ((2 : ZMod 354689) ^ 20864 - 1) * (216258 : ZMod 354689) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_354689 : Nat.Prime 354689 := by
  refine prime_of_factor_list (N := 354689) (e := 354688) (F := 2771) [163, 17]
    (by norm_num) (by norm_num) (by norm_num) ⟨128, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 2176, by norm_num, prime_354689_pow_3,
      IsUnit.of_mul_eq_one (184358 : ZMod 354689) prime_354689_inv_163⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 20864, by norm_num, prime_354689_pow_2,
      IsUnit.of_mul_eq_one (216258 : ZMod 354689) prime_354689_inv_17⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_291280009243618888211558641_pow_3 : (3 : ZMod 291280009243618888211558641) ^ 291280009243618888211558640 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_291280009243618888211558641_inv_2931542417 :
    ((3 : ZMod 291280009243618888211558641) ^ 99360666778855920 - 1) * (175214816293373355867184743 : ZMod 291280009243618888211558641) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_291280009243618888211558641_inv_2113 :
    ((3 : ZMod 291280009243618888211558641) ^ 137851400493903875159280 - 1) * (220314283314123397816981427 : ZMod 291280009243618888211558641) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_291280009243618888211558641_inv_683 :
    ((3 : ZMod 291280009243618888211558641) ^ 426471463021403935888080 - 1) * (40242798931797959460759495 : ZMod 291280009243618888211558641) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  refine prime_of_factor_list (N := 291280009243618888211558641) (e := 291280009243618888211558640) (F := 4230740453823643) [2931542417, 2113, 683]
    (by norm_num) (by norm_num) (by norm_num) ⟨68848470480, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨prime_2931542417,
    ⟨3, 99360666778855920, by norm_num, prime_291280009243618888211558641_pow_3,
      IsUnit.of_mul_eq_one (175214816293373355867184743 : ZMod 291280009243618888211558641) prime_291280009243618888211558641_inv_2931542417⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 137851400493903875159280, by norm_num, prime_291280009243618888211558641_pow_3,
      IsUnit.of_mul_eq_one (220314283314123397816981427 : ZMod 291280009243618888211558641) prime_291280009243618888211558641_inv_2113⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 426471463021403935888080, by norm_num, prime_291280009243618888211558641_pow_3,
      IsUnit.of_mul_eq_one (40242798931797959460759495 : ZMod 291280009243618888211558641) prime_291280009243618888211558641_inv_683⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1016581_pow_2 : (2 : ZMod 1016581) ^ 1016580 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1016581_inv_16943 :
    ((2 : ZMod 1016581) ^ 60 - 1) * (1011985 : ZMod 1016581) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1016581 : Nat.Prime 1016581 :=
  prime_of_one_factor (N := 1016581) (p := 16943) (e := 1016580) (r := 60)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
    prime_1016581_pow_2 (IsUnit.of_mul_eq_one (1011985 : ZMod 1016581) prime_1016581_inv_16943)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_97591777_pow_2 : (2 : ZMod 97591777) ^ 97591776 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_97591777_inv_1016581 :
    ((2 : ZMod 97591777) ^ 96 - 1) * (7091444 : ZMod 97591777) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_97591777 : Nat.Prime 97591777 :=
  prime_of_one_factor (N := 97591777) (p := 1016581) (e := 97591776) (r := 96)
    (by norm_num) (by norm_num) prime_1016581 (by norm_num) (by norm_num) 2
    prime_97591777_pow_2 (IsUnit.of_mul_eq_one (7091444 : ZMod 97591777) prime_97591777_inv_1016581)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_48795889_pow_2 : (2 : ZMod 48795889) ^ 48795888 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_48795889_inv_1016581 :
    ((2 : ZMod 48795889) ^ 48 - 1) * (32910956 : ZMod 48795889) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_48795889 : Nat.Prime 48795889 :=
  prime_of_one_factor (N := 48795889) (p := 1016581) (e := 48795888) (r := 48)
    (by norm_num) (by norm_num) prime_1016581 (by norm_num) (by norm_num) 2
    prime_48795889_pow_2 (IsUnit.of_mul_eq_one (32910956 : ZMod 48795889) prime_48795889_inv_1016581)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_290657_pow_2 : (2 : ZMod 290657) ^ 290656 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_290657_pow_3 : (3 : ZMod 290657) ^ 290656 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_290657_inv_293 :
    ((3 : ZMod 290657) ^ 992 - 1) * (1593 : ZMod 290657) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_290657_inv_31 :
    ((2 : ZMod 290657) ^ 9376 - 1) * (55550 : ZMod 290657) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_290657 : Nat.Prime 290657 := by
  refine prime_of_factor_list (N := 290657) (e := 290656) (F := 9083) [293, 31]
    (by norm_num) (by norm_num) (by norm_num) ⟨32, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 992, by norm_num, prime_290657_pow_3,
      IsUnit.of_mul_eq_one (1593 : ZMod 290657) prime_290657_inv_293⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 9376, by norm_num, prime_290657_pow_2,
      IsUnit.of_mul_eq_one (55550 : ZMod 290657) prime_290657_inv_31⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4851793_pow_2 : (2 : ZMod 4851793) ^ 4851792 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4851793_pow_3 : (3 : ZMod 4851793) ^ 4851792 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4851793_inv_1021 :
    ((2 : ZMod 4851793) ^ 4752 - 1) * (151893 : ZMod 4851793) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4851793_inv_11 :
    ((3 : ZMod 4851793) ^ 441072 - 1) * (2740971 : ZMod 4851793) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_4851793 : Nat.Prime 4851793 := by
  refine prime_of_factor_list (N := 4851793) (e := 4851792) (F := 11231) [1021, 11]
    (by norm_num) (by norm_num) (by norm_num) ⟨432, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 4752, by norm_num, prime_4851793_pow_2,
      IsUnit.of_mul_eq_one (151893 : ZMod 4851793) prime_4851793_inv_1021⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 441072, by norm_num, prime_4851793_pow_3,
      IsUnit.of_mul_eq_one (2740971 : ZMod 4851793) prime_4851793_inv_11⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2425897_pow_2 : (2 : ZMod 2425897) ^ 2425896 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2425897_inv_1021 :
    ((2 : ZMod 2425897) ^ 2376 - 1) * (427734 : ZMod 2425897) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2425897_inv_11 :
    ((2 : ZMod 2425897) ^ 220536 - 1) * (763602 : ZMod 2425897) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_2425897 : Nat.Prime 2425897 := by
  refine prime_of_factor_list (N := 2425897) (e := 2425896) (F := 11231) [1021, 11]
    (by norm_num) (by norm_num) (by norm_num) ⟨216, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 2376, by norm_num, prime_2425897_pow_2,
      IsUnit.of_mul_eq_one (427734 : ZMod 2425897) prime_2425897_inv_1021⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 220536, by norm_num, prime_2425897_pow_2,
      IsUnit.of_mul_eq_one (763602 : ZMod 2425897) prime_2425897_inv_11⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_23967089_pow_2 : (2 : ZMod 23967089) ^ 23967088 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_23967089_pow_3 : (3 : ZMod 23967089) ^ 23967088 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_23967089_inv_1373 :
    ((3 : ZMod 23967089) ^ 17456 - 1) * (23647361 : ZMod 23967089) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_23967089_inv_1091 :
    ((2 : ZMod 23967089) ^ 21968 - 1) * (21855878 : ZMod 23967089) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_23967089 : Nat.Prime 23967089 := by
  refine prime_of_factor_list (N := 23967089) (e := 23967088) (F := 1497943) [1373, 1091]
    (by norm_num) (by norm_num) (by norm_num) ⟨16, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 17456, by norm_num, prime_23967089_pow_3,
      IsUnit.of_mul_eq_one (23647361 : ZMod 23967089) prime_23967089_inv_1373⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 21968, by norm_num, prime_23967089_pow_2,
      IsUnit.of_mul_eq_one (21855878 : ZMod 23967089) prime_23967089_inv_1091⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_247073_pow_2 : (2 : ZMod 247073) ^ 247072 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_247073_inv_1103 :
    ((2 : ZMod 247073) ^ 224 - 1) * (10973 : ZMod 247073) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_247073 : Nat.Prime 247073 :=
  prime_of_one_factor (N := 247073) (p := 1103) (e := 247072) (r := 224)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
    prime_247073_pow_2 (IsUnit.of_mul_eq_one (10973 : ZMod 247073) prime_247073_inv_1103)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1224337_pow_2 : (2 : ZMod 1224337) ^ 1224336 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1224337_inv_1109 :
    ((2 : ZMod 1224337) ^ 1104 - 1) * (657992 : ZMod 1224337) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1224337 : Nat.Prime 1224337 :=
  prime_of_one_factor (N := 1224337) (p := 1109) (e := 1224336) (r := 1104)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
    prime_1224337_pow_2 (IsUnit.of_mul_eq_one (657992 : ZMod 1224337) prime_1224337_inv_1109)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_612169_pow_2 : (2 : ZMod 612169) ^ 612168 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_612169_inv_1109 :
    ((2 : ZMod 612169) ^ 552 - 1) * (360063 : ZMod 612169) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_612169 : Nat.Prime 612169 :=
  prime_of_one_factor (N := 612169) (p := 1109) (e := 612168) (r := 552)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
    prime_612169_pow_2 (IsUnit.of_mul_eq_one (360063 : ZMod 612169) prime_612169_inv_1109)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_215617_pow_2 : (2 : ZMod 215617) ^ 215616 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_215617_inv_1123 :
    ((2 : ZMod 215617) ^ 192 - 1) * (170902 : ZMod 215617) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_215617 : Nat.Prime 215617 :=
  prime_of_one_factor (N := 215617) (p := 1123) (e := 215616) (r := 192)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
    prime_215617_pow_2 (IsUnit.of_mul_eq_one (170902 : ZMod 215617) prime_215617_inv_1123)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1571569_pow_2 : (2 : ZMod 1571569) ^ 1571568 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1571569_pow_3 : (3 : ZMod 1571569) ^ 1571568 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1571569_inv_1129 :
    ((2 : ZMod 1571569) ^ 1392 - 1) * (250355 : ZMod 1571569) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1571569_inv_29 :
    ((3 : ZMod 1571569) ^ 54192 - 1) * (63310 : ZMod 1571569) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1571569 : Nat.Prime 1571569 := by
  refine prime_of_factor_list (N := 1571569) (e := 1571568) (F := 32741) [1129, 29]
    (by norm_num) (by norm_num) (by norm_num) ⟨48, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 1392, by norm_num, prime_1571569_pow_2,
      IsUnit.of_mul_eq_one (250355 : ZMod 1571569) prime_1571569_inv_1129⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 54192, by norm_num, prime_1571569_pow_3,
      IsUnit.of_mul_eq_one (63310 : ZMod 1571569) prime_1571569_inv_29⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2044561_pow_2 : (2 : ZMod 2044561) ^ 2044560 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2044561_pow_5 : (5 : ZMod 2044561) ^ 2044560 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2044561_inv_1217 :
    ((2 : ZMod 2044561) ^ 1680 - 1) * (342599 : ZMod 2044561) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_2044561_inv_7 :
    ((5 : ZMod 2044561) ^ 292080 - 1) * (601576 : ZMod 2044561) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_2044561 : Nat.Prime 2044561 := by
  refine prime_of_factor_list (N := 2044561) (e := 2044560) (F := 8519) [1217, 7]
    (by norm_num) (by norm_num) (by norm_num) ⟨240, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 1680, by norm_num, prime_2044561_pow_2,
      IsUnit.of_mul_eq_one (342599 : ZMod 2044561) prime_2044561_inv_1217⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨5, 292080, by norm_num, prime_2044561_pow_5,
      IsUnit.of_mul_eq_one (601576 : ZMod 2044561) prime_2044561_inv_7⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1099121_pow_2 : (2 : ZMod 1099121) ^ 1099120 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1099121_inv_1249 :
    ((2 : ZMod 1099121) ^ 880 - 1) * (1068639 : ZMod 1099121) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1099121 : Nat.Prime 1099121 :=
  prime_of_one_factor (N := 1099121) (p := 1249) (e := 1099120) (r := 880)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
    prime_1099121_pow_2 (IsUnit.of_mul_eq_one (1068639 : ZMod 1099121) prime_1099121_inv_1249)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4903681_pow_2 : (2 : ZMod 4903681) ^ 4903680 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4903681_pow_3 : (3 : ZMod 4903681) ^ 4903680 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4903681_inv_1277 :
    ((2 : ZMod 4903681) ^ 3840 - 1) * (4877172 : ZMod 4903681) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_4903681_inv_5 :
    ((3 : ZMod 4903681) ^ 980736 - 1) * (1088835 : ZMod 4903681) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_4903681 : Nat.Prime 4903681 := by
  refine prime_of_factor_list (N := 4903681) (e := 4903680) (F := 6385) [1277, 5]
    (by norm_num) (by norm_num) (by norm_num) ⟨768, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 3840, by norm_num, prime_4903681_pow_2,
      IsUnit.of_mul_eq_one (4877172 : ZMod 4903681) prime_4903681_inv_1277⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 980736, by norm_num, prime_4903681_pow_3,
      IsUnit.of_mul_eq_one (1088835 : ZMod 4903681) prime_4903681_inv_5⟩⟩, ?_⟩
  exact List.forall_mem_nil _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1800833_pow_2 : (2 : ZMod 1800833) ^ 1800832 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1800833_pow_3 : (3 : ZMod 1800833) ^ 1800832 = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1800833_inv_1279 :
    ((2 : ZMod 1800833) ^ 1408 - 1) * (1178050 : ZMod 1800833) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem prime_1800833_inv_11 :
    ((3 : ZMod 1800833) ^ 163712 - 1) * (894957 : ZMod 1800833) = 1 :=
  by reduce_mod_char

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem prime_1800833 : Nat.Prime 1800833 := by
  refine prime_of_factor_list (N := 1800833) (e := 1800832) (F := 14069) [1279, 11]
    (by norm_num) (by norm_num) (by norm_num) ⟨128, by norm_num⟩
    (by norm_num) ?_
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨2, 1408, by norm_num, prime_1800833_pow_2,
      IsUnit.of_mul_eq_one (1178050 : ZMod 1800833) prime_1800833_inv_1279⟩⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨(by norm_num),
    ⟨3, 163712, by norm_num, prime_1800833_pow_3,
      IsUnit.of_mul_eq_one (894957 : ZMod 1800833) prime_1800833_inv_11⟩⟩, ?_⟩
  exact List.forall_mem_nil _


end Erdos1052Binary764

/- Exact prime-period certificates for the binary exponent. -/

namespace Erdos1052Binary764


theorem exclude_index_5 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 5 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 20) = 20 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_61681 : (2 ∈ n.primeFactors ∧ 61681 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 20) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_61681_30841 : (61681 ∈ n.primeFactors ∧ 30841 ∣ 1 + 61681 ^ n.factorization 61681) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_61681 (by norm_num)
  have h_30841_7 : (30841 ∈ n.primeFactors ∧ 7 ∣ 1 + 30841 ^ n.factorization 30841) := successor_supply hn hrep (by norm_num) (by norm_num) h_61681_30841 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_30841_7

theorem exclude_index_7 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 7 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 28) = 28 := residue_of_dvd_index ha hd
  have h_2_15790321 : (2 ∈ n.primeFactors ∧ 15790321 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 28) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_15790321_5801 : (15790321 ∈ n.primeFactors ∧ 5801 ∣ 1 + 15790321 ^ n.factorization 15790321) := successor_supply hn hrep prime_15790321 (by norm_num) h_2_15790321 (by norm_num)
  have h_5801_967 : (5801 ∈ n.primeFactors ∧ 967 ∣ 1 + 5801 ^ n.factorization 5801) := successor_supply hn hrep (by norm_num) (by norm_num) h_15790321_5801 (by norm_num)
  have hsquare_967 : (967 ∈ n.primeFactors ∧ (11 ^ 2) ∣ 1 + 967 ^ n.factorization 967) := successor_supply hn hrep (by norm_num) (by norm_num) h_5801_967 (by norm_num)
  exact square_supply_conflict hn hrep (by norm_num) (by norm_num) hsquare_967

theorem exclude_index_11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 11 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 44) = 44 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_2931542417 : (2 ∈ n.primeFactors ∧ 2931542417 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 44) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_2931542417_7 : (2931542417 ∈ n.primeFactors ∧ 7 ∣ 1 + 2931542417 ^ n.factorization 2931542417) := successor_supply hn hrep prime_2931542417 (by norm_num) h_2_2931542417 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_2931542417_7

theorem exclude_index_13 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 13 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 52) = 52 := residue_of_dvd_index ha hd
  have h_2_17 : (2 ∈ n.primeFactors ∧ 17 ∣ 1 + 2 ^ n.factorization 2) := root_17 hn ha
  have h_2_858001 : (2 ∈ n.primeFactors ∧ 858001 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 52) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_858001_67 : (858001 ∈ n.primeFactors ∧ 67 ∣ 1 + 858001 ^ n.factorization 858001) := successor_supply hn hrep prime_858001 (by norm_num) h_2_858001 (by norm_num)
  have h_67_17 : (67 ∈ n.primeFactors ∧ 17 ∣ 1 + 67 ^ n.factorization 67) := successor_supply hn hrep (by norm_num) (by norm_num) h_858001_67 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_2_17 h_67_17

theorem exclude_index_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 17 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 68) = 68 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_354689 : (2 ∈ n.primeFactors ∧ 354689 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 68) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_354689_7 : (354689 ∈ n.primeFactors ∧ 7 ∣ 1 + 354689 ^ n.factorization 354689) := successor_supply hn hrep prime_354689 (by norm_num) h_2_354689 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_354689_7

theorem exclude_index_19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 19 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 76) = 76 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_1217 : (2 ∈ n.primeFactors ∧ 1217 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 76) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_1217_7 : (1217 ∈ n.primeFactors ∧ 7 ∣ 1 + 1217 ^ n.factorization 1217) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_1217 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_1217_7

theorem exclude_index_23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 23 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 92) = 92 := residue_of_dvd_index ha hd
  have h_2_291280009243618888211558641 : (2 ∈ n.primeFactors ∧ 291280009243618888211558641 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 92) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_291280009243618888211558641_11 : (291280009243618888211558641 ∈ n.primeFactors ∧ 11 ∣ 1 + 291280009243618888211558641 ^ n.factorization 291280009243618888211558641) := successor_supply hn hrep prime_291280009243618888211558641 (by norm_num) h_2_291280009243618888211558641 (by norm_num)
  have h_291280009243618888211558641_97591777 : (291280009243618888211558641 ∈ n.primeFactors ∧ 97591777 ∣ 1 + 291280009243618888211558641 ^ n.factorization 291280009243618888211558641) := successor_supply hn hrep prime_291280009243618888211558641 (by norm_num) h_2_291280009243618888211558641 (by norm_num)
  have h_97591777_48795889 : (97591777 ∈ n.primeFactors ∧ 48795889 ∣ 1 + 97591777 ^ n.factorization 97591777) := successor_supply hn hrep prime_97591777 (by norm_num) h_291280009243618888211558641_97591777 (by norm_num)
  have h_48795889_11 : (48795889 ∈ n.primeFactors ∧ 11 ∣ 1 + 48795889 ^ n.factorization 48795889) := successor_supply hn hrep prime_48795889 (by norm_num) h_97591777_48795889 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_291280009243618888211558641_11 h_48795889_11

theorem exclude_index_29 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 29 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 116) = 116 := residue_of_dvd_index ha hd
  have h_2_59393 : (2 ∈ n.primeFactors ∧ 59393 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 116) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_59393_19 : (59393 ∈ n.primeFactors ∧ 19 ∣ 1 + 59393 ^ n.factorization 59393) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_59393 (by norm_num)
  have h_19_5 : (19 ∈ n.primeFactors ∧ 5 ∣ 1 + 19 ^ n.factorization 19) := successor_supply hn hrep (by norm_num) (by norm_num) h_59393_19 (by norm_num)
  have h_59393_521 : (59393 ∈ n.primeFactors ∧ 521 ∣ 1 + 59393 ^ n.factorization 59393) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_59393 (by norm_num)
  have h_521_29 : (521 ∈ n.primeFactors ∧ 29 ∣ 1 + 521 ^ n.factorization 521) := successor_supply hn hrep (by norm_num) (by norm_num) h_59393_521 (by norm_num)
  have h_29_5 : (29 ∈ n.primeFactors ∧ 5 ∣ 1 + 29 ^ n.factorization 29) := successor_supply hn hrep (by norm_num) (by norm_num) h_521_29 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_19_5 h_29_5

theorem exclude_index_31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 31 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 124) = 124 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_290657 : (2 ∈ n.primeFactors ∧ 290657 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 124) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_290657_251 : (290657 ∈ n.primeFactors ∧ 251 ∣ 1 + 290657 ^ n.factorization 290657) := successor_supply hn hrep prime_290657 (by norm_num) h_2_290657 (by norm_num)
  have h_251_7 : (251 ∈ n.primeFactors ∧ 7 ∣ 1 + 251 ^ n.factorization 251) := successor_supply hn hrep (by norm_num) (by norm_num) h_290657_251 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_251_7

theorem exclude_index_251 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 251 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 1004) = 1004 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_q251 : (2 ∈ n.primeFactors ∧ 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 1004) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_q251_348975667 : (10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 ∈ n.primeFactors ∧ 348975667 ∣ 1 + 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 ^ n.factorization 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001) := successor_supply hn hrep prime_q251 (by norm_num) h_2_q251 ⟨28898252356273507467911797018619047474064038206134125204679985718326040223852152115962949934323970957115327650490431993025216593600555477221475839223378759302866183604510992986449850246502740070791790109074170458480252226511823931998345368393842604409020998428824496991878819297271417289928006, by norm_num⟩
  have h_348975667_23197 : (348975667 ∈ n.primeFactors ∧ 23197 ∣ 1 + 348975667 ^ n.factorization 348975667) := successor_supply hn hrep prime_348975667 (by norm_num) h_q251_348975667 (by norm_num)
  have h_23197_7 : (23197 ∈ n.primeFactors ∧ 7 ∣ 1 + 23197 ^ n.factorization 23197) := successor_supply hn hrep (by norm_num) (by norm_num) h_348975667_23197 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_23197_7

theorem exclude_index_1021 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1021 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4084) = 4084 := residue_of_dvd_index ha hd
  have h_2_4851793 : (2 ∈ n.primeFactors ∧ 4851793 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4084) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_4851793_2425897 : (4851793 ∈ n.primeFactors ∧ 2425897 ∣ 1 + 4851793 ^ n.factorization 4851793) := successor_supply hn hrep prime_4851793 (by norm_num) h_2_4851793 (by norm_num)
  have h_2425897_1289 : (2425897 ∈ n.primeFactors ∧ 1289 ∣ 1 + 2425897 ^ n.factorization 2425897) := successor_supply hn hrep prime_2425897 (by norm_num) h_4851793_2425897 (by norm_num)
  have h_1289_5 : (1289 ∈ n.primeFactors ∧ 5 ∣ 1 + 1289 ^ n.factorization 1289) := successor_supply hn hrep (by norm_num) (by norm_num) h_2425897_1289 (by norm_num)
  have h_2425897_941 : (2425897 ∈ n.primeFactors ∧ 941 ∣ 1 + 2425897 ^ n.factorization 2425897) := successor_supply hn hrep prime_2425897 (by norm_num) h_4851793_2425897 (by norm_num)
  have h_941_157 : (941 ∈ n.primeFactors ∧ 157 ∣ 1 + 941 ^ n.factorization 941) := successor_supply hn hrep (by norm_num) (by norm_num) h_2425897_941 (by norm_num)
  have h_157_79 : (157 ∈ n.primeFactors ∧ 79 ∣ 1 + 157 ^ n.factorization 157) := successor_supply hn hrep (by norm_num) (by norm_num) h_941_157 (by norm_num)
  have h_79_5 : (79 ∈ n.primeFactors ∧ 5 ∣ 1 + 79 ^ n.factorization 79) := successor_supply hn hrep (by norm_num) (by norm_num) h_157_79 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_1289_5 h_79_5

theorem exclude_index_1033 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1033 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4132) = 4132 := residue_of_dvd_index ha hd
  have h_2_16529 : (2 ∈ n.primeFactors ∧ 16529 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4132) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_16529_5 : (16529 ∈ n.primeFactors ∧ 5 ∣ 1 + 16529 ^ n.factorization 16529) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_16529 (by norm_num)
  have h_16529_19 : (16529 ∈ n.primeFactors ∧ 19 ∣ 1 + 16529 ^ n.factorization 16529) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_16529 (by norm_num)
  have h_19_5 : (19 ∈ n.primeFactors ∧ 5 ∣ 1 + 19 ^ n.factorization 19) := successor_supply hn hrep (by norm_num) (by norm_num) h_16529_19 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_16529_5 h_19_5

theorem exclude_index_1087 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 1087 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4348) = 4348 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_17393 : (2 ∈ n.primeFactors ∧ 17393 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4348) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_17393_13 : (17393 ∈ n.primeFactors ∧ 13 ∣ 1 + 17393 ^ n.factorization 17393) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_17393 (by norm_num)
  have h_13_7 : (13 ∈ n.primeFactors ∧ 7 ∣ 1 + 13 ^ n.factorization 13) := successor_supply hn hrep (by norm_num) (by norm_num) h_17393_13 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_13_7

theorem exclude_index_1091 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 1091 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4364) = 4364 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_23967089 : (2 ∈ n.primeFactors ∧ 23967089 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4364) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_23967089_7 : (23967089 ∈ n.primeFactors ∧ 7 ∣ 1 + 23967089 ^ n.factorization 23967089) := successor_supply hn hrep prime_23967089 (by norm_num) h_2_23967089 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_23967089_7

theorem exclude_index_1103 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1103 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4412) = 4412 := residue_of_dvd_index ha hd
  have h_2_247073 : (2 ∈ n.primeFactors ∧ 247073 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4412) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_247073_41179 : (247073 ∈ n.primeFactors ∧ 41179 ∣ 1 + 247073 ^ n.factorization 247073) := successor_supply hn hrep prime_247073 (by norm_num) h_2_247073 (by norm_num)
  have h_41179_5 : (41179 ∈ n.primeFactors ∧ 5 ∣ 1 + 41179 ^ n.factorization 41179) := successor_supply hn hrep (by norm_num) (by norm_num) h_247073_41179 (by norm_num)
  have h_41179_29 : (41179 ∈ n.primeFactors ∧ 29 ∣ 1 + 41179 ^ n.factorization 41179) := successor_supply hn hrep (by norm_num) (by norm_num) h_247073_41179 (by norm_num)
  have h_29_5 : (29 ∈ n.primeFactors ∧ 5 ∣ 1 + 29 ^ n.factorization 29) := successor_supply hn hrep (by norm_num) (by norm_num) h_41179_29 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41179_5 h_29_5

theorem exclude_index_1109 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1109 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4436) = 4436 := residue_of_dvd_index ha hd
  have h_2_17 : (2 ∈ n.primeFactors ∧ 17 ∣ 1 + 2 ^ n.factorization 2) := root_17 hn ha
  have h_2_1224337 : (2 ∈ n.primeFactors ∧ 1224337 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4436) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_1224337_612169 : (1224337 ∈ n.primeFactors ∧ 612169 ∣ 1 + 1224337 ^ n.factorization 1224337) := successor_supply hn hrep prime_1224337 (by norm_num) h_2_1224337 (by norm_num)
  have h_612169_17 : (612169 ∈ n.primeFactors ∧ 17 ∣ 1 + 612169 ^ n.factorization 612169) := successor_supply hn hrep prime_612169 (by norm_num) h_1224337_612169 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_2_17 h_612169_17

theorem exclude_index_1123 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 1123 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4492) = 4492 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_215617 : (2 ∈ n.primeFactors ∧ 215617 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4492) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_215617_13 : (215617 ∈ n.primeFactors ∧ 13 ∣ 1 + 215617 ^ n.factorization 215617) := successor_supply hn hrep prime_215617 (by norm_num) h_2_215617 (by norm_num)
  have h_13_7 : (13 ∈ n.primeFactors ∧ 7 ∣ 1 + 13 ^ n.factorization 13) := successor_supply hn hrep (by norm_num) (by norm_num) h_215617_13 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_13_7

theorem exclude_index_1129 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 1129 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4516) = 4516 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_1571569 : (2 ∈ n.primeFactors ∧ 1571569 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4516) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_1571569_7 : (1571569 ∈ n.primeFactors ∧ 7 ∣ 1 + 1571569 ^ n.factorization 1571569) := successor_supply hn hrep prime_1571569 (by norm_num) h_2_1571569 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_1571569_7

theorem exclude_index_1171 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 1171 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4684) = 4684 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_56209 : (2 ∈ n.primeFactors ∧ 56209 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4684) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_56209_7 : (56209 ∈ n.primeFactors ∧ 7 ∣ 1 + 56209 ^ n.factorization 56209) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_56209 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_56209_7

theorem exclude_index_1217 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1217 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4868) = 4868 := residue_of_dvd_index ha hd
  have h_2_2044561 : (2 ∈ n.primeFactors ∧ 2044561 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4868) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have hsquare_2044561 : (2044561 ∈ n.primeFactors ∧ (13 ^ 2) ∣ 1 + 2044561 ^ n.factorization 2044561) := successor_supply hn hrep prime_2044561 (by norm_num) h_2_2044561 (by norm_num)
  exact square_supply_conflict hn hrep (by norm_num) (by norm_num) hsquare_2044561

theorem exclude_index_1231 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1231 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4924) = 4924 := residue_of_dvd_index ha hd
  have h_2_19697 : (2 ∈ n.primeFactors ∧ 19697 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4924) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have hsquare_19697 : (19697 ∈ n.primeFactors ∧ (7 ^ 2) ∣ 1 + 19697 ^ n.factorization 19697) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_19697 (by norm_num)
  exact square_supply_conflict hn hrep (by norm_num) (by norm_num) hsquare_19697

theorem exclude_index_1249 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1249 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 4996) = 4996 := residue_of_dvd_index ha hd
  have h_2_1099121 : (2 ∈ n.primeFactors ∧ 1099121 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 4996) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_1099121_37 : (1099121 ∈ n.primeFactors ∧ 37 ∣ 1 + 1099121 ^ n.factorization 1099121) := successor_supply hn hrep prime_1099121 (by norm_num) h_2_1099121 (by norm_num)
  have h_37_19 : (37 ∈ n.primeFactors ∧ 19 ∣ 1 + 37 ^ n.factorization 37) := successor_supply hn hrep (by norm_num) (by norm_num) h_1099121_37 (by norm_num)
  have h_19_5 : (19 ∈ n.primeFactors ∧ 5 ∣ 1 + 19 ^ n.factorization 19) := successor_supply hn hrep (by norm_num) (by norm_num) h_37_19 (by norm_num)
  have h_1099121_4951 : (1099121 ∈ n.primeFactors ∧ 4951 ∣ 1 + 1099121 ^ n.factorization 1099121) := successor_supply hn hrep prime_1099121 (by norm_num) h_2_1099121 (by norm_num)
  have h_4951_619 : (4951 ∈ n.primeFactors ∧ 619 ∣ 1 + 4951 ^ n.factorization 4951) := successor_supply hn hrep (by norm_num) (by norm_num) h_1099121_4951 (by norm_num)
  have h_619_5 : (619 ∈ n.primeFactors ∧ 5 ∣ 1 + 619 ^ n.factorization 619) := successor_supply hn hrep (by norm_num) (by norm_num) h_4951_619 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_19_5 h_619_5

theorem exclude_index_1259 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1259 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 5036) = 5036 := residue_of_dvd_index ha hd
  have h_2_17 : (2 ∈ n.primeFactors ∧ 17 ∣ 1 + 2 ^ n.factorization 2) := root_17 hn ha
  have h_2_40289 : (2 ∈ n.primeFactors ∧ 40289 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 5036) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_40289_17 : (40289 ∈ n.primeFactors ∧ 17 ∣ 1 + 40289 ^ n.factorization 40289) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_40289 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_2_17 h_40289_17

theorem exclude_index_1277 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 1277 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 5108) = 5108 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_4903681 : (2 ∈ n.primeFactors ∧ 4903681 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 5108) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_4903681_7 : (4903681 ∈ n.primeFactors ∧ 7 ∣ 1 + 4903681 ^ n.factorization 4903681) := successor_supply hn hrep prime_4903681 (by norm_num) h_2_4903681 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_4903681_7

theorem exclude_index_1279 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) : ¬ 1279 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 5116) = 5116 := residue_of_dvd_index ha hd
  have h_41_7 : (41 ∈ n.primeFactors ∧ 7 ∣ 1 + 41 ^ n.factorization 41) := root_7 hn hrep hthree
  have h_2_1800833 : (2 ∈ n.primeFactors ∧ 1800833 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 5116) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_1800833_7 : (1800833 ∈ n.primeFactors ∧ 7 ∣ 1 + 1800833 ^ n.factorization 1800833) := successor_supply hn hrep prime_1800833 (by norm_num) h_2_1800833 (by norm_num)
  exact two_supply_conflict hn hrep (by norm_num) (by norm_num) (by norm_num) h_41_7 h_1800833_7

theorem exclude_index_1297 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3))
    (ha : n.factorization 2 % 8 = 4) : ¬ 1297 ∣ n.factorization 2 / 4 := by
  intro hd
  have hres : n.factorization 2 % (2 * 5188) = 5188 := residue_of_dvd_index ha hd
  have h_2_20753 : (2 ∈ n.primeFactors ∧ 20753 ∣ 1 + 2 ^ n.factorization 2) := binary_supply (d := 5188) hn (by decide) hres (by apply (ZMod.natCast_eq_zero_iff _ _).mp; simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]; reduce_mod_char)
  have h_20753_1153 : (20753 ∈ n.primeFactors ∧ 1153 ∣ 1 + 20753 ^ n.factorization 20753) := successor_supply hn hrep (by norm_num) (by norm_num) h_2_20753 (by norm_num)
  have h_1153_577 : (1153 ∈ n.primeFactors ∧ 577 ∣ 1 + 1153 ^ n.factorization 1153) := successor_supply hn hrep (by norm_num) (by norm_num) h_20753_1153 (by norm_num)
  have hsquare_577 : (577 ∈ n.primeFactors ∧ (17 ^ 2) ∣ 1 + 577 ^ n.factorization 577) := successor_supply hn hrep (by norm_num) (by norm_num) h_1153_577 (by norm_num)
  exact square_supply_conflict hn hrep (by norm_num) (by norm_num) hsquare_577


theorem exclude_all {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : n.factorization 2 % 8 = 4) :
    ∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ), ¬ l ∣ n.factorization 2 / 4 := by
  intro l hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_index_5 hn hrep hthree ha
  · exact exclude_index_7 hn hrep ha
  · exact exclude_index_11 hn hrep hthree ha
  · exact exclude_index_13 hn hrep ha
  · exact exclude_index_17 hn hrep hthree ha
  · exact exclude_index_19 hn hrep hthree ha
  · exact exclude_index_23 hn hrep ha
  · exact exclude_index_29 hn hrep ha
  · exact exclude_index_31 hn hrep hthree ha
  · exact exclude_index_251 hn hrep hthree ha
  · exact exclude_index_1021 hn hrep ha
  · exact exclude_index_1033 hn hrep ha
  · exact exclude_index_1087 hn hrep hthree ha
  · exact exclude_index_1091 hn hrep hthree ha
  · exact exclude_index_1103 hn hrep ha
  · exact exclude_index_1109 hn hrep ha
  · exact exclude_index_1123 hn hrep hthree ha
  · exact exclude_index_1129 hn hrep hthree ha
  · exact exclude_index_1171 hn hrep hthree ha
  · exact exclude_index_1217 hn hrep ha
  · exact exclude_index_1231 hn hrep ha
  · exact exclude_index_1249 hn hrep ha
  · exact exclude_index_1259 hn hrep ha
  · exact exclude_index_1277 hn hrep hthree ha
  · exact exclude_index_1279 hn hrep hthree ha
  · exact exclude_index_1297 hn hrep ha


end Erdos1052Binary764

/- The literal cutoff with the registered shape of the binary exponent. -/

namespace Erdos1052Binary764

private theorem small_prime_caught {p : ℕ} (hp : p.Prime) (hlt : p < 37) :
    p = 2 ∨ p = 3 ∨ p ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ) := by
  interval_cases p <;> norm_num at *

/-- Exact cutoff and prime-divisor exclusions for the registered branch.
The period 12 already occurs in the original veto table. -/
theorem registered_checks {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)) (hthree : n.factorization 3 = 764)
    (ha : padicValNat 2 n % 8 = 4) (h12 : padicValNat 2 n % 24 ≠ 12) :
    148 ≤ padicValNat 2 n ∧
      (∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ), ¬ l ∣ padicValNat 2 n / 4) ∧
      (¬ (padicValNat 2 n / 4).Prime → 5476 ≤ padicValNat 2 n) := by
  let a := padicValNat 2 n
  let m := a / 4
  change a % 8 = 4 at ha
  change a % 24 ≠ 12 at h12
  have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ha' : n.factorization 2 % 8 = 4 := hfac.symm ▸ ha
  have hgt : 4 < a := hfac ▸ exponent_gt_four hn hrep hthree ha'
  have hveto : ∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ), ¬ l ∣ m := by
    change ∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ), ¬ l ∣ a / 4
    exact hfac ▸ exclude_all hn hrep hthree ha'
  have hm : 1 < m := by dsimp only [m]; omega
  have hlower {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : 37 ≤ p := by
    by_contra! hlt
    rcases small_prime_caught hp hlt with h2 | h3 | hOther
    · rw [h2, Nat.dvd_iff_mod_eq_zero] at hd
      dsimp only [m] at hd
      omega
    · rw [h3] at hd
      exact h12 (residue_of_dvd_index ha hd)
    · exact hveto p hOther hd
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hpd : p ∣ m := Nat.minFac_dvd _
  have hpLower := hlower hp hpd
  have hmLower := hpLower.trans (Nat.le_of_dvd (by omega : 0 < m) hpd)
  change 148 ≤ a ∧ (∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ), ¬ l ∣ m) ∧ (¬ m.Prime → 5476 ≤ a)
  refine ⟨?_, hveto, ?_⟩
  · dsimp only [m] at hmLower
    omega
  · intro hcomp
    have hsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomp
    have hlimit := (Nat.pow_le_pow_left hpLower 2).trans hsq
    norm_num at hlimit
    dsimp only [m] at hlimit
    omega


end Erdos1052Binary764

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Erdos1052Binary764

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n % 72 ≠ 36 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    148 ≤ padicValNat 2 n →
    (∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ), ¬ l ∣ padicValNat 2 n / 4) →
    (padicValNat 2 n / 4).Prime →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n % 72 ≠ 36 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5476 ≤ padicValNat 2 n →
    (∀ l ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 251, 1021, 1033, 1087, 1091, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279, 1297} : Finset ℕ), ¬ l ∣ padicValNat 2 n / 4) →
    ¬ (padicValNat 2 n / 4).Prime →
    padicValNat 2 n ≤ A

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hrep hthree ha h72 hold
  have h12 := hold 12 (by decide)
  obtain ⟨h148, hnew, hcomp⟩ := registered_checks hn hrep hthree ha h12
  by_cases hp : (padicValNat 2 n / 4).Prime
  · exact (hA n hn hrep hthree ha h72 hold h148 hnew hp).trans (le_max_left _ _)
  · exact (hB n hn hrep hthree ha h72 hold (hcomp hp) hnew hp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
