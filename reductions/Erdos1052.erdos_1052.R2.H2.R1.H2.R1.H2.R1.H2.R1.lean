import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Fermat-Order Locking, F2/F4 Elimination, and Even-2-Adic Support Cap

Reduces `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R1.H2` by proving unconditionally:
1. No odd prime `r != q` with `r % 3 = 2` can divide `1 + q ^ e`.
2. Writing `k = a.factorization 2`, the Fermat factor `2 ^ (2 ^ k) + 1` divides `2 ^ a + 1`,
   forcing `q | 2 ^ (2 ^ k) + 1` and locking `orderOf (2 : ZMod q) = 2 ^ (k + 1)`.
   This uniquely fixes `a.factorization 2 = k` for each surviving core `q`, eliminates all
   non-Fermat-order primes, and rules out `k = 2` (`F_2 = 17 == 8 mod 9`) and `k = 4`
   (`F_4 = 65537 == 8 mod 9`), forcing either `q = 5, k = 1` (`H1`) or `257 <= q, 3 <= k, k != 4, 8 | a` (`H2`).
3. Every `p in S \ {3}` with even `v_2(1 + p)` forces `q | 1 + p`, capping their count by
   `E.card + 1 <= e`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Surviving `q = 5` case (`k = 1`, `a % 4 = 2`) with core filter and even-`v_2` support cap. -/
def H1 : Prop :=
  ∀ e : ℕ, 3 ≤ e → Odd e →
    1 + 5 ∣ 1 + 5 ^ e →
    Nat.Coprime (1 + 5) ((1 + 5 ^ e) / (1 + 5)) →
    Nat.Coprime (ordCompl[2] (1 + 5)) e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 5 ^ e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r % 3 ≠ 2) →
    {a : ℕ | 5 ≤ a ∧ a % 4 = 2 ∧ a.factorization 2 = 1 ∧
      5 ∣ 1 + 2 ^ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 5 ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 5 ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) ∧
        3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
        (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ 1 + 5 ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + 5 ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * 5 ^ e * (∏ p ∈ S, p)}.Finite

/-- Surviving higher Fermat-order primes (`257 <= q`, `3 <= k`, `k != 4`, `8 | a`) with locked
`orderOf (2 : ZMod q) = 2 ^ (k + 1)`, core filter, and even-`v_2` support cap. -/
def H2 : Prop :=
  ∀ q e k : ℕ, q.Prime → 257 ≤ q → 3 ≤ e → Odd e → q % 3 = 2 → q % 9 ≠ 8 →
    3 ≤ k → k ≠ 4 → orderOf (2 : ZMod q) = 2 ^ (k + 1) → q ∣ 2 ^ (2 ^ k) + 1 →
    1 + q ∣ 1 + q ^ e → Nat.Coprime (1 + q) ((1 + q ^ e) / (1 + q)) →
    Nat.Coprime (ordCompl[2] (1 + q)) e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r % 3 ≠ 2) →
    {a : ℕ | 5 ≤ a ∧ 8 ∣ a ∧ a.factorization 2 = k ∧ q ∣ 1 + 2 ^ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
        (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

section Helpers

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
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
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have hm2 := hq.two_le
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hk; omega
          · exact hpos
        nlinarith
      obtain ⟨p, hp, hpk, hp3⟩ := ih k hklt hk2
      exact ⟨p, hp, hpk.trans (hk ▸ dvd_mul_left k _), hp3⟩

private theorem two_pow_even_mod3 {m : ℕ} (hm : Even m) : 2 ^ m % 3 = 1 := by
  obtain ⟨t, rfl⟩ := hm
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show t + 1 + (t + 1) = (t + t) + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

private theorem fermat_order_lock {q a : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq9 : q % 9 ≠ 8)
    (ha5 : 5 ≤ a) (ha_even : Even a)
    (hSmod3 : ∀ p ∈ S, p % 3 ≠ 2)
    (hcl2a : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) :
    1 ≤ a.factorization 2 ∧ a.factorization 2 ≠ 2 ∧ a.factorization 2 ≠ 4 ∧
    q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
    orderOf (2 : ZMod q) = 2 ^ (a.factorization 2 + 1) := by
  set k := a.factorization 2
  have ha0 : a ≠ 0 := by omega
  have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
  have hk1 : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization ha0).mp h2a
  set u := ordCompl[2] a
  have ha_eq : 2 ^ k * u = a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two ha0 (even_iff_two_dvd.mp he)
  have hF_dvd : 2 ^ (2 ^ k) + 1 ∣ 2 ^ a + 1 := by
    have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1 hu_odd
    simpa only [one_pow, ← pow_mul, ha_eq] using hd
  have h2k_even : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hF_mod3 : (2 ^ (2 ^ k) + 1) % 3 = 2 := by
    rw [Nat.add_mod, two_pow_even_mod3 h2k_even]
  obtain ⟨r, hr, hrF, hr3⟩ := exists_prime_mod3 _ hF_mod3
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2p : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hrF
    omega
  have hrq : r = q := by
    by_contra hne
    have hmem : r ∈ S := hcl2a r hr hr2 hne (by rw [add_comm]; exact hrF.trans hF_dvd)
    exact hSmod3 r hmem hr3
  subst hrq
  have hord : orderOf (2 : ZMod r) = 2 ^ (k + 1) := by
    have : Fact r.Prime := ⟨hr⟩
    have hcast : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrF
    push_cast at hcast
    have hneg : (2 : ZMod r) ^ (2 ^ k) = -1 := eq_neg_of_add_eq_zero_left hcast
    have hne1 : (2 : ZMod r) ^ (2 ^ k) ≠ 1 := by
      rw [hneg]
      intro h
      have h2z : ((2 : ℕ) : ZMod r) = 0 := by
        have : (2 : ZMod r) = 0 := by linear_combination -h
        simpa using this
      have h2d : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2z
      exact absurd (Nat.le_of_dvd (by decide) h2d) (by have := hr.two_le; omega)
    have h1 : (2 : ZMod r) ^ (2 ^ (k + 1)) = 1 := by
      rw [pow_succ, pow_mul, hneg]
      norm_num
    exact orderOf_eq_prime_pow hne1 h1
  have hk2 : k ≠ 2 := by
    intro hk2
    rw [hk2] at hrF
    have h17 : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (by norm_num at hrF; exact hrF)
    omega
  have hk4 : k ≠ 4 := by
    intro hk4
    rw [hk4] at hrF
    have h65537 : r = 65537 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (by norm_num at hrF; exact hrF)
    omega
  exact ⟨hk1, hk2, hk4, hrF, hord⟩

private theorem ge_257_of_fermat_ge3 {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2)
    (hk3 : 3 ≤ k) (hk4 : k ≠ 4)
    (hord : orderOf (2 : ZMod q) = 2 ^ (k + 1))
    (hF : q ∣ 2 ^ (2 ^ k) + 1) : 257 ≤ q := by
  by_cases hk3eq : k = 3
  · subst hk3eq
    have h257 : q = 257 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (by norm_num at hF; exact hF)
    omega
  · have hk5 : 5 ≤ k := by omega
    have : Fact q.Prime := ⟨hq⟩
    have h2ne0 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have h2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      exact absurd (Nat.le_of_dvd (by decide) h2d) (by have := hq.two_le; omega)
    have h64_dvd : 64 ∣ q - 1 := by
      have h1 : 2 ^ 6 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
      have h2 : 2 ^ (k + 1) ∣ q - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one h2ne0
      exact (show (64 : ℕ) = 2 ^ 6 by norm_num) ▸ h1.trans h2
    obtain ⟨m, hm⟩ := h64_dvd
    have hq_eq : q = 64 * m + 1 := by have := hq.two_le; omega
    by_contra hlt
    have hm4 : m < 4 := by omega
    interval_cases m
    · norm_num [hq_eq] at hq
    · norm_num [hq_eq] at hq
    · norm_num [hq_eq] at hq
    · norm_num [hq_eq] at hq3

private theorem even_v2_support_cap {q e a : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hq_dvd : q ∣ 1 + 2 ^ a)
    (hSp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hSmod3 : ∀ p ∈ S, p % 3 ≠ 2)
    (hbal : (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)) :
    (S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))).card + 1 ≤ e := by
  set E := S.filter (fun p => p ≠ 3 ∧ Even ((1 + p).factorization 2))
  have hq_dvd_E : ∀ p ∈ E, q ∣ 1 + p := by
    intro p hpE
    obtain ⟨hpS, hp3ne, hpeven⟩ := Finset.mem_filter.mp hpE
    obtain ⟨hpp, hp2, _⟩ := hSp p hpS
    have hpmod3 : p % 3 = 1 := by
      have hne2 := hSmod3 p hpS
      have hne0 : p % 3 ≠ 0 := fun h0 =>
        hp3ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    have hoc_mod3 : ordCompl[2] (1 + p) % 3 = 2 := by
      have h1 : (2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p)) % 3 = 2 := by
        rw [hfac]; omega
      rw [Nat.mul_mod, two_pow_even_mod3 hpeven] at h1
      omega
    obtain ⟨r, hr, hroc, hr3⟩ := exists_prime_mod3 _ hoc_mod3
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) hroc
    have hr1p : r ∣ 1 + p := hroc.trans (Nat.ordCompl_dvd (1 + p) 2)
    have hr_rhs : r ∣ 2 ^ (a + 1) * q ^ e * ∏ x ∈ S, x := by
      rw [← hbal]
      exact dvd_mul_of_dvd_right (hr1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hpS)) _
    rcases hr.dvd_mul.mp hr_rhs with h1 | h2
    · rcases hr.dvd_mul.mp h1 with hpow | hqe
      · exfalso
        have := Nat.le_of_dvd (by decide) (hr.dvd_of_dvd_pow hpow)
        exact hr2 (by have := hr.two_le; omega)
      · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqe)
        exact hrq ▸ hr1p
    · exfalso
      obtain ⟨x, hxS, hrx⟩ := (hr.prime.dvd_finsetProd_iff _).mp h2
      have hreq : r = x := (Nat.prime_dvd_prime_iff_eq hr (hSp x hxS).1).mp hrx
      exact hSmod3 x hxS (hreq ▸ hr3)
  have hqE_dvd : q ^ E.card ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : q ^ E.card ∣ ∏ p ∈ E, (1 + p) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ hq_dvd_E
    exact h1.trans (Finset.prod_dvd_prod_of_subset E S (fun p => 1 + p) (Finset.filter_subset _ _))
  have hqE1_dvd : q ^ (E.card + 1) ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
    rw [← hbal, pow_succ]
    have hmul : q ^ E.card * q ∣ (1 + 2 ^ a) * ∏ p ∈ S, (1 + p) := by
      rw [mul_comm (q ^ E.card) q]
      exact mul_dvd_mul hq_dvd hqE_dvd
    have hrew : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) =
        ((1 + 2 ^ a) * ∏ p ∈ S, (1 + p)) * (1 + q ^ e) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_left hmul _
  have hcop2 : Nat.Coprime (q ^ (E.card + 1)) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow _ _
  have hcopS : Nat.Coprime (q ^ (E.card + 1)) (∏ p ∈ S, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((Nat.coprime_primes hq (hSp p hp).1).mpr (hSp p hp).2.2.symm).pow_left _
  have hq_dvd_qe : q ^ (E.card + 1) ∣ q ^ e := by
    have hrew : 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p = (2 ^ (a + 1) * ∏ p ∈ S, p) * q ^ e := by ring
    rw [hrew] at hqE1_dvd
    exact (hcop2.mul_right hcopS).dvd_of_dvd_mul_left hqE1_dvd
  exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hq_dvd_qe

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 q e hq hq2 he3 he_odd hq3 hq9 hdvd_q hcop_q hcop_e hsqf_q
  set A := {a : ℕ | 5 ≤ a ∧ Even a ∧
    q ∣ 1 + 2 ^ a ∧ (q ≠ 5 → 4 ∣ a) ∧ (q = 5 → a % 4 = 2) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
      (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}
  rcases A.eq_empty_or_nonempty with hempty | ⟨a₀, ha₀⟩
  · rw [hempty]; exact Set.finite_empty
  · obtain ⟨ha₀5, ha₀_even, _, _, _, _, _, S₀, _, _, _, _, hS₀mod3, hcl2a₀, hclqe₀, _⟩ := ha₀
    have hno2 : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r % 3 ≠ 2 :=
      fun r hr hr2 hrq hrd => hS₀mod3 r (hclqe₀ r hr hr2 hrq hrd)
    obtain ⟨hk₀1, hk₀2, hk₀4, hF₀, hord₀⟩ :=
      fermat_order_lock hq hq2 hq9 ha₀5 ha₀_even hS₀mod3 hcl2a₀
    set k := a₀.factorization 2
    by_cases hq5 : q = 5
    · subst hq5
      refine (hH1 e he3 he_odd hdvd_q hcop_q hcop_e hsqf_q hno2).subset ?_
      intro a ha
      obtain ⟨ha5, ha_even, h5d, _, hmod4, hsqf2, hdisj, S, hS4, hSsub, hSp, h3S, hSmod3, hcl2a, hclqe, hbal⟩ := ha
      have h42 : a % 4 = 2 := hmod4 rfl
      have hfac1 : a.factorization 2 = 1 := by
        have ha0 : a ≠ 0 := by omega
        have h1 : 1 ≤ a.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization ha0).mp (by omega)
        have h2 : ¬ 2 ≤ a.factorization 2 := fun hge => by
          have : 4 ∣ a := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mpr hge
          omega
        omega
      have hcap := even_v2_support_cap hq hq2 h5d hSp hSmod3 hbal
      exact ⟨ha5, h42, hfac1, h5d, hsqf2, hdisj, S, hS4, hSsub, hSp, h3S, hSmod3, hcap, hcl2a, hclqe, hbal⟩
    · have hk₀_ne1 : k ≠ 1 := by
        intro hk1eq
        rw [hk1eq] at hF₀
        exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (by norm_num at hF₀; exact hF₀))
      have hk3 : 3 ≤ k := by omega
      have hq257 : 257 ≤ q := ge_257_of_fermat_ge3 hq hq2 hq3 hk3 hk₀4 hord₀ hF₀
      refine (hH2 q e k hq hq257 he3 he_odd hq3 hq9 hk3 hk₀4 hord₀ hF₀ hdvd_q hcop_q hcop_e hsqf_q hno2).subset ?_
      intro a ha
      obtain ⟨ha5, ha_even, hqd, _, _, hsqf2, hdisj, S, hS4, hSsub, hSp, h3S, hSmod3, hcl2a, hclqe, hbal⟩ := ha
      obtain ⟨_, _, _, _, hord_a⟩ := fermat_order_lock hq hq2 hq9 ha5 ha_even hSmod3 hcl2a
      have hpow_eq : 2 ^ (a.factorization 2 + 1) = 2 ^ (k + 1) := hord_a.symm.trans hord₀
      have hfac_eq : a.factorization 2 = k := by
        have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow_eq
        omega
      have h8a : 8 ∣ a := by
        have : 2 ^ 3 ∣ a := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
        simpa using this
      have hcap := even_v2_support_cap hq hq2 hqd hSp hSmod3 hbal
      exact ⟨ha5, h8a, hfac_eq, hqd, hsqf2, hdisj, S, hS4, hSsub, hSp, h3S, hSmod3, hcap, hcl2a, hclqe, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1
