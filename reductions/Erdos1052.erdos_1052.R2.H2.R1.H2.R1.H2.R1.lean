import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2
-- Credit: @ChristFollower873461

/-!
# Cofactor Coprimality, `q % 9 != 8` Core Elimination, and Mod-4 Exponent Locking for Odd-Power Cores

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H2` (finiteness of valid exponents `a >= 5` for
square-obstruction-free odd-power single-prime cores `c = q ^ e`, `Odd e`, `3 <= e`) into three
independent hypotheses:

1. `H1` (proved unconditionally in Lean below as `odd_core_obstructions_and_locking`):
   - **Odd cofactor coprimality and core filter:** for every odd prime `q != 2` and odd `e >= 3`
     whose shift `1 + q ^ e` has no repeated odd prime factor `r != q`, the cofactor
     `Q = (1 + q ^ e) / (1 + q)` satisfies `1 < Q`, `Odd Q`, `Nat.Coprime (1 + q) Q`, and
     `Nat.Coprime (ordCompl[2] (1 + q)) e` (ruling out infinitely many `(q, e)` cores such as
     `(5, 3)`, `(13, 7)`, `(29, 5)` unconditionally).
   - **General 3-adic support cap:** `(S.filter (fun p => p % 3 = 2)).card <= (if q = 3 then e else 1)`.
   - **Sharp `q % 3 = 2` locking and `q % 9 = 8` elimination:** whenever `q % 3 = 2` and `(a, S)`
     is a valid solution, `3 in S` consumes the entire 3-adic valuation of the right-hand side,
     forcing `q % 9 != 8` (eliminating all `q == 8 mod 9` such as `q = 17, 53, 71, 89` for every
     odd `e >= 3`), `forall p in S, p % 3 != 2`, forced seed divisibility `q | 1 + 2 ^ a`, and
     exact mod-4 exponent locking: `4 | a` whenever `q != 5`, and `a % 4 = 2` whenever `q = 5`.
2. `H2` (open `q % 3 = 2` finiteness): finiteness for surviving `q % 3 = 2` cores (`q % 9 != 8`,
   `Nat.Coprime (ordCompl[2] (1 + q)) e`) under forced `q | 1 + 2 ^ a`, `forall p in S, p % 3 != 2`,
   and mod-4 locking of `a`.
3. `H3` (open `q % 3 != 2` finiteness): finiteness for surviving `q = 3` or `q % 3 = 1` cores
   satisfying `Nat.Coprime (1 + q) ((1 + q ^ e) / (1 + q))` and `Nat.Coprime (ordCompl[2] (1 + q)) e`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Unconditional cofactor coprimality, 3-adic support cap, `q % 9 != 8` core filter, forced
seed divisibility `q | 1 + 2 ^ a`, and mod-4 exponent locking for odd-power single-prime cores. -/
def H1 : Prop :=
  (∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    let Q := (1 + q ^ e) / (1 + q)
    1 < Q ∧ Odd Q ∧ Nat.Coprime (1 + q) Q ∧ Nat.Coprime (ordCompl[2] (1 + q)) e) ∧
  (∀ q e a : ℕ, ∀ S : Finset ℕ,
    q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    1 + q ∣ 1 + q ^ e →
    5 ≤ a → (q % 3 = 2 → Even a) →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
    (q % 3 = 2 →
      q % 9 ≠ 8 ∧ 3 ∈ S ∧ (∀ p ∈ S, p % 3 ≠ 2) ∧ q ∣ 1 + 2 ^ a ∧
      (q ≠ 5 → 4 ∣ a) ∧ (q = 5 → a % 4 = 2)))

/-- Finiteness for surviving `q % 3 = 2` odd-power cores (`q % 9 != 8` and
`Nat.Coprime (ordCompl[2] (1 + q)) e`) under forced `q | 1 + 2 ^ a` and mod-4 locking of `a`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    q % 3 = 2 → q % 9 ≠ 8 →
    1 + q ∣ 1 + q ^ e →
    Nat.Coprime (1 + q) ((1 + q ^ e) / (1 + q)) →
    Nat.Coprime (ordCompl[2] (1 + q)) e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | 5 ≤ a ∧ Even a ∧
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
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

/-- Finiteness for surviving `q % 3 != 2` odd-power cores (`q = 3` or `q % 3 = 1`) satisfying
cofactor coprimality and the 3-adic support cap. -/
def H3 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 3 ≤ e → Odd e →
    q % 3 ≠ 2 →
    1 + q ∣ 1 + q ^ e →
    Nat.Coprime (1 + q) ((1 + q ^ e) / (1 + q)) →
    Nat.Coprime (ordCompl[2] (1 + q)) e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    {a : ℕ | 5 ≤ a ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

section UnconditionalProofOfH1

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
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

private theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (1 + z) * Q ∧ Q % (1 + z) = e % (1 + z) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((1 + z : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

private theorem prime_product_val (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hpS => (hp p hpS).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S r _

private theorem rhs_val_three {a q e : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) :
    (2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p).factorization 3 =
      (if q = 3 then e else 0) + (if 3 ∈ S then 1 else 0) := by
  have h2ne : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hqne : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
  have hSne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hnot3_2 : ¬ (3 : ℕ) ∣ 2 ^ (a + 1) := fun h =>
    (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul (mul_ne_zero h2ne hqne) hSne, Finsupp.add_apply,
    Nat.factorization_mul h2ne hqne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot3_2, zero_add,
    hq.factorization_pow, Finsupp.single_apply,
    prime_product_val S (fun p hp => (hS p hp).1) 3]

/-- Unconditional proof of `H1`. -/
theorem odd_core_obstructions_and_locking : H1 := by
  classical
  refine ⟨?_, ?_⟩
  · -- Part 1: cofactor Q = (1 + q^e)/(1 + q) properties and coprimality
    intro q e hq hq2 he3 hodd_e hobs
    let Q := (1 + q ^ e) / (1 + q)
    change 1 < Q ∧ Odd Q ∧ Nat.Coprime (1 + q) Q ∧ Nat.Coprime (ordCompl[2] (1 + q)) e
    obtain ⟨Q₀, hQ₀, hmod⟩ := exists_quot_mod (z := q) hodd_e
    have hQ_eq : Q = Q₀ := by
      dsimp [Q]
      rw [hQ₀, Nat.mul_div_cancel_left Q₀ (by positivity)]
    have hmul : (1 + q) * Q = 1 + q ^ e := by rw [hQ_eq]; exact hQ₀.symm
    have hmod' : Q % (1 + q) = e % (1 + q) := by rw [hQ_eq]; exact hmod
    have hq3_ge : 3 ≤ q := by have := hq.two_le; omega
    have hQ_gt1 : 1 < Q := by
      have hpow_gt : q < q ^ e := lt_self_pow₀ (by omega) (by omega)
      nlinarith
    have h2_1q : 2 ∣ 1 + q := by
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
      exact ⟨k + 1, by omega⟩
    have hQ_odd : Odd Q := by
      have hmod2 : Q % 2 = e % 2 := Nat.ModEq.of_dvd h2_1q hmod'
      rw [Nat.odd_iff] at hodd_e ⊢
      omega
    have hcop_1q_Q : Nat.Coprime (1 + q) Q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let r := (Nat.gcd (1 + q) Q).minFac
      have hr : r.Prime := Nat.minFac_prime hne1
      have hrg : r ∣ Nat.gcd (1 + q) Q := Nat.minFac_dvd _
      have hr1q : r ∣ 1 + q := hrg.trans (Nat.gcd_dvd_left _ _)
      have hrQ : r ∣ Q := hrg.trans (Nat.gcd_dvd_right _ _)
      have hr2 : r ≠ 2 := by
        intro h2
        rw [h2] at hrQ
        obtain ⟨k, hk⟩ := hQ_odd
        obtain ⟨t, ht⟩ := hrQ
        omega
      have hrq : r ≠ q := by
        intro hq_eq
        rw [hq_eq] at hr1q
        exact hq.not_dvd_one (Nat.dvd_add_self_right.mp hr1q)
      have hr2_qe : r ^ 2 ∣ 1 + q ^ e := by
        rw [sq, ← hmul]
        exact mul_dvd_mul hr1q hrQ
      exact hobs r hr hr2 hrq hr2_qe
    have hcop_ord_e : Nat.Coprime (ordCompl[2] (1 + q)) e := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let r := (Nat.gcd (ordCompl[2] (1 + q)) e).minFac
      have hr : r.Prime := Nat.minFac_prime hne1
      have hrg : r ∣ Nat.gcd (ordCompl[2] (1 + q)) e := Nat.minFac_dvd _
      have hr_ord : r ∣ ordCompl[2] (1 + q) := hrg.trans (Nat.gcd_dvd_left _ _)
      have hr_e : r ∣ e := hrg.trans (Nat.gcd_dvd_right _ _)
      have hr1q : r ∣ 1 + q := hr_ord.trans (Nat.ordCompl_dvd (1 + q) 2)
      have hmod_r : Q % r = e % r := Nat.ModEq.of_dvd hr1q hmod'
      have hrQ : r ∣ Q := by
        rw [Nat.dvd_iff_mod_eq_zero, hmod_r]
        exact Nat.mod_eq_zero_of_dvd hr_e
      have hrg2 : r ∣ Nat.gcd (1 + q) Q := Nat.dvd_gcd hr1q hrQ
      rw [hcop_1q_Q.gcd_eq_one] at hrg2
      exact hr.not_dvd_one hrg2
    exact ⟨hQ_gt1, hQ_odd, hcop_1q_Q, hcop_ord_e⟩
  · -- Part 2: 3-adic support cap and sharp q % 3 = 2 locking
    intro q e a S hq _hq2 _he3 _hodd_e hdvd_1q ha5 hq3_even hSp hseed hcore hbal
    let U := S.filter (fun p => p % 3 = 2)
    have hrhs_ne : 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero e hq.ne_zero))
        (Finset.prod_ne_zero_iff.mpr fun p hp => (hSp p hp).1.ne_zero)
    have h3pow_U : 3 ^ U.card ∣ ∏ p ∈ S, (1 + p) := by
      have h1 : 3 ^ U.card ∣ ∏ p ∈ U, (1 + p) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpU => by
          have hm := (Finset.mem_filter.mp hpU).2
          omega
      exact h1.trans (Finset.prod_dvd_prod_of_subset U S (fun p => 1 + p) (Finset.filter_subset _ _))
    have hcap : U.card ≤ (if q = 3 then e else 1) := by
      have hdvd : 3 ^ U.card ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
        rw [← hbal]
        exact dvd_mul_of_dvd_right h3pow_U _
      have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs_ne).mp hdvd
      rw [rhs_val_three hq hSp] at hval
      by_cases hq3 : q = 3
      · have h3notS : 3 ∉ S := fun h3S => (hSp 3 h3S).2.2 hq3.symm
        simp [hq3, h3notS] at hval ⊢
        exact hval
      · split_ifs at hval ⊢ <;> omega
    refine ⟨hcap, ?_⟩
    intro hqmod3
    have hq3 : q ≠ 3 := by omega
    have ha_even : Even a := hq3_even hqmod3
    have h3_1q : 3 ∣ 1 + q := by omega
    have h3_qe : 3 ∣ 1 + q ^ e := h3_1q.trans hdvd_1q
    have h3S : 3 ∈ S := hcore 3 Nat.prime_three (by decide) hq3.symm h3_qe
    have hrhs3_eq1 : (2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p).factorization 3 = 1 := by
      rw [rhs_val_three hq hSp, if_neg hq3, if_pos h3S, zero_add]
    have hq_not8 : q % 9 ≠ 8 := by
      intro h8
      have h9_1q : 3 ^ 2 ∣ 1 + q := by omega
      have h9_rhs : 3 ^ 2 ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
        rw [← hbal]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h9_1q.trans hdvd_1q) _) _
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs_ne).mp h9_rhs
      omega
    have hno_mod2 : ∀ p ∈ S, p % 3 ≠ 2 := by
      intro p hpS hp2
      have h3p : 3 ∣ 1 + p := by omega
      have h3prod : 3 ∣ ∏ x ∈ S, (1 + x) :=
        h3p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hpS)
      have h9_rhs : 3 ^ 2 ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by
        rw [← hbal, sq]
        exact mul_dvd_mul (dvd_mul_of_dvd_right h3_qe _) h3prod
      have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hrhs_ne).mp h9_rhs
      omega
    have hq_dvd_seed : q ∣ 1 + 2 ^ a := by
      let ka := a / 2
      have ha_eq : a = 2 * ka := by obtain ⟨k, hk⟩ := ha_even; dsimp [ka]; omega
      have h4mod3 : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
      have hseed_mod3 : (1 + 2 ^ a) % 3 = 2 := by
        have h2a : 2 ^ a = 4 ^ ka := by rw [ha_eq, pow_mul]; norm_num
        rw [h2a, Nat.add_mod, h4mod3]
      obtain ⟨r, hr_prime, hr_dvd, hr3⟩ := exists_prime_mod3 (1 + 2 ^ a) hseed_mod3
      have hr_ne2 : r ≠ 2 := by
        rintro rfl
        have h2_pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        omega
      by_cases hrq : r = q
      · exact hrq ▸ hr_dvd
      · exact False.elim (hno_mod2 r (hseed r hr_prime hr_ne2 hrq hr_dvd) hr3)
    have hmod4_not5 : q ≠ 5 → 4 ∣ a := by
      intro hq5
      by_contra hnot4
      let m := a / 2
      have ha2m : a = 2 * m := by obtain ⟨k, hk⟩ := ha_even; dsimp [m]; omega
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        dsimp [m]
        omega
      have h5_seed : 5 ∣ 1 + 2 ^ a := by
        have hpow4 : 1 + 2 ^ a = 4 ^ m + 1 := by
          rw [ha2m, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, add_comm]
        rw [hpow4]
        simpa using Odd.nat_add_dvd_pow_add_pow 4 1 hm_odd
      have h5S : 5 ∈ S := hseed 5 (by decide) (by decide) (Ne.symm hq5) h5_seed
      exact hno_mod2 5 h5S (by decide)
    have hmod4_eq5 : q = 5 → a % 4 = 2 := by
      intro hq5
      have h5_seed : 5 ∣ 1 + 2 ^ a := hq5 ▸ hq_dvd_seed
      obtain ⟨k, hk⟩ := ha_even
      have hcases : a % 4 = 0 ∨ a % 4 = 2 := by omega
      rcases hcases with h0 | h2
      · exfalso
        let k4 := a / 4
        have ha4 : a = 4 * k4 := by dsimp [k4]; omega
        have h16mod5 : ∀ n : ℕ, 16 ^ n % 5 = 1 := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
        have h2a : 2 ^ a = 16 ^ k4 := by rw [ha4, pow_mul]; norm_num
        have hmod5 : (1 + 2 ^ a) % 5 = 2 := by rw [h2a, Nat.add_mod, h16mod5]
        have hdiv0 : (1 + 2 ^ a) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5_seed
        omega
      · exact h2
    exact ⟨hq_not8, h3S, hno_mod2, hq_dvd_seed, hmod4_not5, hmod4_eq5⟩

end UnconditionalProofOfH1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1.H2 := by
  rintro ⟨h1_cof, h1_sol⟩ h2 h3 q e hq hq2 he3 hodd_e hdvd_1q hobs
  obtain ⟨_, _, hcop_1q_Q, hcop_ord_e⟩ := h1_cof q e hq hq2 he3 hodd_e hobs
  by_cases hqmod3 : q % 3 = 2
  · by_cases hq9 : q % 9 = 8
    · refine Set.finite_empty.subset ?_
      rintro a ⟨ha5, hq3_even, _, _, S, _, _, hSp, hseed, hcore, hbal⟩
      have hsol := h1_sol q e a S hq hq2 he3 hodd_e hdvd_1q ha5 hq3_even hSp hseed hcore hbal
      exact (hsol.2 hqmod3).1 hq9
    · refine (h2 q e hq hq2 he3 hodd_e hqmod3 hq9 hdvd_1q hcop_1q_Q hcop_ord_e hobs).subset ?_
      rintro a ⟨ha5, hq3_even, hnsq2a, hdisj, S, hScard, hSsub, hSp, hseed, hcore, hbal⟩
      obtain ⟨_, h3S, hno2, hq_seed, h4not5, h2eq5⟩ :=
        (h1_sol q e a S hq hq2 he3 hodd_e hdvd_1q ha5 hq3_even hSp hseed hcore hbal).2 hqmod3
      exact ⟨ha5, hq3_even hqmod3, hq_seed, h4not5, h2eq5, hnsq2a, hdisj,
        S, hScard, hSsub, hSp, h3S, hno2, hseed, hcore, hbal⟩
  · refine (h3 q e hq hq2 he3 hodd_e hqmod3 hdvd_1q hcop_1q_Q hcop_ord_e hobs).subset ?_
    rintro a ⟨ha5, hq3_even, hnsq2a, hdisj, S, hScard, hSsub, hSp, hseed, hcore, hbal⟩
    have hcap :=
      (h1_sol q e a S hq hq2 he3 hodd_e hdvd_1q ha5 hq3_even hSp hseed hcore hbal).1
    exact ⟨ha5, hnsq2a, hdisj, S, hScard, hSsub, hSp, hcap, hseed, hcore, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1
