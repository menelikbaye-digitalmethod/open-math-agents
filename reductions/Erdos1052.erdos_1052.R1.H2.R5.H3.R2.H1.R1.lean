import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2
import Mathlib

/-!
# 3-Adic Valuation Trichotomy & `9 ∤ a` / Exact Supply Saturation for Repeated `p = 3` Bottom (`R1.H2.R5.H3.R2.H1.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2.H1` (unitary perfect numbers with `3 ∈ n.primeFactors`,
`2 ≤ n.factorization 3`, `1 ≤ a = padicValNat 2 n`, `2 ^ a + 1 ∣ n`) by proving unconditionally:

1. **Exact `9 ∤ a` & `3 ∣ a` saturation law when `v₃(n) = 2` and `Odd a` (`odd_a_v3_eq_two_laws`)**:
   - Because `2 ^ 9 + 1 = 513 = 27 * 19`, `Odd a` and `¬ 27 ∣ 2 ^ a + 1` unconditionally force `¬ 9 ∣ a`.
   - Whenever `3 ∣ a` (with `Odd a`), `9 = 2 ^ 3 + 1 ∣ 2 ^ a + 1` saturates the entire `3 ^ 2` budget
     of `2 * n`, forcing `¬ 3 ∣ 1 + r ^ n.factorization r` for every odd prime `r ∈ n.primeFactors`
     (in particular forcing `Even (n.factorization 5)`).
   - Whenever `¬ 3 ∣ a` and `Odd (n.factorization 5)`, `3 ∣ 2 ^ a + 1` forces `(1 + 5 ^ v₅(n)).factorization 3 = 1`
     and hence `¬ 3 ∣ n.factorization 5` (since `9 ∣ 1 + 5 ^ 3 = 126`).
2. **Exact odd-supplier `3`-adic sum law when `v₃(n) = 2` and `Even a` (`even_a_v3_eq_two_sum`)**:
   neither `1 + 2 ^ a` nor `1 + 3 ^ 2 = 10` is divisible by `3`, so the entire `3`-adic valuation `2`
   of `2 * n` is supplied by odd primes `q ≥ 5` dividing `n`:
   `∑ q ∈ n.primeFactors.filter (fun q => 5 ≤ q), (1 + q ^ n.factorization q).factorization 3 = 2`.
3. **High ternary regime `3 ≤ v₃(n)` (`high_v3_cofactor`)**:
   for `3 ≤ v₃(n)`, either `Odd (v₃(n))` with `4 ∣ 1 + 3 ^ v₃(n)` and `7 ≤ (1 + 3 ^ v₃(n)) / 4 ∣ n`,
   or `4 ≤ v₃(n)` with `Even (v₃(n))`, `(1 + 3 ^ v₃(n)) % 4 = 2`, and `41 ≤ (1 + 3 ^ v₃(n)) / 2 ∣ n`.

This splits `R1.H2.R5.H3.R2.H1` cleanly into `H1` (`v₃(n) = 2`, `Odd a`), `H2` (`v₃(n) = 2`, `Even a`),
and `H3` (`3 ≤ v₃(n)`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- Regime `v₃(n) = 2` and `Odd a`: `5 ∈ n.primeFactors`, `¬ 9 ∣ a`, full `3`-budget saturation
under `3 ∣ a` (forcing `Even v₅(n)`), and `¬ 3 ∣ v₅(n)` under `Odd v₅(n)`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    3 ∈ n.primeFactors → n.factorization 3 = 2 → 5 ∈ n.primeFactors →
    1 ≤ a → Odd a → ¬ 9 ∣ a → 2 ^ a + 1 ∣ n → ¬ 27 ∣ 2 ^ a + 1 →
    (3 ∣ a → Even (n.factorization 5) ∧
      ∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    (Odd (n.factorization 5) → ¬ 3 ∣ a ∧ ¬ 3 ∣ n.factorization 5 ∧
      ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    a ≤ A₁

/-- Regime `v₃(n) = 2` and `Even a`: `2 ≤ a`, `5 ∈ n.primeFactors`, and the exact `3`-adic sum over
prime factors `q ≥ 5` equals `2`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    3 ∈ n.primeFactors → n.factorization 3 = 2 → 5 ∈ n.primeFactors →
    2 ≤ a → Even a → 2 ^ a + 1 ∣ n →
    (∑ q ∈ n.primeFactors.filter (fun q => 5 ≤ q),
      (1 + q ^ n.factorization q).factorization 3) = 2 →
    a ≤ A₂

/-- Regime `3 ≤ v₃(n)` with exact parity-split odd unitary cofactor of `1 + 3 ^ v₃(n)` dividing `n`. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    3 ∈ n.primeFactors → 3 ≤ n.factorization 3 →
    1 ≤ a → 2 ^ a + 1 ∣ n →
    ((Odd (n.factorization 3) ∧ 4 ∣ 1 + 3 ^ n.factorization 3 ∧
        7 ≤ (1 + 3 ^ n.factorization 3) / 4 ∧ (1 + 3 ^ n.factorization 3) / 4 ∣ n) ∨
     (Even (n.factorization 3) ∧ 4 ≤ n.factorization 3 ∧ (1 + 3 ^ n.factorization 3) % 4 = 2 ∧
        41 ≤ (1 + 3 ^ n.factorization 3) / 2 ∧ (1 + 3 ^ n.factorization 3) / 2 ∣ n)) →
    a ≤ A₃

lemma pow_add_one_dvd_of_mul_odd {b d m : ℕ} (hm : Odd m) :
    b ^ d + 1 ∣ b ^ (d * m) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 hm
  simpa [pow_mul, one_pow] using h

lemma sum_val3_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 = n.factorization 3 := by
  have hprod := prod_eq_two_mul hn
  have h1 := congrArg (fun m => m.factorization 3) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h1
  exact h1

lemma odd_a_v3_eq_two_laws {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hv3 : n.factorization 3 = 2) (h5mem : 5 ∈ n.primeFactors)
    (ha_odd : Odd (padicValNat 2 n)) (hno27 : ¬ 27 ∣ 2 ^ padicValNat 2 n + 1) :
    ¬ 9 ∣ padicValNat 2 n ∧
    (3 ∣ padicValNat 2 n → Even (n.factorization 5) ∧
      ∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) ∧
    (Odd (n.factorization 5) → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 3 ∣ n.factorization 5) := by
  set a := padicValNat 2 n
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ a := by obtain ⟨k, hk⟩ := ha_odd; omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]; omega
  have hsum3 : ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 = 2 := by
    rw [sum_val3_eq hn, hv3]
  have hno9a : ¬ 9 ∣ a := by
    rintro ⟨m, hm⟩
    have hm_odd : Odd m := by
      obtain ⟨k, hk⟩ := ha_odd
      refine ⟨(m - 1) / 2, ?_⟩
      omega
    have h27 : 27 ∣ 2 ^ 9 + 1 := by decide
    have hd := pow_add_one_dvd_of_mul_odd (b := 2) (d := 9) hm_odd
    rw [← hm] at hd
    exact hno27 (h27.trans hd)
  have h3a_sat : 3 ∣ a → ∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r := by
    rintro ⟨m, hm⟩ r hr hr2 h3r
    have hm_odd : Odd m := by
      obtain ⟨k, hk⟩ := ha_odd
      refine ⟨(m - 1) / 2, ?_⟩
      omega
    have h9_dvd : 3 ^ 2 ∣ 1 + 2 ^ a := by
      have h9 : 3 ^ 2 ∣ 2 ^ 3 + 1 := by decide
      have hd := pow_add_one_dvd_of_mul_odd (b := 2) (d := 3) hm_odd
      rw [← hm] at hd
      simpa [add_comm] using h9.trans hd
    have hv2_ge2 : 2 ≤ (1 + 2 ^ n.factorization 2).factorization 3 := by
      rw [hfac2]
      exact (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h9_dvd
    have hvr_ge1 : 1 ≤ (1 + r ^ n.factorization r).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by positivity) h3r
    have hsub : ({2, r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset
      (f := fun q => (1 + q ^ n.factorization q).factorization 3) hsub
    rw [Finset.sum_pair (Ne.symm hr2), hsum3] at hle
    omega
  have h3a_imp : 3 ∣ a → Even (n.factorization 5) ∧
      ∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r := by
    intro h3a
    refine ⟨?_, h3a_sat h3a⟩
    by_contra hnotEv
    have h5odd : Odd (n.factorization 5) := Nat.not_even_iff_odd.mp hnotEv
    have h3_5 : 3 ∣ 1 + 5 ^ n.factorization 5 := by
      have hd := Odd.nat_add_dvd_pow_add_pow 5 1 h5odd
      have h36 : 3 ∣ 5 + 1 := by decide
      simpa [add_comm, one_pow] using h36.trans hd
    exact h3a_sat h3a 5 h5mem (by decide) h3_5
  have h5odd_imp : Odd (n.factorization 5) → ¬ 3 ∣ a ∧ ¬ 3 ∣ n.factorization 5 := by
    intro h5odd
    refine ⟨fun h3a => (Nat.not_even_iff_odd.mpr h5odd) (h3a_imp h3a).1, ?_⟩
    rintro ⟨m, hm⟩
    have hm_odd : Odd m := by
      obtain ⟨k, hk⟩ := h5odd
      refine ⟨(m - 1) / 2, ?_⟩
      omega
    have h9_5 : 3 ^ 2 ∣ 1 + 5 ^ n.factorization 5 := by
      have h9 : 3 ^ 2 ∣ 5 ^ 3 + 1 := by decide
      have hd := pow_add_one_dvd_of_mul_odd (b := 5) (d := 3) hm_odd
      rw [← hm] at hd
      simpa [add_comm] using h9.trans hd
    have hv5_ge2 : 2 ≤ (1 + 5 ^ n.factorization 5).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h9_5
    have h3_2 : 3 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [hfac2]
      have hd := Odd.nat_add_dvd_pow_add_pow 2 1 ha_odd
      simpa [add_comm, one_pow] using hd
    have hv2_ge1 : 1 ≤ (1 + 2 ^ n.factorization 2).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by positivity) h3_2
    have hsub : ({2, 5} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset
      (f := fun q => (1 + q ^ n.factorization q).factorization 3) hsub
    rw [Finset.sum_pair (by decide), hsum3] at hle
    omega
  exact ⟨hno9a, h3a_imp, h5odd_imp⟩

lemma even_a_v3_eq_two_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hv3 : n.factorization 3 = 2) (ha_ev : Even (padicValNat 2 n)) :
    ∑ q ∈ n.primeFactors.filter (fun q => 5 ≤ q),
      (1 + q ^ n.factorization q).factorization 3 = 2 := by
  have hsum3 : ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 = 2 := by
    rw [sum_val3_eq hn, hv3]
  rw [← hsum3]
  refine Finset.sum_filter_of_ne fun q hq hne => ?_
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    apply hne
    have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfac2]
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨m, hm⟩ := ha_ev
    have hmod : (2 ^ (m + m)) % 3 = 1 := by
      have hsq : (2 ^ 2 : ℕ) % 3 = 1 := by decide
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; decide
    rw [hm]; omega
  have hq_ne3 : q ≠ 3 := by
    rintro rfl
    apply hne
    rw [hv3]
    exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hq_ne4 : q ≠ 4 := by rintro rfl; exact absurd hqP (by decide)
  have := hqP.two_le
  omega

lemma high_v3_cofactor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3mem : 3 ∈ n.primeFactors) (hv3 : 3 ≤ n.factorization 3) :
    (Odd (n.factorization 3) ∧ 4 ∣ 1 + 3 ^ n.factorization 3 ∧
      7 ≤ (1 + 3 ^ n.factorization 3) / 4 ∧ (1 + 3 ^ n.factorization 3) / 4 ∣ n) ∨
    (Even (n.factorization 3) ∧ 4 ≤ n.factorization 3 ∧ (1 + 3 ^ n.factorization 3) % 4 = 2 ∧
      41 ≤ (1 + 3 ^ n.factorization 3) / 2 ∧ (1 + 3 ^ n.factorization 3) / 2 ∣ n) := by
  have hprod := prod_eq_two_mul hn
  have h13_dvd_2n : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h3mem
  rcases Nat.even_or_odd (n.factorization 3) with hev | hodd
  · right
    obtain ⟨m, hm⟩ := hev
    have hv4 : 4 ≤ n.factorization 3 := by omega
    have hpow81 : 81 ≤ 3 ^ n.factorization 3 := by
      calc 81 = 3 ^ 4 := by decide
        _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) hv4
    have hmod4 : (1 + 3 ^ n.factorization 3) % 4 = 2 := by
      have hsq : (3 ^ 2 : ℕ) % 4 = 1 := by decide
      have hpow1 : (3 ^ (m + m)) % 4 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; decide
      rw [hm]; omega
    have hhalf_dvd : (1 + 3 ^ n.factorization 3) / 2 ∣ n := by
      have h2eq : 2 * ((1 + 3 ^ n.factorization 3) / 2) = 1 + 3 ^ n.factorization 3 := by omega
      rw [← h2eq] at h13_dvd_2n
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h13_dvd_2n
    exact ⟨⟨m, hm⟩, hv4, hmod4, by omega, hhalf_dvd⟩
  · left
    have hpow27 : 27 ≤ 3 ^ n.factorization 3 := by
      calc 27 = 3 ^ 3 := by decide
        _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) hv3
    have h4dvd : 4 ∣ 1 + 3 ^ n.factorization 3 := by
      obtain ⟨k, hk⟩ := hodd
      have hsq : (3 ^ 2 : ℕ) % 4 = 1 := by decide
      have hpow3 : (3 ^ (2 * k + 1) : ℕ) % 4 = 3 := by
        rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow]; decide
      rw [hk]
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow3])
    have hq_dvd : (1 + 3 ^ n.factorization 3) / 4 ∣ n := by
      have h4eq : 2 * (2 * ((1 + 3 ^ n.factorization 3) / 4)) = 1 + 3 ^ n.factorization 3 := by omega
      rw [← h4eq] at h13_dvd_2n
      have hd2 := (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h13_dvd_2n
      exact (dvd_mul_left _ 2).trans hd2
    exact ⟨hodd, h4dvd, by omega, hq_dvd⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2.H1 := by
  rintro ⟨A₁, h1⟩ ⟨A₂, h2⟩ ⟨A₃, h3⟩
  refine ⟨max (max A₁ A₂) A₃, fun n hn h3mem hv3 ha1 hseed _hev_sup hv3_eq2 => ?_⟩
  by_cases h3eq2 : n.factorization 3 = 2
  · obtain ⟨h5mem, hno27, hsat5⟩ := hv3_eq2 h3eq2
    rcases Nat.even_or_odd (padicValNat 2 n) with ha_ev | ha_odd
    · have ha2 : 2 ≤ padicValNat 2 n := by obtain ⟨m, hm⟩ := ha_ev; omega
      have hsum := even_a_v3_eq_two_sum hn h3eq2 ha_ev
      exact (h2 n hn h3mem h3eq2 h5mem ha2 ha_ev hseed hsum).trans
        ((le_max_right A₁ A₂).trans (le_max_left _ _))
    · obtain ⟨hno9a, h3a_imp, h5odd_imp⟩ := odd_a_v3_eq_two_laws hn h3eq2 h5mem ha_odd hno27
      have h5full : Odd (n.factorization 5) → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 3 ∣ n.factorization 5 ∧
          ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → ¬ 3 ∣ 1 + r ^ n.factorization r :=
        fun h5o => ⟨(h5odd_imp h5o).1, (h5odd_imp h5o).2, hsat5 ha_odd h5o⟩
      exact (h1 n hn h3mem h3eq2 h5mem ha1 ha_odd hno9a hseed hno27 h3a_imp h5full).trans
        ((le_max_left A₁ A₂).trans (le_max_left _ _))
  · have hv3_ge3 : 3 ≤ n.factorization 3 := by omega
    have hcof := high_v3_cofactor hn h3mem hv3_ge3
    exact (h3 n hn h3mem hv3_ge3 ha1 hseed hcof).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R1
