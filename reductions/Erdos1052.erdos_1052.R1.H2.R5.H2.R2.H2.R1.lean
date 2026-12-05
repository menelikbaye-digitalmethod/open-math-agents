import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2
import Mathlib

/-!
# Mod-15 Congruence Laws, `p = 7` vs `31 ≤ p` Split, and Forced `8 ∣ a` (`R1.H2.R5.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2.H2` (higher Mersenne bottom `7 ≤ p = 2 ^ c - 1`,
`3 ≤ c`, `Odd c`, `4 ∣ a`, `¬ 3 ∣ n`, `¬ 5 ∣ n`) by proving unconditionally:

1. **Global mod-15 congruence & exponent-obstruction laws (`mod15_structural_laws`)**:
   - Every simple odd prime factor `q ∣ n` satisfies `q % 15 ∈ {1, 7, 13}`.
   - Every odd prime factor `q ∣ n` with `q % 3 = 2` or `q % 5 = 4` has even exponent `2 ≤ v_q(n)`.
   - Every odd prime factor `q ∣ n` with `q % 5 = 2 ∨ q % 5 = 3` satisfies `n.factorization q % 4 ≠ 2`
     (since `5 ∣ 1 + q ^ (4 * m + 2)`).
2. **Primality of the Mersenne exponent (`mersenne_exp_prime`)**:
   `p = 2 ^ c - 1` prime forces `c.Prime`, so either `c = 3` (`p = 7`) or `5 ≤ c` (`31 ≤ p`).
3. **Forced `8 ∣ a` via `17`-exclusion when `31 ≤ p` (`eight_dvd_a_of_ge_31`)**:
   minimality of `p ≥ 31` excludes `17` from `n.primeFactors` (`¬ 17 ∣ n`). Because
   `17 = 2 ^ 4 + 1 ∣ 2 ^ (4 * (2 * m + 1)) + 1`, the hypothesis `4 ∣ a` and `2 ^ a + 1 ∣ n`
   exclude `a % 8 = 4`, unconditionally forcing `8 ∣ a` and `8 ≤ a`!

This splits `R1.H2.R5.H2.R2.H2` cleanly into `H1` (`p = 7`, `c = 3`) and `H2` (`31 ≤ p`, `5 ≤ c`,
`c.Prime`, `8 ∣ a`, `8 ≤ a`, `¬ 17 ∣ n`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1

open Finset

/-- Bottom Mersenne prime `p = 7` (`c = 3`, `4 ∣ a`, `¬ 3 ∣ n`, `¬ 5 ∣ n`), equipped with full
mod-15 simple-prime rigidity and mod-3 / mod-5 exponent obstructions. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → 7 ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≠ 2 → 7 ≤ q) →
    n.factorization 7 = 1 → 4 ≤ a → 4 ∣ a → 2 ^ a + 1 ∣ n →
    ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → (q % 3 = 2 ∨ q % 5 = 4) →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 ≠ 2) →
    a ≤ A₁

/-- Higher Mersenne bottom `31 ≤ p = 2 ^ c - 1` (`5 ≤ c`, `c.Prime`): minimality of `p ≥ 31`
excludes `17` from `n` and unconditionally upgrades `4 ∣ a` to `8 ∣ a` (`8 ≤ a`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → p ∈ n.primeFactors → 31 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c →
    5 ≤ c → c.Prime → c ≤ a → 8 ≤ a → 8 ∣ a → 2 ^ a + 1 ∣ n →
    ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 17 ∣ n →
    (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → (q % 3 = 2 ∨ q % 5 = 4) →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 ≠ 2) →
    a ≤ A₂

lemma mod15_structural_laws {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hno3 : ¬ 3 ∣ n) (hno5 : ¬ 5 ∣ n)
    (hno35 : ∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) :
    (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → (q % 3 = 2 ∨ q % 5 = 4) →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q) ∧
    (∀ q ∈ n.primeFactors, q ≠ 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 ≠ 2) := by
  have h1 : ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13 := by
    intro q hq _ hfac
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hq_ne3 : q ≠ 3 := fun h => hno3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq_ne5 : q ≠ 5 := fun h => hno5 (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hnd3 : ¬ 3 ∣ q := fun hd => hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp hd).symm
    have hnd5 : ¬ 5 ∣ q := fun hd => hq_ne5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hqP).mp hd).symm
    have h30 : q % 3 ≠ 0 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)
    have h50 : q % 5 ≠ 0 := fun h => hnd5 (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨h3f, h5f⟩ := hno35 q hq
    rw [hfac, pow_one] at h3f h5f
    have h32 : q % 3 ≠ 2 := fun h => h3f (by omega)
    have h54 : q % 5 ≠ 4 := fun h => h5f (by omega)
    omega
  have h2 : ∀ q ∈ n.primeFactors, q ≠ 2 → (q % 3 = 2 ∨ q % 5 = 4) →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q := by
    intro q hq _ hmod
    have hqP := Nat.prime_of_mem_primeFactors hq
    have he_pos : 1 ≤ n.factorization q :=
      hqP.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have he_ev : Even (n.factorization q) := by
      by_contra hnotEv
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnotEv
      obtain ⟨h3f, h5f⟩ := hno35 q hq
      rcases hmod with hm3 | hm5
      · have hsq : q ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hm3]
        have hpow : q ^ (2 * k + 1) % 3 = 2 := by
          rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hm3]; decide
        exact h3f (by rw [hk]; exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow]))
      · have hsq : q ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hm5]
        have hpow : q ^ (2 * k + 1) % 5 = 4 := by
          rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hm5]; decide
        exact h5f (by rw [hk]; exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow]))
    obtain ⟨m, hm⟩ := he_ev
    exact ⟨⟨m, hm⟩, by omega⟩
  have h3 : ∀ q ∈ n.primeFactors, q ≠ 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 ≠ 2 := by
    intro q hq _ hmod h42
    have h5f := (hno35 q hq).2
    have heq : n.factorization q = 4 * (n.factorization q / 4) + 2 := by omega
    have hsq4 : q ^ 2 % 5 = 4 := by
      rcases hmod with h | h <;> rw [sq, Nat.mul_mod, h]
    have hq4 : q ^ 4 % 5 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Nat.pow_mod, hsq4]
    have hpow : q ^ n.factorization q % 5 = 4 := by
      rw [heq, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hq4, one_pow, hsq4]; decide
    exact h5f (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow]))
  exact ⟨h1, h2, h3⟩

lemma eight_dvd_a_of_no17 {a n : ℕ} (h4a : 4 ∣ a) (hseed : 2 ^ a + 1 ∣ n) (hno17 : ¬ 17 ∣ n) :
    8 ∣ a := by
  obtain ⟨m, hm⟩ := h4a
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm_odd
  · exact ⟨k, by omega⟩
  · exfalso
    have h17 : 17 ∣ 2 ^ 4 + 1 := by decide
    have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 4) 1 hm_odd
    simp only [← pow_mul, one_pow] at hd
    rw [← hm] at hd
    exact hno17 ((h17.trans hd).trans hseed)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2.H2 := by
  rintro ⟨A₁, h1⟩ ⟨A₂, h2⟩
  refine ⟨max A₁ A₂, fun n p c hn hsq hp hp7 hmin hvp hpc hc3 hc_odd hca h4a hno3 hno5 hno35 => ?_⟩
  set a := padicValNat 2 n
  have ha4 : 4 ≤ a := by obtain ⟨m, hm⟩ := h4a; omega
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]; omega
  have hseed_2n : 2 ^ a + 1 ∣ 2 * n := by
    rw [← hprod, ← hfac2, add_comm]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
  have hseed_odd : Odd (2 ^ a + 1) := ⟨2 ^ (a - 1), by
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]⟩
  have hseed : 2 ^ a + 1 ∣ n := hseed_odd.coprime_two_right.dvd_of_dvd_mul_left hseed_2n
  obtain ⟨hm15, hmev, hm42⟩ := mod15_structural_laws hn hno3 hno5 hno35
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hc_pr : c.Prime := by
    have hmers : p = 2 ^ c - 1 := by omega
    rw [hmers] at hp_pr
    exact Nat.Prime.of_mersenne hp_pr
  by_cases hc_eq3 : c = 3
  · subst c
    have hp_eq7 : p = 7 := by omega
    subst p
    exact (h1 n hn hsq hp hmin hvp ha4 h4a hseed hno3 hno5 hm15 hmev hm42).trans (le_max_left _ _)
  · have hc5 : 5 ≤ c := by obtain ⟨k, hk⟩ := hc_odd; omega
    have hp31 : 31 ≤ p := by
      have : 2 ^ 5 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc5
      omega
    have hno17 : ¬ 17 ∣ n := fun h17 => by
      have h17mem : 17 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, h17, hn.2.ne'⟩
      have hle := hmin 17 h17mem (by decide)
      omega
    have h8a : 8 ∣ a := eight_dvd_a_of_no17 h4a hseed hno17
    have ha8 : 8 ≤ a := by obtain ⟨m, hm⟩ := h8a; omega
    exact (h2 n p c hn hsq hp hp31 hmin hvp hpc hc5 hc_pr hca ha8 h8a hseed hno3 hno5 hno17
      hm15 hmev hm42).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1
