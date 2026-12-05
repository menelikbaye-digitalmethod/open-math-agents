import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2
import Mathlib

/-!
# Mod-9 Valuation Split for Simple `2 (mod 3)` Prime Factors (`R4.H1.R3.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H2` by splitting the simple odd primes
`p ≡ 2 (mod 3)` dividing a unitary perfect number `n` according to `p % 9`:

1. **Exact valuation `1` for `p % 9 ≠ 8` (`val3_eq_one_of_mod3_eq_two_mod9_ne_eight`)**:
   when `p % 3 = 2` and `p % 9 ≠ 8`, `3 ∣ 1 + p` and `9 ∤ 1 + p`, so `(1 + p).factorization 3 = 1`.
   Hence the contribution of all such primes equals their cardinality.
2. **`9 ∣ n` forcing for `p % 9 = 8` (`nine_dvd_of_simple_mod9_eq_eight`)**:
   if any simple prime factor `p ∣ n` satisfies `p % 9 = 8`, then `9 ∣ 1 + p ∣ ∏ (1 + q^{v_q(n)}) = 2 * n`,
   forcing `9 ∣ n` (`2 ≤ n.factorization 3`). Consequently, whenever `n.factorization 3 ≤ 1`,
   the `p % 9 = 8` sum vanishes identically.

This splits `R4.H1.R3.H2.R2.H2` into:
- `H1`: uniform cardinality bound on simple odd primes `p ∣ n` with `p % 3 = 2 ∧ p % 9 ≠ 8`;
- `H2`: uniform 3-adic valuation bound on simple odd primes `p ∣ n` with `p % 9 = 8`, restricted
  to unitary perfect numbers satisfying `2 ≤ n.factorization 3` (`9 ∣ n`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H2_R1

open Finset
open scoped BigOperators

/-- Uniform cardinality bound on simple odd prime factors `p ∣ n` with `p % 3 = 2` and `p % 9 ≠ 8`
(each contributing exactly `1` to `v₃(n)`). -/
def H1 : Prop :=
  ∃ E₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2 ∧ p % 9 ≠ 8)).card ≤ E₁

/-- Uniform 3-adic valuation bound on simple odd prime factors `p ∣ n` with `p % 9 = 8`,
restricted to unitary perfect numbers with `2 ≤ n.factorization 3` (`9 ∣ n`). -/
def H2 : Prop :=
  ∃ E₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 9 = 8),
      (1 + p).factorization 3 ≤ E₂

lemma val3_eq_one_of_mod3_eq_two_mod9_ne_eight {p : ℕ} (h3 : p % 3 = 2) (h9 : p % 9 ≠ 8) :
    (1 + p).factorization 3 = 1 := by
  have hd3 : 3 ∣ 1 + p := by omega
  have hnd9 : ¬ 3 ^ 2 ∣ 1 + p := by omega
  have hge1 : 1 ≤ (1 + p).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by omega) hd3
  have hlt2 : ¬ 2 ≤ (1 + p).factorization 3 := fun h2 =>
    hnd9 ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr h2)
  omega

lemma nine_dvd_of_simple_mod9_eq_eight {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hfac : n.factorization p = 1) (h9 : p % 9 = 8) :
    2 ≤ n.factorization 3 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have h1p_dvd : 1 + p ∣ 2 * n := by
    rw [← hprod]
    have hd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa [hfac] using hd
  have h9_dvd_1p : 9 ∣ 1 + p := by omega
  have h9_dvd_2n : 9 ∣ 2 * n := h9_dvd_1p.trans h1p_dvd
  have h9_dvd_n : 3 ^ 2 ∣ n := by
    have hcop : Nat.Coprime 9 2 := by decide
    simpa [show (3 : ℕ) ^ 2 = 9 by decide] using hcop.dvd_of_dvd_mul_left h9_dvd_2n
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp h9_dvd_n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H2 := by
  rintro ⟨E₁, h1⟩ ⟨E₂, h2⟩
  refine ⟨E₁ + E₂, fun n hn => ?_⟩
  let S₂ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)
  let A := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2 ∧ p % 9 ≠ 8)
  let B := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 9 = 8)
  have hsplit : ∑ p ∈ S₂, (1 + p).factorization 3 =
      ∑ p ∈ A, (1 + p).factorization 3 + ∑ p ∈ B, (1 + p).factorization 3 := by
    have hA_eq : S₂.filter (fun p => p % 9 ≠ 8) = A := by
      ext p; simp only [S₂, A, Finset.mem_filter]; tauto
    have hB_eq : S₂.filter (fun p => ¬ p % 9 ≠ 8) = B := by
      ext p; simp only [S₂, B, Finset.mem_filter, not_not]; constructor
      · rintro ⟨⟨hm, h2, hf, _⟩, h9⟩; exact ⟨hm, h2, hf, h9⟩
      · rintro ⟨hm, h2, hf, h9⟩; exact ⟨⟨hm, h2, hf, by omega⟩, h9⟩
    rw [← hA_eq, ← hB_eq, Finset.sum_filter_add_sum_filter_not]
  have hsumA : ∑ p ∈ A, (1 + p).factorization 3 = A.card := by
    calc ∑ p ∈ A, (1 + p).factorization 3
        = ∑ _p ∈ A, 1 := Finset.sum_congr rfl fun p hp => by
          have h := (Finset.mem_filter.mp hp).2
          exact val3_eq_one_of_mod3_eq_two_mod9_ne_eight h.2.2.1 h.2.2.2
      _ = A.card := by simp
  have hB_bound : ∑ p ∈ B, (1 + p).factorization 3 ≤ E₂ := by
    by_cases hBne : B.Nonempty
    · obtain ⟨p, hpB⟩ := hBne
      obtain ⟨hp_mem, _, hp_fac, hp_9⟩ := Finset.mem_filter.mp hpB
      exact h2 n hn (nine_dvd_of_simple_mod9_eq_eight hn hp_mem hp_fac hp_9)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.sum_empty]
      exact Nat.zero_le E₂
  change ∑ p ∈ S₂, (1 + p).factorization 3 ≤ E₁ + E₂
  rw [hsplit, hsumA]
  exact Nat.add_le_add (h1 n hn) hB_bound

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H2_R1
