import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2

/-!
# Ternary supplier vs `3`-free `mod 24` seed dichotomy (`73 ≤ q ∨ q ^ 2 ∣ n`) (`Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H4.R2.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H4` (`4 ∣ a` branch with `32 / 17` odd
abundancy lower bound) into two hypotheses `H1` (`3 ∣ n`) and `H2` (`¬ 3 ∣ n`) by proving
unconditionally inside `main`:

1. **Ternary-present branch `H1` (`3 ∣ n`)**:
   Since `¬ 3 ∣ 2 ^ a + 1` and `Nat.Coprime 3 (1 + 3 ^ e_3)`, the full ternary prime power
   `3 ^ n.factorization 3` must divide `∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ e_p)`,
   forcing an odd prime `r ∈ (n.primeFactors.erase 2).erase 3` with `r % 3 = 2`,
   `Odd (n.factorization r)`, and `3 ∣ 1 + r ^ n.factorization r`.
2. **Ternary-free branch `H2` (`¬ 3 ∣ n`)**:
   Every `p ∈ n.primeFactors.erase 2` satisfies `¬ 3 ∣ 1 + p ^ n.factorization p`, hence
   `p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (n.factorization p) ∧ 2 ≤ n.factorization p)`. Combining this
   with `q % 8 = 1` for every prime `q ∣ 2 ^ a + 1` proves that every seed prime divisor satisfies
   either `q % 24 = 1 ∧ 73 ≤ q` (since `1, 25, 49` are composite) or
   `q % 24 = 17 ∧ Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧ q ^ 2 ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

lemma two_mem_pf {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ padicValNat 2 n) : 2 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
  by_contra h
  rw [padicValNat.eq_zero_of_not_dvd h] at ha
  omega

lemma fact_pos_of_mem_pf {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have h := (Nat.support_factorization n) ▸ hp
  have hne := Finsupp.mem_support_iff.mp h
  omega

lemma mod_three_pow_even_two_mod_three {p k : ℕ} (hp2 : p % 3 = 2) : (p ^ 2) ^ k % 3 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hp_sq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp2]
    rw [pow_succ, Nat.mul_mod, ih, hp_sq]

lemma three_supplier_of_three_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) (hnot3_seed : ¬ 3 ∣ 2 ^ padicValNat 2 n + 1) (h3n : 3 ∣ n) :
    3 ∈ n.primeFactors.erase 2 ∧
    3 ^ n.factorization 3 ∣
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p)) ∧
    ∃ r ∈ (n.primeFactors.erase 2).erase 3,
      r % 3 = 2 ∧ Odd (n.factorization r) ∧ 3 ∣ 1 + r ^ n.factorization r := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem := two_mem_pf hn0 ha1
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have h3O : 3 ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide, h3pf⟩
  have he3_pos : 1 ≤ n.factorization 3 := fact_pos_of_mem_pf h3pf
  have hbal := prod_eq_two_mul hn
  have h3pow_n : 3 ^ n.factorization 3 ∣ n :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have h3pow_lhs : 3 ^ n.factorization 3 ∣
      (1 + 2 ^ padicValNat 2 n) *
        ((1 + 3 ^ n.factorization 3) *
          ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p)) := by
    have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ padicValNat 2 n) *
          ((1 + 3 ^ n.factorization 3) *
            ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p)) := by
      rw [← mul_prod_erase _ _ h2mem, ← mul_prod_erase _ _ h3O,
        Nat.factorization_def n Nat.prime_two]
    rw [← hsplit, hbal]
    exact dvd_mul_of_dvd_right h3pow_n 2
  have hcop_seed : Nat.Coprime (3 ^ n.factorization 3) (1 + 2 ^ padicValNat 2 n) := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr ?_).pow_left
    rwa [add_comm]
  have hcop_self3 : Nat.Coprime (3 ^ n.factorization 3) (1 + 3 ^ n.factorization 3) := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr ?_).pow_left
    intro hd
    have h3_pow : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by omega)
    have h3_1 : 3 ∣ 1 := (Nat.dvd_add_left h3_pow).mp hd
    omega
  have hdvd_rest : 3 ^ n.factorization 3 ∣
      ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) :=
    hcop_self3.dvd_of_dvd_mul_left (hcop_seed.dvd_of_dvd_mul_left h3pow_lhs)
  have h3_dvd_rest : 3 ∣ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) :=
    (dvd_pow_self 3 (by omega)).trans hdvd_rest
  obtain ⟨r, hr_mem, hr_dvd⟩ :=
    (Nat.Prime.prime Nat.prime_three |>.dvd_finsetProd_iff _).mp h3_dvd_rest
  obtain ⟨hr3, hrO⟩ := mem_erase.mp hr_mem
  obtain ⟨hr2, hrpf⟩ := mem_erase.mp hrO
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrpf
  have hrmod3_ne0 : r % 3 ≠ 0 := by
    intro hm0
    have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero hm0
    exact hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h3r).symm
  have hrmod2 : r % 3 = 2 := by
    by_contra hne2
    have hr1 : r % 3 = 1 := by omega
    have hrpow1 : ∀ m : ℕ, r ^ m % 3 = 1 := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih => rw [pow_succ, Nat.mul_mod, ih, hr1]
    have hmod0 : (1 + r ^ n.factorization r) % 3 = 0 := Nat.mod_eq_zero_of_dvd hr_dvd
    rw [Nat.add_mod, hrpow1] at hmod0
    norm_num at hmod0
  have hrodd_exp : Odd (n.factorization r) := by
    by_contra hnot_odd
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot_odd
    have h2k : k + k = 2 * k := by ring
    have hmod0 : (1 + r ^ n.factorization r) % 3 = 0 := Nat.mod_eq_zero_of_dvd hr_dvd
    rw [hk, h2k, pow_mul, Nat.add_mod, mod_three_pow_even_two_mod_three hrmod2] at hmod0
    norm_num at hmod0
  exact ⟨h3O, hdvd_rest, ⟨r, hr_mem, hrmod2, hrodd_exp, hr_dvd⟩⟩

lemma mod24_seed_dichotomy_of_not_three_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hnot3n : ¬ 3 ∣ n)
    (hq8 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1)
    (hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2) :
    (∀ p ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + p ^ n.factorization p) ∧
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      (q % 24 = 1 ∧ 73 ≤ q) ∨
      (q % 24 = 17 ∧ Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧ q ^ 2 ∣ n)) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal := prod_eq_two_mul hn
  have hno3_comp : ∀ p ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp hd3
    have hp_pf : p ∈ n.primeFactors := (mem_erase.mp hp).2
    have h3_2n : 3 ∣ 2 * n := by
      rw [← hbal]
      exact hd3.trans (dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp_pf)
    exact hnot3n ((Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) h3_2n))
  refine ⟨hno3_comp, fun q hqp hq_seed => ?_⟩
  have hq_mod8 : q % 8 = 1 := hq8 q hqp hq_seed
  have hq_O : q ∈ n.primeFactors.erase 2 :=
    hsub (Nat.mem_primeFactors.mpr ⟨hqp, hq_seed, by positivity⟩)
  have hq_pf : q ∈ n.primeFactors := (mem_erase.mp hq_O).2
  have hq_ne3 : q ≠ 3 := fun heq => hnot3n (heq ▸ Nat.dvd_of_mem_primeFactors hq_pf)
  have hq_mod3_ne0 : q % 3 ≠ 0 := fun hm0 =>
    hq_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero hm0)).symm
  have hq_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq_cases with hq3_1 | hq3_2
  · left
    have hq24 : q % 24 = 1 := by omega
    refine ⟨hq24, ?_⟩
    by_contra hlt73
    have hcand : q = 1 ∨ q = 25 ∨ q = 49 := by omega
    rcases hcand with rfl | rfl | rfl <;> norm_num at hqp
  · right
    have hq24 : q % 24 = 17 := by omega
    have hnot_odd_e : ¬ Odd (n.factorization q) := by
      rintro ⟨k, hk⟩
      apply hno3_comp q hq_O
      have hmod : (1 + q ^ (2 * k + 1)) % 3 = 0 := by
        rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, mod_three_pow_even_two_mod_three hq3_2, hq3_2]
      rw [hk]
      exact Nat.dvd_of_mod_eq_zero hmod
    have hev : Even (n.factorization q) := Nat.not_odd_iff_even.mp hnot_odd_e
    have he1 : 1 ≤ n.factorization q := fact_pos_of_mem_pf hq_pf
    have he2 : 2 ≤ n.factorization q := by
      obtain ⟨k, hk⟩ := hev
      omega
    have hqsq : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn0).mpr he2
    exact ⟨hq24, hev, he2, hqsq⟩

/-- Ternary-present branch (`3 ∣ n`): `3 ^ v_3(n)` divides the remaining odd unitary product and
forces an odd-exponent `2 mod 3` supplier `r ∈ (n.primeFactors.erase 2).erase 3`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n → 3 ∣ n →
    3 ∈ n.primeFactors.erase 2 →
    3 ^ n.factorization 3 ∣
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p)) →
    (∃ r ∈ (n.primeFactors.erase 2).erase 3,
      r % 3 = 2 ∧ Odd (n.factorization r) ∧ 3 ∣ 1 + r ^ n.factorization r) →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n ≤ A

/-- Ternary-free branch (`¬ 3 ∣ n`): every odd component avoids `3`, and every prime divisor
`q ∣ 2 ^ a + 1` satisfies `(q % 24 = 1 ∧ 73 ≤ q) ∨ (q % 24 = 17 ∧ Even (v_q(n)) ∧ q ^ 2 ∣ n)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors.erase 2, ¬ 3 ∣ 1 + p ^ n.factorization p) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      (q % 24 = 1 ∧ 73 ≤ q) ∨
      (q % 24 = 17 ∧ Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧ q ^ 2 ∣ n)) →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (∃ q ∈ n.primeFactors.erase 2, 17 ≤ q ∧ q ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n % 8 = 4 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hnsq ha1 h4a hnot3 hnot5 hq8 h32 hsub hcard hq17 hmod8 => ?_⟩
  by_cases h3n : 3 ∣ n
  · obtain ⟨h3O, h3pow, hexr⟩ := three_supplier_of_three_dvd hn ha1 hnot3 h3n
    exact (h1 n hn hnsq ha1 h4a h3n h3O h3pow hexr hnot3 hnot5 hq8 h32 hsub hcard hq17 hmod8).trans
      (le_max_left _ _)
  · obtain ⟨hno3_comp, hseed24⟩ := mod24_seed_dichotomy_of_not_three_dvd hn h3n hq8 hsub
    exact (h2 n hn hnsq ha1 h4a h3n hno3_comp hseed24 hnot3 hnot5 hq8 h32 hsub hcard hq17 hmod8).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3_H4_R2_H2_R1
