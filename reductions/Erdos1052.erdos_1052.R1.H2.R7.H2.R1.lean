import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R7

-- Reduction Erdos1052.erdos_1052.R1.H2.R7.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R7.H2
-- Credit: @TheBarLab

/-!
# Odd-Part `2^a + 1` Divisibility, Catalan Prime `r ≥ 5`, and `v₂` Parity Dichotomy (`R1.H2.R7.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R7.H2` (`3 ∣ n`, non-squarefree odd part, exact 2-adic
balance, `1 + 3 ^ v₃(n) ∣ 2 * n`) by proving unconditionally:

1. **Exact odd-part divisibility (`two_pow_add_one_dvd_odd_part`)**:
   For every unitary perfect `n` with `a = padicValNat 2 n ≥ 1`, `2 ^ a + 1 ∣ n / 2 ^ a`.
2. **Mod-3 parity law for `1 + 2 ^ a`**: `Odd a → 3 ∣ 1 + 2 ^ a`, whereas `Even a → ¬ 3 ∣ 1 + 2 ^ a`.
3. **Small-`v₂` elimination (`a ≤ 3`) and Catalan prime supplier (`H1`)**:
   For `4 ≤ a`, `H1` produces a prime `r ≥ 5` with `r ∣ 2 ^ a + 1`, forcing
   `r ∈ (n.primeFactors.erase 2).erase 3` in both the odd-`a` (`5 ≤ a`, `H2`) and even-`a`
   (`4 ≤ a`, `H3`) branches.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H2_R1

open scoped BigOperators
open Finset

/-- Catalan/Mihăilescu `(2, 3)` prime supplier: for every `a ≥ 4`, `2 ^ a + 1` has a prime divisor
`r > 3`. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2 ^ a + 1

/-- Odd-`v₂` ternary non-squarefree branch (`5 ≤ a` odd, `3 ∣ 1 + 2 ^ a`, `2 ^ a + 1 ∣ n / 2 ^ a`,
forced Catalan prime `r ≥ 5` dividing `2 ^ a + 1` in `(n.primeFactors.erase 2).erase 3`). -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → 3 ∣ n → 5 ≤ a → Odd a → 3 ∣ 1 + 2 ^ a →
    (2 ^ a + 1) ∣ n / 2 ^ a →
    (∃ r ∈ (n.primeFactors.erase 2).erase 3, 5 ≤ r ∧ r ∣ 2 ^ a + 1) →
    1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card →
    a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    1 + 3 ^ n.factorization 3 ∣ 2 * n →
    a ≤ A₁

/-- Even-`v₂` ternary non-squarefree branch (`4 ≤ a` even, `¬ 3 ∣ 1 + 2 ^ a`,
`2 ^ a + 1 ∣ n / 2 ^ a`, forced Catalan prime `r ≥ 5` dividing `2 ^ a + 1` in
`(n.primeFactors.erase 2).erase 3`). -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → 3 ∣ n → 4 ≤ a → Even a → ¬ 3 ∣ 1 + 2 ^ a →
    (2 ^ a + 1) ∣ n / 2 ^ a →
    (∃ r ∈ (n.primeFactors.erase 2).erase 3, 5 ≤ r ∧ r ∣ 2 ^ a + 1) →
    1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card →
    a + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    1 + 3 ^ n.factorization 3 ∣ 2 * n →
    a ≤ A₂

lemma two_pow_add_one_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  set a := padicValNat 2 n
  have hn_pos : 0 < n := hn.2
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn_pos.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn_pos.ne'⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hterm_dvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hdvd_2n : 2 ^ a + 1 ∣ 2 * n := by
    rw [hfac2, add_comm] at hterm_dvd
    exact hterm_dvd
  have hsplit : 2 * n = 2 ^ (a + 1) * (n / 2 ^ a) := by
    have hdiv : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' pow_padicValNat_dvd
    calc 2 * n = 2 * (2 ^ a * (n / 2 ^ a)) := by rw [hdiv]
      _ = 2 ^ (a + 1) * (n / 2 ^ a) := by rw [pow_succ']; ring
  rw [hsplit] at hdvd_2n
  have hcop2 : Nat.Coprime (2 ^ a + 1) 2 := by
    rw [Nat.coprime_comm]
    refine Nat.prime_two.coprime_iff_not_dvd.mpr ?_
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h
    omega
  exact (hcop2.pow_right (a + 1)).dvd_of_dvd_mul_left hdvd_2n

lemma pow_mod_three_eq_one_of_mod_one {p k : ℕ} (hp : p % 3 = 1) : p ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]

lemma two_pow_even_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  have hsq : (2 ^ 2) % 3 = 1 := by decide
  rw [pow_mul]
  exact pow_mod_three_eq_one_of_mod_one hsq

lemma three_dvd_one_add_two_pow_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 1 + 2 ^ a := by
  obtain ⟨m, rfl⟩ := ha
  have h : 2 ^ (2 * m + 1) % 3 = 2 := by
    rw [pow_succ, Nat.mul_mod, two_pow_even_mod_three]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h]

lemma not_three_dvd_one_add_two_pow_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 1 + 2 ^ a := by
  obtain ⟨m, rfl⟩ := ha
  rw [← two_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_even_mod_three]
  decide

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R7.H2 := by
  rintro hcat ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max 3 (max A₁ A₂), fun n hn hnsq h3n ha1 hR2 hbal2 h3div => ?_⟩
  set a := padicValNat 2 n
  by_cases ha4 : 4 ≤ a
  · have h2a : 2 ^ a + 1 ∣ n / 2 ^ a := two_pow_add_one_dvd_odd_part hn ha1
    obtain ⟨r, hrp, hr3, hrdvd⟩ := hcat a ha4
    have hr5 : 5 ≤ r := by
      have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
      omega
    have hrdvd_n : r ∣ n := hrdvd.trans (h2a.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd))
    have hrmem : r ∈ (n.primeFactors.erase 2).erase 3 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
        Nat.mem_primeFactors.mpr ⟨hrp, hrdvd_n, hn.2.ne'⟩⟩⟩
    have hex_r : ∃ r ∈ (n.primeFactors.erase 2).erase 3, 5 ≤ r ∧ r ∣ 2 ^ a + 1 :=
      ⟨r, hrmem, hr5, hrdvd⟩
    rcases Nat.even_or_odd a with hev | hodd
    · have hnd3 : ¬ 3 ∣ 1 + 2 ^ a := not_three_dvd_one_add_two_pow_of_even hev
      exact (hA₂ n hn hnsq h3n ha4 hev hnd3 h2a hex_r hR2 hbal2 h3div).trans
        ((le_max_right A₁ A₂).trans (le_max_right 3 _))
    · have ha5 : 5 ≤ a := by obtain ⟨k, hk⟩ := hodd; omega
      have h3dvd : 3 ∣ 1 + 2 ^ a := three_dvd_one_add_two_pow_of_odd hodd
      exact (hA₁ n hn hnsq h3n ha5 hodd h3dvd h2a hex_r hR2 hbal2 h3div).trans
        ((le_max_left A₁ A₂).trans (le_max_right 3 _))
  · exact (by omega : a ≤ 3).trans (le_max_left 3 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H2_R1
