import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R7

-- Reduction Erdos1052.erdos_1052.R1.H2.R7.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R7.H3
-- Credit: @TheBarLab

/-!
# Mod-4 Dichotomy in the `3`-Free Non-Squarefree Branch: Forced `25 ∣ n` with Even `v₅(n)` vs Catalan Prime `r ≥ 7` (`R1.H2.R7.H3.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R7.H3` (`¬ 3 ∣ n`, `a = padicValNat 2 n` even, `16 ≤ a`,
simple primes `p ∈ S₁(n)` satisfy `7 ≤ p ∧ p % 6 = 1`, repeated primes `q ∈ R₂(n)` satisfy
`5 ≤ q ∧ (q % 3 = 2 → v_q(n) % 2 = 0)`) by proving unconditionally:

1. **Exact odd-part divisibility**: `2 ^ a + 1 ∣ n / 2 ^ a`.
2. **`a % 4 = 2` forces `25 ∣ n` and even `v₅(n)`**:
   `a % 4 = 2` gives `5 ∣ 2 ^ a + 1 ∣ n`, so `5 ∈ n.primeFactors`; since every simple odd prime
   in `S₁(n)` satisfies `7 ≤ p`, `5` cannot have valuation `1`, forcing `2 ≤ n.factorization 5`,
   `5 ∈ R₂(n)`, `n.factorization 5 % 2 = 0` (from `5 % 3 = 2`), and `25 ∣ n` (`H2`).
3. **`4 ∣ a` forces a Catalan prime `r ≥ 7` dividing `2 ^ a + 1`**:
   `4 ∣ a` gives `¬ 5 ∣ 2 ^ a + 1`, so any Catalan prime `r > 3` dividing `2 ^ a + 1` from `H1`
   upgrades to `7 ≤ r` in `n.primeFactors` with `r ∣ 2 ^ a + 1` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H3_R1

open scoped BigOperators
open Finset

/-- Catalan/Mihăilescu `(2, 3)` prime supplier: for every `a ≥ 4`, `2 ^ a + 1` has a prime divisor
`r > 3`. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2 ^ a + 1

/-- `3`-free `a ≡ 2 (mod 4)` branch (`18 ≤ a`, `a % 4 = 2`, forced `25 ∣ n`, `2 ≤ v₅(n)`,
`v₅(n) % 2 = 0`, `5 ∣ 2 ^ a + 1`, `2 ^ a + 1 ∣ n / 2 ^ a`). -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → ¬ 3 ∣ n → 18 ≤ a → a % 4 = 2 →
    (2 ^ a + 1) ∣ n / 2 ^ a → 5 ∣ 2 ^ a + 1 →
    25 ∣ n → 2 ≤ n.factorization 5 → n.factorization 5 % 2 = 0 →
    1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p).factorization 2 ≤ a →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0)) →
    a ≤ A₁

/-- `3`-free `4 ∣ a` branch (`16 ≤ a`, `4 ∣ a`, `¬ 5 ∣ 2 ^ a + 1`, `2 ^ a + 1 ∣ n / 2 ^ a`,
forced Catalan prime `r ∈ n.primeFactors` with `7 ≤ r` and `r ∣ 2 ^ a + 1`). -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → ¬ 3 ∣ n → 16 ≤ a → 4 ∣ a →
    (2 ^ a + 1) ∣ n / 2 ^ a → ¬ 5 ∣ 2 ^ a + 1 →
    (∃ r ∈ n.primeFactors, 7 ≤ r ∧ r ∣ 2 ^ a + 1) →
    1 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p).factorization 2 ≤ a →
    (∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      7 ≤ p ∧ p % 6 = 1) →
    (∀ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      5 ≤ q ∧ (q % 3 = 2 → n.factorization q % 2 = 0)) →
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

lemma two_pow_four_mul_mod_five (m : ℕ) : 2 ^ (4 * m) % 5 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 ^ (4 * (m + 1)) = 2 ^ (4 * m) * 16 := by ring
    rw [h1, Nat.mul_mod, ih]

lemma five_dvd_of_mod_four_two {a : ℕ} (hmod : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hdiv : a = 4 * (a / 4) + 2 := by omega
  have h : 2 ^ a % 5 = 4 := by
    rw [hdiv, pow_add, Nat.mul_mod, two_pow_four_mul_mod_five]
    norm_num
  omega

lemma not_five_dvd_of_four_dvd {a : ℕ} (h4 : 4 ∣ a) : ¬ 5 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := h4
  have h := two_pow_four_mul_mod_five m
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R7.H3 := by
  rintro hcat ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, fun n hn hnsq hn3 haev ha16 hR2 hbud hS1 hR2prop => ?_⟩
  set a := padicValNat 2 n
  have h2a : 2 ^ a + 1 ∣ n / 2 ^ a := two_pow_add_one_dvd_odd_part hn (by omega)
  have hmod : a % 4 = 0 ∨ a % 4 = 2 := by omega
  rcases hmod with h0 | h2
  · have h4a : 4 ∣ a := Nat.dvd_of_mod_eq_zero h0
    have hnot5 : ¬ 5 ∣ 2 ^ a + 1 := not_five_dvd_of_four_dvd h4a
    obtain ⟨r, hrp, hr3, hrdvd⟩ := hcat a (by omega)
    have hr7 : 7 ≤ r := by
      have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hrp (by decide)
      have hne5 : r ≠ 5 := fun h => by subst h; exact hnot5 hrdvd
      have hne6 : r ≠ 6 := fun h => by subst h; exact absurd hrp (by decide)
      omega
    have hrdvd_n : r ∣ n := hrdvd.trans (h2a.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd))
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrdvd_n, hn.2.ne'⟩
    exact (hA₂ n hn hnsq hn3 ha16 h4a h2a hnot5 ⟨r, hrmem, hr7, hrdvd⟩ hR2 hbud hS1 hR2prop).trans
      (le_max_right _ _)
  · have ha18 : 18 ≤ a := by omega
    have h5dvd : 5 ∣ 2 ^ a + 1 := five_dvd_of_mod_four_two h2
    have h5dvd_n : 5 ∣ n := h5dvd.trans (h2a.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd))
    have h5mem : 5 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h5dvd_n, hn.2.ne'⟩
    have hv5_pos : 1 ≤ n.factorization 5 :=
      (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn.2.ne').mp h5dvd_n
    have hv5_ne1 : n.factorization 5 ≠ 1 := by
      intro h1
      have h5S1 : 5 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) :=
        Finset.mem_filter.mpr ⟨h5mem, by decide, h1⟩
      have h7 := (hS1 5 h5S1).1
      omega
    have hv5_ge2 : 2 ≤ n.factorization 5 := by omega
    have h5R2 : 5 ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q) :=
      Finset.mem_filter.mpr ⟨h5mem, by decide, hv5_ge2⟩
    have hv5_ev : n.factorization 5 % 2 = 0 := (hR2prop 5 h5R2).2 (by decide)
    have h25dvd : 25 ∣ n := by
      have hpow : 5 ^ 2 ∣ n := (Nat.pow_dvd_pow 5 hv5_ge2).trans (Nat.ordProj_dvd n 5)
      simpa using hpow
    exact (hA₁ n hn hnsq hn3 ha18 h2 h2a h5dvd h25dvd hv5_ge2 hv5_ev hR2 hbud hS1 hR2prop).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H3_R1
