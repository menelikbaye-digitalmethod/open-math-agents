import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
# 4-way Fermat-class and source-q split for the isolated seed-prime product bound

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2` (bounding the product of
isolated simple seed primes above `B` by `C * 2^(a/2)` when every repeated prime in `2^a + 1` is at
most `B`) into four branches by `a mod 8` and whether the unique 3-source `q` equals `5`:
- Proves `q ∈ S` unconditionally (from `5 ≤ e(q)`), plus exact cutoff constraints from `hB`:
  - `H1`: `a % 4 = 2 ∧ q = 5` (`5 ∈ S`, `5 ≤ e(5)`, forced `13, 41 ∈ S, 29 ∈ S ∧ 113 ∈ S`, and `5 ≤ B` since `5 ∣ 2^a + 1`);
  - `H2`: `a % 4 = 2 ∧ q ≠ 5` (`5 ∈ S`, `Even (e(5))`, `5 ≤ B`, forced `13, 313, 41 = q ∨ 41 ∈ S`);
  - `H3`: `a % 8 = 4` (`17 ∈ S`, `Even (e(17))`, `17 ≤ B`, `q ≠ 17`, forced `41761, 241, 5, 29`);
  - `H4`: `8 ∣ a` (`8 ≤ a`, `a % 32 = 16 → 65537 ∈ S ∧ Even (e(65537)) ∧ 65537 ≤ B`, forced `97, 673, 257`).
-/

namespace Erdos1052H3H2H2R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul
  dvd_two_mul_of_src)

theorem factor_dvd_n {n p r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hrd : r ∣ 1 + p ^ d) : r ∣ n := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have h1 : r ∣ 1 + p ^ n.factorization p := hrd.trans (one_add_pow_dvd_of_odd_mul hmod)
  exact dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src h hppf h1)

theorem mem_S_of_ne_q {n q c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 2) (hcq : c ≠ q) (hcn : c ∣ n) :
    c ∈ S ∧ n.factorization c % 2 = 0 := by
  have hn : n ≠ 0 := h.2.ne'
  have hcpf : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcn, hn⟩
  have h1 := fact_pos hcpf
  have hev : n.factorization c % 2 = 0 := by
    by_contra ho
    exact hcq (huniq c hcpf hc3 (by omega))
  exact ⟨(hS c).mpr ⟨hc, hc2, (hc.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩, hev⟩

theorem eq_q_or_mem_S {n q c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (huniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 2) (hcn : c ∣ n) : c = q ∨ c ∈ S := by
  by_cases hcq : c = q
  · exact Or.inl hcq
  · exact Or.inr (mem_S_of_ne_q h hS huniq hc hc2 hc3 hcq hcn).1

theorem even_a_split {a : ℕ} (ha1 : 1 ≤ a) (hev : a % 2 = 0) :
    2 ≤ a ∧ (a % 4 = 2 ∨ a % 8 = 4 ∨ (8 ∣ a ∧ 8 ≤ a)) := by
  refine ⟨by omega, ?_⟩
  rcases (by omega : a % 8 = 2 ∨ a % 8 = 6 ∨ a % 8 = 4 ∨ a % 8 = 0) with h2 | h6 | h4 | h0
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr ⟨Nat.dvd_of_mod_eq_zero h0, by omega⟩)

theorem dvd_seed_of_mod {a d r : ℕ} (hmod : a % (2 * d) = d) (hrd : r ∣ 1 + 2 ^ d) :
    r ∣ 2 ^ a + 1 := by
  rw [add_comm]
  exact hrd.trans (one_add_pow_dvd_of_odd_mul hmod)

end Erdos1052H3H2H2R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 4 = 2 → 2 ≤ padicValNat 2 n →
    5 ∈ S → 5 ≤ B → 5 ≤ n.factorization 5 → n.factorization 5 % 2 = 1 →
    (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = 5) →
    (padicValNat 2 n % 12 = 6 → 13 ∣ n) → (padicValNat 2 n % 20 = 10 → 41 ∈ S ∧ 41 ≤ B) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B) →
    (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors with B < p ∧ p % 12 = 1 ∧
      n.factorization p = 1 ∧ (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z), p) ≤
        C * 2 ^ (padicValNat 2 n / 2)

def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 4 = 2 → 2 ≤ padicValNat 2 n →
    5 ∈ S → 5 ≤ B → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (∃ q ∈ S, q ≠ 5 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ 5 ≤ n.factorization q ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B) →
    (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors with B < p ∧ p % 12 = 1 ∧
      n.factorization p = 1 ∧ (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z), p) ≤
        C * 2 ^ (padicValNat 2 n / 2)

def H3 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → 4 ≤ padicValNat 2 n →
    17 ∈ S → 17 ≤ B → n.factorization 17 % 2 = 0 →
    (n.factorization 17 % 8 = 4 → 41761 ∣ n) → (padicValNat 2 n % 24 = 12 → 241 ∣ n) →
    (∃ q ∈ S, q ≠ 17 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ 5 ≤ n.factorization q ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B) →
    (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors with B < p ∧ p % 12 = 1 ∧
      n.factorization p = 1 ∧ (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z), p) ≤
        C * 2 ^ (padicValNat 2 n / 2)

def H4 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → 8 ∣ padicValNat 2 n → 8 ≤ padicValNat 2 n →
    (padicValNat 2 n % 48 = 24 → 97 ∣ n ∧ 673 ∣ n) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ n.factorization 65537 % 2 = 0 ∧ 65537 ≤ B) →
    (∃ q ∈ S, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ 5 ≤ n.factorization q ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → p ≤ B) →
    (∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors with B < p ∧ p % 12 = 1 ∧
      n.factorization p = 1 ∧ (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z), p) ≤
        C * 2 ^ (padicValNat 2 n / 2)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro f1 f2 f3 f4 B
  obtain ⟨C1, h1⟩ := f1 B
  obtain ⟨C2, h2⟩ := f2 B
  obtain ⟨C3, h3⟩ := f3 B
  obtain ⟨C4, h4⟩ := f4 B
  refine ⟨max (max C1 C2) (max C3 C4), fun n h S hS hc hna h3f hev hqex hsrc hB => ?_⟩
  obtain ⟨q, hqpf, hq3, hqo, hq9, _, hqe5, _, _, huniq, _, _, h17imp, h65imp, _⟩ := hqex
  have hn : n ≠ 0 := h.2.ne'
  have h2n : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn⟩
  have hf2 : n.factorization 2 = padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← hf2]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos h2pf
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
  have hq2 : q ≠ 2 := by rintro rfl; rw [hf2] at hqo; omega
  have hqS : q ∈ S := (hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
  obtain ⟨ha2, hsplit⟩ := Erdos1052H3H2H2R1.even_a_split ha1 hev
  rcases hsplit with ha4 | ha8 | ⟨h8d, h8le⟩
  · have h5seed : 5 ∣ 2 ^ padicValNat 2 n + 1 := Erdos1052H3H2H2R1.dvd_seed_of_mod (d := 2) ha4 (by norm_num)
    have h5n : 5 ∣ n := Erdos1052H3H2H2R1.factor_dvd_n (d := 2) h Nat.prime_two h2n
      (by norm_num) (by decide) (hf2 ▸ ha4) (by norm_num)
    have h12 : padicValNat 2 n % 12 = 6 → 13 ∣ n := fun hm =>
      Erdos1052H3H2H2R1.factor_dvd_n (d := 6) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
    by_cases hq5 : q = 5
    · subst hq5
      have h5B : 5 ≤ B := hB 5 hqS h5seed
      have h20 : padicValNat 2 n % 20 = 10 → 41 ∈ S ∧ 41 ≤ B := fun hm => by
        have h41n : 41 ∣ n :=
          Erdos1052H3H2H2R1.factor_dvd_n (d := 10) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
        have h41S : 41 ∈ S :=
          (Erdos1052H3H2H2R1.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (by decide) h41n).1
        exact ⟨h41S, hB 41 h41S (Erdos1052H3H2H2R1.dvd_seed_of_mod (d := 10) hm (by norm_num))⟩
      exact (h1 n h S hS hc hna h3f ha4 ha2 hqS h5B hqe5 hqo huniq h12 h20 hsrc hB).trans
        (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _)))
    · obtain ⟨h5S, h5ev⟩ :=
        Erdos1052H3H2H2R1.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (Ne.symm hq5) h5n
      have h5B : 5 ≤ B := hB 5 h5S h5seed
      have h5m4 : n.factorization 5 % 4 = 2 → 13 ∣ n := fun hm =>
        Erdos1052H3H2H2R1.factor_dvd_n (d := 2) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      have h5m8 : n.factorization 5 % 8 = 4 → 313 ∣ n := fun hm =>
        Erdos1052H3H2H2R1.factor_dvd_n (d := 4) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      exact (h2 n h S hS hc hna h3f ha4 ha2 h5S h5B h5ev h5m4 h5m8
        ⟨q, hqS, hq5, hq3, hqo, hqe5, huniq⟩ hsrc hB).trans
        (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_left _ _)))
  · have ha4le : 4 ≤ padicValNat 2 n := by omega
    have hq17 : q ≠ 17 := fun h17 => hq9 (by rw [h17])
    have h17S := h17imp ha8
    have h17B : 17 ≤ B := hB 17 h17S (Erdos1052H3H2H2R1.dvd_seed_of_mod (d := 4) ha8 (by norm_num))
    have h17n : 17 ∣ n := (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans ((hS 17).mp h17S).2.2
    have h17ev : n.factorization 17 % 2 = 0 :=
      (Erdos1052H3H2H2R1.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide) (Ne.symm hq17) h17n).2
    have h17m8 : n.factorization 17 % 8 = 4 → 41761 ∣ n := fun hm =>
      Erdos1052H3H2H2R1.factor_dvd_n (d := 4) h (by norm_num) h17n (by norm_num) (by decide) hm (by norm_num)
    have h24 : padicValNat 2 n % 24 = 12 → 241 ∣ n := fun hm =>
      Erdos1052H3H2H2R1.factor_dvd_n (d := 12) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)
    exact (h3 n h S hS hc hna h3f ha8 ha4le h17S h17B h17ev h17m8 h24
      ⟨q, hqS, hq17, hq3, hqo, hqe5, huniq⟩ hsrc hB).trans
      (Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _)))
  · have h48 : padicValNat 2 n % 48 = 24 → 97 ∣ n ∧ 673 ∣ n := fun hm =>
      ⟨Erdos1052H3H2H2R1.factor_dvd_n (d := 24) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num),
       Erdos1052H3H2H2R1.factor_dvd_n (d := 24) h Nat.prime_two h2n (by norm_num) (by decide) (hf2 ▸ hm) (by norm_num)⟩
    have h65 : padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ n.factorization 65537 % 2 = 0 ∧ 65537 ≤ B := fun hm => by
      have h65S := h65imp hm
      have h65n : 65537 ∣ n := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans ((hS 65537).mp h65S).2.2
      have h65ev := (Erdos1052H3H2H2R1.mem_S_of_ne_q h hS huniq (by norm_num) (by decide) (by decide)
        (fun hEq => hq9 (by rw [← hEq])) h65n).2
      exact ⟨h65S, h65ev, hB 65537 h65S (Erdos1052H3H2H2R1.dvd_seed_of_mod (d := 16) hm (by norm_num))⟩
    exact (h4 n h S hS hc hna h3f h8d h8le h48 h65
      ⟨q, hqS, hq3, hqo, hqe5, huniq⟩ hsrc hB).trans
      (Nat.mul_le_mul_right _ ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
