import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-!
There are four admissible depths below 10 for the valuation of the
65537 exponent. Each supplies a concrete forbidden successor among
the small primes when every low-window divisor is simple. The
remaining bound is restricted to depth at least 10.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-- The shallow admissible depths all force a forbidden successor. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    let k := padicValNat 2 (n.factorization 65537)
    (∀ p ∈ S, p ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ p - 1) → 10 ≤ k

/-- The binary exponent is bounded in the remaining high-depth case. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    let k := padicValNat 2 (n.factorization 65537)
    ((∀ p ∈ S, p ∣ 65537^(2^k)+1 → 2^(k+16) ∣ p-1) ∧
     ∃ D : ℕ, D ∣ n ∧ D ∣ 65537^(2^k)+1 ∧ Squarefree D ∧
      D % 2^(k+16) = 1+2^(k+15) ∧
      ∀ p : ℕ, p.Prime → p ∣ D → p ∉ S ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) → 10 ≤ k → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro shallow ⟨A, bound⟩
  refine ⟨A, ?_⟩
  intro n hn hsq S hs hgap hprod hfour hthree hfive hseven hnineteen hmix
    hsixteen hsixtyfour h31 hsmall h223 h607 h3967 h80 hthin hbig h8191
    h7933 h7933sq ha hskip h65537 he16 he64 he128
  dsimp only
  intro simple
  have depth := shallow n hn S hs hsmall h65537 he16 he64 he128 simple.1
  exact bound n hn hsq S hs hgap hprod hfour hthree hfive hseven hnineteen hmix
    hsixteen hsixtyfour h31 hsmall h223 h607 h3967 h80 hthin hbig h8191
    h7933 h7933sq ha hskip h65537 he16 he64 he128 simple depth

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
