import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-!
Reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1`:
split by the 2-adic residue of `padicValNat 2 n`:
- `H1`: `Odd (padicValNat 2 n)`
- `H2`: `padicValNat 2 n % 4 = 2`
- `H3`: `4 ∣ padicValNat 2 n`
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3
-- Credit: @HerbertResearcher

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    Odd (padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    4 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn hp h283 heven hd hodd h14 hr hp3 h1024 h4096 h16384 h65536
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 n) with he | ho
  · by_cases h4 : 4 ∣ padicValNat 2 n
    · exact le_trans (h3 n hn hp h283 heven hd h14 hr hp3 h1024 h4096 h16384 h65536 h4)
        (le_trans (le_max_right A2 A3) (le_max_right A1 _))
    · have hmod4 : padicValNat 2 n % 4 = 2 := by omega
      exact le_trans (h2 n hn hp h283 heven hd h14 hp3 h1024 h4096 h16384 h65536 hmod4)
        (le_trans (le_max_left A2 A3) (le_max_right A1 _))
  · have hodd_v : Odd (padicValNat 2 n) := Nat.odd_iff.mpr ho
    exact le_trans (h1 n hn hp h283 heven hd (hodd hodd_v) h14 hp3 h1024 h4096 h16384 h65536 hodd_v)
      (le_max_left A1 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
