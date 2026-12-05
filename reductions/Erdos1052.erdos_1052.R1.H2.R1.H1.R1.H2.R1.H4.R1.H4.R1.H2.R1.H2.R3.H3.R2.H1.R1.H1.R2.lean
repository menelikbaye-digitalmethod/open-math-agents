import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1
import Mathlib

/-!
The 2-valuation is 2 mod 4, so it is 2 or 6 mod 8.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1_H1_R2

private theorem mod8_of_mod4 {v : ℕ} (h : v % 4 = 2) : v % 8 = 2 ∨ v % 8 = 6 := by
  have hlt : v % 8 < 8 := Nat.mod_lt v (by decide)
  have hd : 4 ∣ 8 := by decide
  have hmod : (v % 8) % 4 = 2 := by
    rw [Nat.mod_mod_of_dvd v hd, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 2097152 = 1048576 →
    (∀ d ∈ ({3, 47, 49, 19, 41, 43, 59, 73, 83, 89} : Finset ℕ),
      n.factorization 41 % (2097152 * d) ≠ 1048576 * d) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 8 = 2 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    n.factorization 41 % 2097152 = 1048576 →
    (∀ d ∈ ({3, 47, 49, 19, 41, 43, 59, 73, 83, 89} : Finset ℕ),
      n.factorization 41 % (2097152 * d) ≠ 1048576 * d) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 8 = 6 → padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1.H1 := by
  intro h2 h6
  obtain ⟨A2, k2⟩ := h2
  obtain ⟨A6, k6⟩ := h6
  refine ⟨A2 + A6, ?_⟩
  intro n hn h41 he hd h20 h28 h4
  have hs := le_sum A2 A6
  rcases mod8_of_mod4 h4 with h | h
  · exact (k2 n hn h41 he hd h20 h28 h4 h).trans hs.1
  · exact (k6 n hn h41 he hd h20 h28 h4 h).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2_H1_R1_H1_R2
