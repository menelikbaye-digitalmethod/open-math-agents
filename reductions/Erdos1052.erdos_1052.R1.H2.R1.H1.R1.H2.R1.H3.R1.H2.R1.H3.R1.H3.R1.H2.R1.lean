import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2
-- Credit: @m-miyawaki-m

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ t ∈ ({183296, 214016, 232448, 278528, 324608, 398336, 416768, 429056} : Finset ℕ), ∀ k : ℕ,
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ (t * (2 * k + 1)) ∧ p % 3 = 2

def H2 : Prop :=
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
    (∀ t ∈ ({5120, 7168, 29696, 35840, 60416, 94208} : Finset ℕ), ∀ k : ℕ,
      n.factorization 5 ≠ t * (2 * k + 1)) →
    (∀ t ∈ ({183296, 214016, 232448, 278528, 324608, 398336, 416768, 429056} : Finset ℕ), ∀ k : ℕ,
      n.factorization 5 ≠ t * (2 * k + 1)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  rintro h1 ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn hs he hev hd h14 hr hp3 h10 h12 h14e h16 ha hold
  apply hA n hn hs he hev hd h14 hr hp3 h10 h12 h14e h16 ha hold
  intro t ht k hk
  obtain ⟨p, hp, hodd, hdiv, hmod⟩ := h1 t ht k
  rw [← hk] at hdiv
  have := hp3 p hp hodd hdiv
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
