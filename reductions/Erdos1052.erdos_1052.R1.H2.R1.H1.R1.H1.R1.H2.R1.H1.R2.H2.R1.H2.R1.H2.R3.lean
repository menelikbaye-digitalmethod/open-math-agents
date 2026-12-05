import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-! In the stripped 3^11 balance, cancel 257 and charge the remaining odd parts
to 3^5*19. The earlier numerical investigations in notes #331036 and #343121
motivate a bound for the actual least prime. The four cases here refer to
the physical residual set with both the upper and the lower weight constraints. -/

open Finset
open scoped BigOperators
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3

/-- The least residual prime has four explicit possible values. -/
def H1 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
  (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧
    q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
  (2^m+1)*2097152*(∏q∈Q,(q+1))=2^(m+1)*1186569*(∏q∈Q,q) →
  ∃ r ∈ ({23,31,37,47} : Finset ℕ), r∈Q ∧ ∀ q∈Q, r≤q

/-- Exclude the largest candidate by charging the single possible supplier of 47. -/
def H2 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
  (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧
    q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
  (2^m+1)*2097152*(∏q∈Q,(q+1))=2^(m+1)*1186569*(∏q∈Q,q) →
  47∈Q → (∀ q∈Q, 47≤q) → False

/-- Exclude the case of least prime 37. -/
def H3 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
  (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧
    q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
  (2^m+1)*2097152*(∏q∈Q,(q+1))=2^(m+1)*1186569*(∏q∈Q,q) →
  37∈Q → (∀ q∈Q, 37≤q) → False

/-- The two smallest possible initial primes. -/
def H4 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
  (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧
    q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
  (2^m+1)*2097152*(∏q∈Q,(q+1))=2^(m+1)*1186569*(∏q∈Q,q) →
  ((23∈Q ∧ ∀ q∈Q, 23≤q) ∨ (31∈Q ∧ ∀ q∈Q, 31≤q)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro least no47 no37 small m Q hm phase primes balance
  obtain ⟨p,choice,hp,lo⟩ := least m Q hm phase primes balance
  simp only [mem_insert,mem_singleton] at choice
  rcases choice with rfl | rfl | rfl | rfl
  · exact small m Q hm phase primes balance (Or.inl ⟨hp,lo⟩)
  · exact small m Q hm phase primes balance (Or.inr ⟨hp,lo⟩)
  · exact no37 m Q hm phase primes balance hp lo
  · exact no47 m Q hm phase primes balance hp lo

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R3
