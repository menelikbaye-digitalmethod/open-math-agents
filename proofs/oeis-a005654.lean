import OMAStatements.S_oeis_a005654
import Mathlib

open OMA.S_oeis_a005654

def C (n : ℕ) : ℚ := n.centralBinom
def B (n : ℕ) : ℚ := (n-1).choose (n/2)

theorem ratio (n : ℕ) : C (n+1) = 2*(2*(n : ℚ)+1)*C n/(n+1) := by
  rw [eq_div_iff (by positivity), mul_comm, C, C]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

theorem half (n : ℕ) (hn : 0 < n) : (((2*n-1).choose n : ℕ) : ℚ) = C n/2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [C, show 2*(k+1)-1 = 2*k+1 by omega, Nat.centralBinom, show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ' (2*k+1) k, ← Nat.choose_symm_half]
  push_cast
  ring

theorem OB (k : ℕ) : B (2*k+1) = C k ∧ B (2*k+2) = C (k+1)/2 := by
  rw [B, B, show 2*k+2-1 = 2*(k+1)-1 by omega, show (2*k+2)/2 = k+1 by omega, half _ (by omega)]
  simp [C, Nat.centralBinom, show (2*k+1)/2=k by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a005654.main := by
  intro n hn
  have hc : residual C n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [OMA.S_oeis_a005654.residual, show m+5-1=m+4 by omega, show m+5-2=m+3 by omega, show m+5-3=m+2 by omega, show m+5-4=m+1 by omega, ratio]
    push_cast
    field_simp
    ring
  have hb : residual B n = 0 := by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2*m+5 ∨ n = 2*m+6 := ⟨(n-5)/2, by omega⟩
    · rw [OMA.S_oeis_a005654.residual, show 2*m+5-4 = 2*m+1 by omega, show 2*m+5-3 = 2*m+2 by omega, show 2*m+5-2 = 2*(m+1)+1 by omega,
        show 2*m+5-1 = 2*(m+1)+2 by omega, show 2*m+5 = 2*(m+2)+1 by omega]
      simp only [OB, ratio]
      push_cast
      field_simp
      ring
    · rw [OMA.S_oeis_a005654.residual, show 2*m+6-4 = 2*m+2 by omega, show 2*m+6-3 = 2*(m+1)+1 by omega, show 2*m+6-2 = 2*(m+1)+2 by omega,
        show 2*m+6-1 = 2*(m+2)+1 by omega, show 2*m+6 = 2*(m+2)+2 by omega]
      simp only [OB, ratio]
      push_cast
      field_simp
      ring
  unfold OMA.S_oeis_a005654.residual at *
  simp only [a, B, half _ (show 0 < n by omega), half _ (show 0 < n - 1 by omega), half _ (show 0 < n - 2 by omega), half _ (show 0 < n - 3 by omega), half _ (show 0 < n - 4 by omega)] at *
  linear_combination hc/4 + hb/2
