import OMAStatements.S_mo_485162
import Mathlib



open OMA.S_mo_485162

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  have hrec : ∀ n : ℕ, B (n+1) = B n * (2*(2*n+1))/(n+1) := by
    intro n
    unfold B
    have h1nat : Nat.choose (2*n) n * (2*n+1) = Nat.choose (2*n+1) n * (n+1) := by
      have h := Nat.choose_mul_succ_eq (2*n) n
      have e : 2*n+1 - n = n+1 := by omega
      rw [e] at h
      exact h
    have h2nat : Nat.choose (2*n+1) n * (2*n+2) = Nat.choose (2*n+2) (n+1) * (n+1) := by
      have h := Nat.choose_mul_succ_eq (2*n+1) (n+1)
      have hs : Nat.choose (2*n+1) (n+1) = Nat.choose (2*n+1) n := by
        have hsym := Nat.choose_symm (n := 2*n+1) (k := n+1) (by omega)
        have e : 2*n+1 - (n+1) = n := by omega
        rw [e] at hsym
        exact hsym.symm
      rw [hs] at h
      have e : 2*n+2 - (n+1) = n+1 := by omega
      rw [e] at h
      exact h
    have h1q : (Nat.choose (2*n) n : ℚ) * (2*n+1) = (Nat.choose (2*n+1) n : ℚ) * (n+1) := by
      exact_mod_cast h1nat
    have h2q : (Nat.choose (2*n+1) n : ℚ) * (2*n+2) = (Nat.choose (2*n+2) (n+1) : ℚ) * (n+1) := by
      exact_mod_cast h2nat
    have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hD : (Nat.choose (2*n+1) n : ℚ) = (Nat.choose (2*n) n : ℚ) * (2*n+1) / (n+1) := by
      rw [eq_div_iff hn]
      exact h1q.symm
    have hE : (Nat.choose (2*n+2) (n+1) : ℚ) = (Nat.choose (2*n+1) n : ℚ) * (2*n+2) / (n+1) := by
      rw [eq_div_iff hn]
      exact h2q.symm
    have e : 2*(n+1) = 2*n+2 := by ring
    rw [e]
    rw [hE, hD]
    field_simp [hn]
  constructor
  · intro n
    rw [hrec n, hrec (2*n)]
    have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2n : (2*n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*n)
    field_simp [hn, h2n]; push_cast; ring
  · intro n k
    rw [hrec n, hrec (n+k)]
    have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnk : (n+k+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+k)
    field_simp [hn, hnk]; push_cast; ring
