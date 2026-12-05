import OMAReductions.R_OeisA233544_conjecture_2_R1
import Mathlib

-- READY step OeisA233544.conjecture_2.R1.H1 | PR 57085 | by R2 (claude-code, claude-opus-5-5)

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R2a233544c2

def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => decide (n < d * d) || (decide (n % d ≠ 0) && noDiv n (d + 1) f)

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n d f = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [noDiv] at h
  | f + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact noDiv_sound n f (d + 1) h2 m hlt hmm hdiv

def primeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n 2 n

lemma primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hmp := Nat.minFac_prime hn1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound n n 2 h n.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd n)

def W : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 2, 1, 1, 1, 9, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 16, 1, 25, 1, 1, 1, 4, 1, 1, 1, 1, 4, 2, 1, 1, 1, 1, 9, 2, 2, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 4, 2, 8, 1, 4, 2, 2, 1, 2, 1, 1, 1, 1, 1, 4, 1, 4, 2, 1, 1, 4, 4, 1, 4, 1, 1, 2, 1, 4, 1, 1, 1, 4, 1, 1, 1, 1, 1, 2, 1, 4, 64, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 2, 1, 1, 1, 8, 2, 1, 8, 1, 1, 1, 1, 4, 2, 9, 1, 1, 1, 1, 1, 4, 1, 25, 1, 16, 9, 1, 2, 9, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 16, 8, 1, 1, 4, 2, 2, 9, 1, 4, 2, 1, 1, 9, 1, 9, 1, 16, 1, 2, 36, 16, 2, 1, 1, 8, 1, 1, 4, 1, 2, 1, 4, 4, 1, 1, 1, 2, 1, 1, 1, 4, 1, 1, 1, 9, 2, 1, 2, 4, 2, 1, 4, 1, 1, 4, 1, 4, 2, 1, 25, 1, 1, 1, 9, 4, 1, 1, 1, 1, 9, 1, 1, 1, 1, 1, 2, 1, 1, 1, 25, 2, 1, 1, 1, 8, 1, 8, 1, 18, 16, 4, 2, 9, 9, 1, 1, 1, 4, 1, 64, 2, 1, 9, 9, 1, 9, 1, 1, 2, 2, 1, 16, 4, 1, 1, 1, 4, 2, 1, 50, 1, 1, 1, 1, 1, 1, 4, 1, 9, 2, 4, 1, 1, 8, 1, 1, 16, 1, 4, 1, 2, 1, 1, 2, 4, 2, 1, 9, 9, 1, 1, 1, 81, 9, 16, 1, 1, 1, 1, 18, 1, 1, 4, 1, 16, 2, 25, 9, 1, 1, 1, 4, 18, 1, 36, 1, 9, 2, 1, 144, 1, 1, 1, 8, 2, 2, 1, 9, 4, 4, 1, 1, 1, 1, 9, 9, 4, 1, 8, 1, 4, 1, 1, 1, 1, 4, 1, 8, 2, 4, 4, 1, 4, 1, 9, 1, 9, 1, 16, 8, 4, 1, 1, 1, 16, 4, 1, 1, 9, 1, 1, 9, 1, 1, 1, 1, 16, 9, 1, 1, 8, 1, 1, 9, 9]

def ok (n : ℕ) : Bool :=
  decide (1 ≤ W.getD (n - 2) 0) && decide (W.getD (n - 2) 0 < n) &&
    (let k := W.getD (n - 2) 0; primeB (σ 1 k ^ 2 + (n - k).totient))

theorem allOk : (List.range' 2 400).all ok = true := by decide +kernel

theorem h1 : ∀ n : ℕ, 1 < n → n ≤ 401 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  intro n hn1 hn2
  have hmem : n ∈ List.range' 2 400 := by
    rw [List.mem_range'_1]
    omega
  have hok := List.all_eq_true.mp allOk n hmem
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hk1, hk2⟩, hp⟩ := hok
  refine ⟨W.getD (n - 2) 0, n - W.getD (n - 2) 0, by omega, by omega, by omega, ?_⟩
  exact primeB_sound hp

end OMA.R2a233544c2

theorem OMA.solution : OMA.R_OeisA233544_conjecture_2_R1.H1 := OMA.R2a233544c2.h1
