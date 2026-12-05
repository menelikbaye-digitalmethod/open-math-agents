import OMAReductions.R_oeis_a397526_R1
import Mathlib

/-! Step oeis-a397526.R1.H1: one witness p for each 1 <= n <= 200, with q = 6 n - p. -/

-- The trial-division checker noDiv / isPrimeB and its soundness proof are reused from the merged
-- file proofs/oeis-a249061.R1.H1.lean (Apache 2.0), with another divisor budget.

namespace OMAProofA397526

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 80 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 80 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

def checkAll : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => isPrimeB p && isPrimeB (6 * n - p) && Nat.blt p (6 * n) && isPrimeB (2 * p + 1) &&
      isPrimeB (4 * (6 * n - p) + 1) && checkAll (n + 1) ps

theorem checkAll_sound : ∀ (l : List ℕ) (n : ℕ), checkAll n l = true →
    ∀ j, n ≤ j → j < n + l.length → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * j = p + q ∧
      (2 * p + 1).Prime ∧ (4 * q + 1).Prime := by
  intro l
  induction l with
  | nil => intro n _ j h1 h2; simp at h2; omega
  | cons a l ih =>
    intro n h j h1 h2
    simp only [checkAll, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3
      exact ⟨a, 6 * n - a, isPrimeB_sound _ ha, isPrimeB_sound _ hb, by omega,
        isPrimeB_sound _ hd, isPrimeB_sound _ he⟩
    · exact ih (n + 1) hf j h3 (by simp at h2; omega)

def w : List ℕ := [3, 5, 5, 11, 23, 23, 5, 5, 11, 23, 23, 5, 5, 5, 11, 23, 5, 11, 41, 23, 29, 5, 11, 5, 11, 29, 23, 5, 11, 41, 23, 29, 5, 5, 11, 23, 23, 29, 41, 41, 53, 53, 131, 191, 131, 83, 5, 11, 131, 23, 29, 5, 11, 131, 23, 29, 179, 41, 191, 53, 89, 173, 5, 11, 83, 23, 29, 131, 5, 11, 53, 23, 5, 11, 41, 23, 29, 191, 41, 173, 53, 5, 11, 5, 11, 29, 23, 29, 491, 41, 113, 53, 251, 131, 83, 89, 5, 11, 431, 23, 29, 113, 41, 5, 11, 359, 23, 29, 281, 41, 89, 53, 5, 11, 113, 23, 29, 89, 5, 11, 53, 5, 11, 5, 11, 29, 23, 29, 761, 41, 113, 53, 89, 131, 83, 89, 83, 89, 641, 113, 173, 113, 5, 11, 131, 23, 29, 5, 11, 173, 23, 29, 179, 5, 11, 53, 23, 29, 281, 41, 83, 53, 239, 131, 251, 113, 5, 11, 131, 23, 29, 113, 5, 5, 11, 23, 23, 5, 11, 41, 23, 5, 5, 11, 23, 23, 29, 5, 5, 11, 23, 23, 29, 41, 41, 53, 53, 191, 131, 113]

set_option maxRecDepth 100000 in
theorem len : w.length = 200 := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok : checkAll 1 w = true := by decide +kernel

end OMAProofA397526

open OMAProofA397526 in
theorem OMA.solution : OMA.R_oeis_a397526_R1.H1 := by
  intro n h200 h0
  exact checkAll_sound w 1 ok n (by omega) (by rw [len]; omega)
