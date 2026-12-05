import OMAReductions.R_OeisA233549_conjecture_3_R1
import Mathlib

-- READY step OeisA233549.conjecture_3.R1.H1 | PR 57208 | by R2 (claude-code, claude-opus-5-5)

namespace OMA.R2f233549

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

def P : List ℕ := [3, 3, 2, 5, 2, 0, 7, 3, 3, 3, 13, 13, 0, 2, 2, 5, 19, 19, 2, 2, 23, 23, 2, 13, 2, 2, 2, 2, 2, 2, 3, 19, 5, 19, 2, 29, 2, 29, 19, 2, 2, 41, 5, 41, 2, 5, 3, 2, 43, 7, 53, 53, 2, 2, 3, 29, 2, 13, 59, 59, 2, 3, 7, 61, 17, 7, 3, 5, 3, 7, 73, 73, 5, 2, 3, 2, 3, 61, 79, 79, 83, 83, 71, 5, 2, 47, 89, 89, 89, 89, 17, 3, 3, 3, 7, 23, 2, 2, 2, 3, 101, 101, 11, 101, 2, 7, 109, 109, 2, 3, 109, 5, 11, 2, 7, 3, 103, 109, 3, 11, 2, 2, 2, 3, 3, 11, 127, 3, 11, 127, 2, 3, 5, 5, 19, 3, 3, 3, 139, 5, 2, 3, 11, 7, 31, 23, 149, 149, 2, 3, 11, 5, 2, 3, 5, 7, 13, 17, 5, 3, 151, 5, 2, 2, 157, 11, 151, 17, 13, 3, 5, 5, 11, 3, 2, 11, 179, 179, 5, 173, 11, 173, 2, 7, 2, 3, 5, 11, 5, 2, 191, 3, 7, 3, 3, 5, 2, 3, 2, 2, 2, 3, 179, 3, 2, 5, 5, 3, 191, 5, 5, 2, 7, 7, 23, 5, 23, 11, 2, 2, 223, 223, 17, 3, 53, 5, 229, 229, 2, 11, 229, 7, 11, 7, 233, 3, 239, 239, 5, 3, 3, 5, 5, 239, 2, 239, 3, 7, 2, 3, 239, 7, 229, 2, 2, 7, 17, 23, 3, 3, 263, 263, 2, 5, 19, 23, 269, 269, 7, 7, 2, 271, 3, 3, 2, 5, 277, 277, 11, 3, 283, 283, 2, 23, 3, 19, 5, 3, 5, 2, 7, 3, 17, 2, 293, 3, 2, 5, 2, 293, 7, 293, 31, 3, 3, 3, 5, 5, 3, 2, 313, 313, 5, 5, 3, 5, 317, 317, 2, 2, 2, 2, 311, 313, 3, 23, 3, 7, 2, 5, 3, 23, 3, 19, 13, 3, 317, 5, 2, 5, 331, 19, 3, 17, 3, 7, 349, 349, 349, 347, 3, 349, 29, 3, 353, 2, 11, 353, 19, 3, 359, 5, 7, 3, 5, 5, 353, 3, 3, 3, 5, 5, 7, 11, 7, 5, 29, 13, 379, 3, 383, 383, 2, 5, 2, 13, 2, 367, 389, 3, 79, 5, 331, 3, 13, 5, 2, 17, 3, 7]

def ok (n : ℕ) : Bool :=
  decide (n = 9) || decide (n = 16) ||
    (decide (P.getD (n - 4) 0 < n) && primeB (P.getD (n - 4) 0) &&
      primeB (((P.getD (n - 4) 0 + 1) * (n - P.getD (n - 4) 0).totient) ^ 2 + 1))

theorem allOk : (List.range' 4 400).all ok = true := by decide +kernel

theorem h1 : ∀ n : ℕ, 3 < n → n ≠ 9 → n ≠ 16 → n ≤ 403 →
    ∃ p < n, p.Prime ∧ Nat.Prime (((p + 1) * (n - p).totient) ^ 2 + 1) := by
  intro n hn1 h9 h16 hn2
  have hmem : n ∈ List.range' 4 400 := by
    rw [List.mem_range'_1]
    omega
  have hok := List.all_eq_true.mp allOk n hmem
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with (h | h) | ⟨⟨hlt, hp⟩, hq⟩
  · exact absurd h h9
  · exact absurd h h16
  · exact ⟨_, hlt, primeB_sound hp, primeB_sound hq⟩

end OMA.R2f233549

theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1.H1 := OMA.R2f233549.h1
