import OMAStatements.S_oeis_a343260
import Mathlib

namespace OMA.S_oeis_a343260
open Polynomial

def c : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => c (n + 1) - c n

def s : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => s (n + 1) - s n

lemma cs : ∀ n, c (n + 1) = s (n + 1) - 2 * s n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by have := cs n; have := cs (n + 1); simp only [c, s] at *; linarith

lemma key (t : ℤ) : ∀ n : ℕ, t ^ 2 ∣ (Chebyshev.C ℤ n).eval (t + 1) - c n - n * s n * t ∧
    t ^ 2 ∣ (Chebyshev.C ℤ (n + 1)).eval (t + 1) - c (n + 1) - (n + 1) * s (n + 1) * t
  | 0 => by simp [c, s]
  | n + 1 => by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := key t n
    refine ⟨⟨b, by exact_mod_cast hb⟩, (1 + t) * b - a + (n + 1) * s (n + 1), ?_⟩
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = n + 2 by push_cast; ring, Chebyshev.C_add_two]
    simp [c, s]
    linear_combination (1 + t) * hb - ha + t * cs n

lemma c6 (q r : ℕ) : c (r + 6 * q) = c r := by
  induction q with
  | zero => rfl
  | succ q ih => rw [← ih, Nat.mul_succ, ← add_assoc]; simp [c]

end OMA.S_oeis_a343260

open OMA.S_oeis_a343260 in
theorem OMA.solution : type_of% @OMA.S_oeis_a343260.main := by
  intro p r hp h5 hr
  have H := fun q (hq : q.Prime) (h : q ∣ p ^ r) => (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)
  have := H 2 Nat.prime_two
  have := H 3 Nat.prime_three
  have hc : c (p ^ r) = 1 := by
    rw [← Nat.mod_add_div (p ^ r) 6, c6]
    have : p ^ r % 6 = 1 ∨ p ^ r % 6 = 5 := by omega
    rcases this with h | h <;> rw [h] <;> rfl
  obtain ⟨w, hw⟩ := (key (p ^ r : ℕ) (p ^ r)).1
  refine Int.modEq_iff_dvd.2 ⟨-w - s (p ^ r), ?_⟩
  rw [term]
  push_cast at hw ⊢
  linear_combination -hw - hc
