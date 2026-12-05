import OMAStatements.S_oeis_a375439
import Mathlib

/-!
Comparing coefficients of `x^n` in `3A = 3(x + x^2) + 2A^3 + A(x^3)` gives, modulo 2,
`a(n) ≡ [n = 1] + [n = 2] + [3 ∣ n] a(n / 3)`. Strong induction on `n`, together with the fact
that `n ≥ 3` has the form `3^k` or `2 * 3^k` iff `3 ∣ n` and `n / 3` has that form, finishes.
-/

namespace OeisA375439Short

lemma memS (m : ℕ) : (∃ k : ℕ, m + 3 = 3 ^ k ∨ m + 3 = 2 * 3 ^ k) ↔
    3 ∣ m + 3 ∧ ∃ k : ℕ, (m + 3) / 3 = 3 ^ k ∨ (m + 3) / 3 = 2 * 3 ^ k := by
  constructor
  · rintro ⟨_ | k, h⟩
    · simp at h <;> omega
    · rw [pow_succ] at h; exact ⟨by omega, k, by omega⟩
  · rintro ⟨h3, k, h⟩
    exact ⟨k + 1, by rw [pow_succ]; omega⟩

end OeisA375439Short

open PowerSeries OMA.S_oeis_a375439 in
theorem OMA.solution : type_of% @OMA.S_oeis_a375439.main := by
  intro A ⟨h0, hA⟩ n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h := congrArg (coeff n) hA
  rw [show (3 : PowerSeries ℤ) = C 3 from rfl, show (2 : PowerSeries ℤ) = C 2 from rfl] at h
  simp only [map_add, coeff_C_mul, coeff_X, coeff_X_pow, psSubPow, coeff_mk] at h
  match n, ih, h with
  | 0, _, _ =>
    rw [h0]; exact ⟨by omega, fun ⟨k, h⟩ => by have := Nat.one_le_pow k 3 (by norm_num); omega⟩
  | 1, _, h => norm_num at h; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => by omega⟩
  | 2, _, h => norm_num at h; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => by omega⟩
  | m + 3, ih, h =>
    rw [OeisA375439Short.memS, ← ih ((m + 3) / 3) (by omega)]
    simp only [show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega, ↓reduceIte] at h
    by_cases h3 : 3 ∣ m + 3
    · simp only [h3, ↓reduceIte, true_and] at h ⊢; omega
    · simp only [h3, ↓reduceIte, false_and, iff_false] at h ⊢; omega
