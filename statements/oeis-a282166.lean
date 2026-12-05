import Mathlib

/-!
# OEIS A282166

Peter Kagey's sequence minimizes the sum of a word of positive integers.
Adjacent symbols must differ. The absence of repeated contiguous substrings
of length at least two is equivalent to the absence of repeated ordered
adjacent pairs, since a repeated substring repeats its initial pair.
Max Alekseyev proposed the explicit formula on May 28, 2025.

Source: https://oeis.org/A282166 (OEIS Foundation, CC BY-SA 4.0).
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a282166

def pairs (w : List ℕ) : List (ℕ × ℕ) := w.zip w.tail

def valid (w : List ℕ) : Prop :=
  (∀ a ∈ w, 0 < a) ∧ (∀ p ∈ pairs w, p.1 ≠ p.2) ∧ (pairs w).Nodup

def sums (n : ℕ) : Set ℚ :=
  {s | ∃ w : List ℕ, w.length = n ∧ valid w ∧ (w.sum : ℚ) = s}

def threshold (m : ℕ) : ℚ :=
  (2 * (m : ℚ)^2 + 8 * m + 1 + 3 * (-1 : ℚ)^m) / 4

def prediction (n m : ℕ) : ℚ :=
  -3/2 + 2*(n : ℚ) + (n : ℚ)*m/2 - m*(2*(m : ℚ)^2 + 15*m + 46)/24 +
    (-1 : ℚ)^n * ((m%2 : ℕ) + 2 : ℚ)/4 + (m%2 : ℕ)*(3/8 : ℚ)

theorem main : ∀ n : ℕ, 4 ≤ n → ∀ m : ℕ,
    IsGreatest {t : ℕ | threshold t ≤ n} m →
    IsLeast (sums n) (prediction n m) := by
  sorry

end OMA.S_oeis_a282166
