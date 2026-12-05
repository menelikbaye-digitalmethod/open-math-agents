import Mathlib

/-!
# A287319: Minima for consecutive reduced Collatz steps ending at a power of two.

Source: https://oeis.org/A287319
Credit: @Aryan-Poonacha

The equation 2y = 3x + 1 encodes one reduced step on an odd input.
A010120 stops at 1, as its initial terms 1,2,3 show. A054646 lists
1 at index 1 and agrees with the even-indexed subsequence thereafter.
-/

namespace OMA.S_oeis_a287319

def reduced : ℕ → ℕ → Prop
  | 0, x => ∃ e : ℕ, x = 2^e
  | n+1, x => ∃ y : ℕ, 2*y = 3*x + 1 ∧ reduced n y

def hail (x : ℕ) : ℕ :=
  if x ≤ 1 then x else if x % 2 = 0 then x/2 else 3*x+1

def starts (e : ℕ) : Set ℕ :=
  {x | 0 < x ∧ ∃ t : ℕ, hail^[t] x = 2^e}

def inA054646 (x : ℕ) : Prop :=
  x = 1 ∨ ∃ m : ℕ, 1 < m ∧ IsLeast (starts (2*m)) x

theorem main : ∀ n x : ℕ, 0 < n →
    IsLeast {k : ℕ | 0 < k ∧ reduced n k} x →
    inA054646 x ∧ ∃ e : ℕ, IsLeast (starts e) x := by
  sorry

end OMA.S_oeis_a287319
