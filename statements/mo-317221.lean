import Mathlib

/-!
# Integer random-walk overshoot

Source: https://mathoverflow.net/questions/317221

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For an integer-valued path starting at zero with upward steps at most one,
the first value strictly above a nonnegative integer boundary L is L+1.
Thus the overshoot in the simple symmetric ±1 walk, whenever it exits, is
exactly one. General increment distributions and expected exit times are
not addressed.
-/
namespace OMA.S_mo_317221

theorem main : ∀ (s : ℕ → ℤ) (L : ℤ) (n : ℕ) (hL : 0 ≤ L) (h0 : s 0 = 0) (hstep : ∀ k, s (k+1) ≤ s k + 1) (hprev : ∀ k < n, s k ≤ L) (hcross : L < s n), s n = L+1 := by
  sorry
end OMA.S_mo_317221
