import Mathlib
/-! # Coding for channels with concentrated error
https://mathoverflow.net/questions/184529

Strict lower/upper density inequalities are expressed via arbitrarily late prefix counts with a fixed positive margin. The target is decoded upper error density strictly below one half (in particular necessary for asymptotically error-free transmission).
-/
namespace OMA.S_mo_184529
abbrev Stream := ℕ → Bool
def errors (x y : Stream) : ℕ → ℕ
| 0 => 0
| n+1 => errors x y n + if x n = y n then 0 else 1
def swings (x y : Stream) : Prop := ∃ d : ℝ, 0 < d ∧ (∀ N : ℕ, ∃ n ≥ N, (errors x y n : ℝ) < (1/2-d)*n) ∧ (∀ N : ℕ, ∃ n ≥ N, (1/2+d)*n < (errors x y n : ℝ))
def good (x y : Stream) : Prop := ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N, (errors x y n : ℝ) ≤ (1/2-d)*n
theorem main : ∃ enc dec : Stream → Stream, ∀ m r, swings (enc m) r → good m (dec r) := by sorry
end OMA.S_mo_184529
