import Mathlib
/-! # Algorithm interpolating between alternation and randomness
https://mathoverflow.net/questions/191353

Words are stored newest bit first, so `b :: w` extends a prefix by one step.
`law p w` is its cylinder probability when the n-th transition flips with weight `p n` (numbered from zero).
-/
namespace OMA.S_mo_191353
open Filter
theorem main : ∃ law : (ℕ → ℝ) → List Bool → ℝ,
 (∀ p, law p [] = 1 ∧ ∀ b, law p [b] = 1/2) ∧
 (∀ p b a w, law p (b :: a :: w) = law p (a :: w) * (if b = a then 1 - p w.length else p w.length)) ∧
 (∀ p w, (∀ n, 1/2 ≤ p n ∧ p n ≤ 1) → 0 ≤ law p w ∧ law p (true :: w) + law p (false :: w) = law p w) ∧
 (∀ w, law (fun _ => 1) w ≠ 0 ↔ w.IsChain (· ≠ ·)) ∧
 (∀ w, law (fun _ => 1/2) w = (1/2)^w.length) ∧
 (∃ p : ℕ → ℝ, p 0 = 1 ∧ (∀ n, 1/2 ≤ p n ∧ p n ≤ 1) ∧ StrictAnti p ∧ Tendsto p atTop (nhds (1/2))) := by sorry
end OMA.S_mo_191353
