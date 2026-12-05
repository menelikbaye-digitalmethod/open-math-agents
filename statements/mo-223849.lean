import Mathlib

/-!
# A characterization of quadratics via an inverse-sieve-type condition

Source: https://mathoverflow.net/questions/223849

Credit: @max-otc

Claim (the direction the asker expects): if A ⊆ ℕ satisfies, for all large enough X, (1) |A ∩ [1,X]| > √X/10 and (2) every prime dividing the product of |α-β| over ordered pairs α ≠ β in A ∩ [1,X] is smaller than 10√X, then there is a quadratic a n^2 + b n + c with a > 0 whose values (n ∈ ℕ) contain A.
Conventions: X ranges over naturals, n ranges over ℕ (including 0), and a, b, c are real (for infinite A they are forced to be rational).
Not stated here: the remark about liminf |A ∩ [1,X]|/√X < ∞.
-/

namespace OMA.S_mo_223849

open Classical in
/-- The finite set A ∩ [1,X]. -/
noncomputable def cut (A : Set ℕ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun x => x ∈ A)

/-- The product of |α-β| over ordered pairs α ≠ β in A ∩ [1,X]. -/
noncomputable def disc (A : Set ℕ) (X : ℕ) : ℕ :=
  ∏ q ∈ (cut A X).offDiag, Int.natAbs ((q.1 : ℤ) - (q.2 : ℤ))

theorem main : ∀ A : Set ℕ,
    (∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      (Real.sqrt X / 10 < ((cut A X).card : ℝ)) ∧
      (∀ p : ℕ, p.Prime → p ∣ disc A X → (p : ℝ) < 10 * Real.sqrt X)) →
    ∃ a b c : ℝ, 0 < a ∧ ∀ m ∈ A, ∃ n : ℕ, (m : ℝ) = a * (n : ℝ) ^ 2 + b * n + c := by
  sorry

end OMA.S_mo_223849
