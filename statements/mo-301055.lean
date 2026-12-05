import Mathlib

/-! # Square roots in finite fields of order three modulo four
For a finite field of order `4k+3`, raising a square to the power `k+1`
produces a square root. This gives an explicit root-finding method for this
family of rings, without making a computational complexity claim.
Source: https://mathoverflow.net/questions/301055
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_301055

theorem main : ∀ (K : Type) [Field K] [Fintype K] (k : ℕ),
    Fintype.card K = 4*k+3 → ∀ x : K, (∃ a : K, a^2 = x) → (x^(k+1))^2 = x := by sorry

end OMA.S_mo_301055