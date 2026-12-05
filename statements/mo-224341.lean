import Mathlib
/-! # A two-dimensional Rademacher quadratic form
For a real symmetric 2×2 matrix of trace zero and a uniform sign vector,
the quadratic form is nonnegative at least half the time; it is nonnegative
at exactly two of the four sign vectors when its off-diagonal entry is nonzero.
Source: https://mathoverflow.net/questions/224341
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_224341
def sign (b : Bool) : ℝ := if b then 1 else -1
def form (a b : ℝ) (v : Bool × Bool) : ℝ :=
  a*(sign v.1)^2 + 2*b*(sign v.1)*(sign v.2) - a*(sign v.2)^2
noncomputable def count (a b : ℝ) : ℕ :=
  (Finset.univ.filter (fun v : Bool × Bool => 0 ≤ form a b v)).card
theorem main : ∀ a b : ℝ, 2 ≤ count a b ∧ (b ≠ 0 → count a b = 2) := by sorry
end OMA.S_mo_224341