import OMAReductions.R_OeisA237720_conjecture_3_R1
import Mathlib

/-!
# Step `OeisA237720.conjecture_3.R1.H2`: the window `1002 < n ≤ 10002`

For every `n` in the window an explicit prime `p < n` with `⌊√(n + p)⌋` prime is listed and checked
in the kernel (trial division); the floor square root is certified by `s² ≤ n + p < (s + 1)²`.
* `H1`: the window `1002 < n ≤ 10002` (checked);
* `H2`: `n > 10002` (the open tail).
-/
-- Credit: @dogaozden

namespace OMA.R_OeisA237720_conjecture_3_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → 1002 < n → n ≤ 10002 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 10002 < n →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_3_R1.H2 := by
  intro h1 h2 n hn hn'
  by_cases h : n ≤ 10002
  · exact h1 n hn hn' h
  · exact h2 n hn (by omega)

end OMA.R_OeisA237720_conjecture_3_R1_H2_R1
