import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Is there any physics theory which is similar to these analogies?

Source: https://mathoverflow.net/questions/396643 (2021).
Credit: @yhay81

The question considers functions `k` on pairs of natural numbers that are similarities in the
sense of the Encyclopedia of Distances (`s(x,y) ≥ 0`, `s(x,y) = s(y,x)`, `s(x,y) ≤ s(x,x)`, and
`s(x,y) = s(x,x) ↔ x = y`) and satisfy `k(a,a) = 1` and `k(ac,bc) = k(a,b)`. As examples it
gives `k(a,b) = 2 gcd(a,b)/(a+b)` and `k(a,b) = gcd(a,b)²/(ab)`.

Stated here: that both examples have these properties, on the positive integers (where the
formulas make sense): each is a similarity, takes the value `1` on the diagonal, and is
invariant under scaling both arguments by the same positive integer.

Not stated here: positive definiteness of the kernels (also assumed in the question), the
Hilbert-space construction by the Moore–Aronszajn theorem, and the physics analogies the
question asks about.
-/

namespace OMA.S_mo_396643

/-- `2 gcd(a,b)/(a+b)`. -/
noncomputable def k1 (a b : ℕ) : ℝ := 2 * (Nat.gcd a b : ℝ) / ((a : ℝ) + b)

/-- `gcd(a,b)²/(ab)`. -/
noncomputable def k2 (a b : ℕ) : ℝ := (Nat.gcd a b : ℝ) ^ 2 / ((a : ℝ) * b)

/-- `k` is a similarity on the positive integers with `k(a,a) = 1` and `k(ac,bc) = k(a,b)`. -/
def ScaleSimilarity (k : ℕ → ℕ → ℝ) : Prop :=
  (∀ a b, 0 < a → 0 < b → 0 ≤ k a b) ∧
  (∀ a b, 0 < a → 0 < b → k a b = k b a) ∧
  (∀ a b, 0 < a → 0 < b → k a b ≤ k a a) ∧
  (∀ a b, 0 < a → 0 < b → (k a b = k a a ↔ a = b)) ∧
  (∀ a, 0 < a → k a a = 1) ∧
  (∀ a b c, 0 < a → 0 < b → 0 < c → k (a * c) (b * c) = k a b)

/-- Both examples of the question are scale-invariant similarities with `k(a,a) = 1`. -/
theorem main : ScaleSimilarity k1 ∧ ScaleSimilarity k2 := by
  sorry

end OMA.S_mo_396643
