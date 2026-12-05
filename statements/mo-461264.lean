import Mathlib

/-!
# MO 461264: two partitions with a common pair

Source: https://mathoverflow.net/questions/461264
Credit: @antonumias24-tech

The question. Let `U` be a set of `n` elements, and let `P₁ ≠ P₂` be two partitions of `U` into `k`
blocks. How large can `k` be (as a function of `n`) so that there must exist `x ≠ y` lying in a common
block of `P₁` and in a common block of `P₂`? In particular, is this still forced when `k ≥ √n`?

Translation choices.
* `U = Fin n`. A partition into `k` blocks is given by a surjective labelling `c : Fin n → Fin k`
  (block `i` is `c⁻¹(i)`, nonempty by surjectivity). Two labellings give the same partition exactly
  when they induce the same equivalence relation, so `P₁ ≠ P₂` is
  `¬ ∀ x y, (c₁ x = c₁ y ↔ c₂ x = c₂ y)`.
* "There must exist such `x, y`" is the property `Forced n k` below.
* We take `2 ≤ k < n`. For `k = 1` and for `k = n` there is only one partition into `k` blocks, so the
  condition `P₁ ≠ P₂` can never hold and `Forced n k` is vacuously true.
* `main` gives the exact answer: the common pair is forced if and only if `k² < n`. In particular it is
  not forced when `k ≥ √n`.
-/

namespace OMA.S_mo_461264

/-- Any two distinct partitions of `Fin n` into `k` blocks have two distinct points lying in a common
block of both. -/
def Forced (n k : ℕ) : Prop :=
  ∀ c₁ c₂ : Fin n → Fin k, Function.Surjective c₁ → Function.Surjective c₂ →
    (¬ ∀ x y, (c₁ x = c₁ y ↔ c₂ x = c₂ y)) →
      ∃ x y, x ≠ y ∧ c₁ x = c₁ y ∧ c₂ x = c₂ y

/-- For `2 ≤ k < n`, a common pair is forced exactly when `k² < n`. -/
theorem main : ∀ n k : ℕ, 2 ≤ k → k < n → (Forced n k ↔ k ^ 2 < n) := by
  sorry

end OMA.S_mo_461264
