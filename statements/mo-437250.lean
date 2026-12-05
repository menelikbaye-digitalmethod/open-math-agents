import Mathlib

/-!
# A two-term consequence of the Frobenius relations
The question considers relations b₁w₁^(q^n)+b₂w₂^(q^n)=0 at infinitely
many indices. For two indices and b₁ ≠ 0, the corresponding 2 by 2 Moore
determinant vanishes. This necessary condition holds over any field, with
no characteristic hypothesis.

Source: https://mathoverflow.net/questions/437250
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_437250

theorem main : ∀ (K : Type*) [Field K] (q n m : ℕ) (b₁ b₂ w₁ w₂ : K),
    b₁ ≠ 0 → b₁*w₁^(q^n)+b₂*w₂^(q^n)=0 →
    b₁*w₁^(q^m)+b₂*w₂^(q^m)=0 →
    w₁^(q^n)*w₂^(q^m)=w₁^(q^m)*w₂^(q^n) := by sorry

end OMA.S_mo_437250