import Mathlib

/-!
# Two factors larger than the search bound

In the counting question, if n ≤ x and both positive factors p,q are
strictly larger than x, then pq cannot divide n²+1. Thus the counted set is
empty whenever its lower bound forces both prime factors to exceed x. This
covers an extreme parameter range, not the range α close to 1 from below.

Source: https://mathoverflow.net/questions/401078
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_401078

theorem main : ∀ x n p q : ℕ, 0 < x → n ≤ x → x < p → x < q →
    ¬ p * q ∣ n ^ 2 + 1 := by sorry

end OMA.S_mo_401078