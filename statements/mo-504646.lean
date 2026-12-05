import Mathlib

/-!
# Chromatic boundedness for order-three Davenport–Schinzel sequence graphs

Source: https://mathoverflow.net/questions/504646, the second question.
The forbidden alternating pattern is a subsequence at five strictly
increasing positions. Adjacency is between distinct consecutive symbols.
-/

namespace OMA.S_mo_504646

def HasAlternation {m n : ℕ} (word : Fin m → Fin n) : Prop :=
  ∃ a b c d e : Fin m, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    word a = word c ∧ word c = word e ∧ word b = word d ∧ word a ≠ word b

theorem main :
    ∃ C : ℕ, 0 < C ∧ ∀ (m n : ℕ) (word : Fin m → Fin n), ¬ HasAlternation word →
      ∃ color : Fin n → Fin C, ∀ i j : Fin m,
        i.val + 1 = j.val → word i ≠ word j → color (word i) ≠ color (word j) := by
  sorry

end OMA.S_mo_504646
