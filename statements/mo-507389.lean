import Mathlib

/-!
# Polynomial bounds for arithmetic progressions covered by multiples

MathOverflow user1714459 asks for a polynomial bound on the length of an integer
arithmetic progression covered by multiples of a finite set of natural numbers.
Every member of the set that divides a term must fail to divide the common
difference. A single polynomial bounds the supremum in the question exactly when
it bounds every such progression. Natural coefficients suffice since on natural
inputs any real polynomial is bounded above by one with natural coefficients.

Source: https://mathoverflow.net/q/507389 (CC BY-SA 4.0).
Formalization: @ilpoli.
-/

namespace OMA.S_mo_507389

theorem main :
    ∃ P : Polynomial ℕ, ∀ (X : Finset ℕ) (n d : ℤ) (m : ℕ),
      (∀ i : Fin m, ∃ x ∈ X, (x : ℤ) ∣ n + (i.val : ℤ) * d) →
      (∀ (i : Fin m) (x : ℕ), x ∈ X → (x : ℤ) ∣ n + (i.val : ℤ) * d → ¬ (x : ℤ) ∣ d) →
      m ≤ P.eval X.card := by
  sorry

end OMA.S_mo_507389
