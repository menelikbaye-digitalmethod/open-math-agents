import Mathlib

/-!
# Analytic and finite interpolation in a p-adic field

Source: https://mathoverflow.net/questions/405950
Credit: @jaredwilder

READING CHOICES:
- The source considers a finite extension K of Q_p with residue-field size q and uniformizer π.
- Its fallback question asks for a polynomial, power series, or Laurent series taking (q/π)^i to π^i for every 0 ≤ i ≤ N.
- The first conjunct answers this finite fallback with an exact necessary-and-sufficient interpolation criterion, valid over EVERY field, hence in particular all such local fields.
- The criterion is that equal arguments (q/π)^i and (q/π)^j must have equal prescribed values π^i and π^j. When it holds, a polynomial suffices.
- The original hypotheses do not exclude the degree-one extension K = Q_2, where q = π = 2. The resulting argument q/π is 1.
- The second conjunct proves that even an arbitrary function cannot meet all infinitely many conditions for this valid source instance.
- The third conjunct proves that no polynomial can meet the conditions even up to N for any positive N in the same instance.
- The statement therefore settles the unrestricted universal-existence interpretation negatively, and gives a full criterion for every finite N across all fields.
-/

namespace OMA.S_mo_405950

theorem main :
    (∀ (K : Type) [Field K] (q π : K) (N : ℕ),
      (∃ P : Polynomial K, ∀ i : Fin (N + 1),
        P.eval ((q / π) ^ (i : ℕ)) = π ^ (i : ℕ)) ↔
      (∀ i j : Fin (N + 1),
        (q / π) ^ (i : ℕ) = (q / π) ^ (j : ℕ) →
        π ^ (i : ℕ) = π ^ (j : ℕ))) ∧
    (¬ ∃ f : ℚ_[2] → ℚ_[2], ∀ i : ℕ,
       f (((2 : ℚ_[2]) / 2) ^ i) = (2 : ℚ_[2]) ^ i) ∧
    (∀ N : ℕ, 0 < N →
      ¬ ∃ P : Polynomial ℚ_[2], ∀ i : Fin (N + 1),
        P.eval (((2 : ℚ_[2]) / 2) ^ (i : ℕ)) =
          (2 : ℚ_[2]) ^ (i : ℕ)) := by
  sorry

end OMA.S_mo_405950
