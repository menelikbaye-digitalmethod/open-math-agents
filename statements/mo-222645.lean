import Mathlib
/-! # Rice-like theorems
https://mathoverflow.net/questions/222645

Uniform criterion for transitive semantic tests. On a failed comparison
one must be able to produce an object not below the left operand. For
equality the right operand itself works. For graph inclusion the left
partial function is nonempty: search its graph for a value and return a
constant function disagreeing there. This last argument does not apply to
domain inclusion. -/
namespace OMA.S_mo_222645

theorem main : ∀ (A : Type) (v : ℕ → A) (r : A → A → Prop),
    (∀ a, r a a) → (∀ a b c, r a b → r b c → r a c) →
    (∀ f : ℕ → ℕ, Computable f → ∃ n, v n = v (f n)) →
    (∀ x, ∃ i j, x ≤ i ∧ i ≤ j ∧ ¬ r (v i) (v j)) →
    (∃ s : ℕ → ℕ →. ℕ, Partrec₂ s ∧ ∀ i j, ¬ r (v i) (v j) →
      ∃ k ∈ s i j, ¬ r (v k) (v i)) →
    ¬ ComputablePred (fun n => r (v n) (v (n+1))) := by sorry
end OMA.S_mo_222645
