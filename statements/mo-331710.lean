import Mathlib

namespace OMA.S_mo_331710

def SplitsCompletely (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  Nonempty
    ((integralClosure ℤ K ⧸
        Ideal.span ({(p : integralClosure ℤ K)} : Set (integralClosure ℤ K))) ≃+*
      (Fin (Module.finrank ℚ K) → ZMod p))

-- Clearing a denominator coprime to p expresses the congruence at p.
-- `x ≠ 0` excludes the degenerate case: `0` satisfies every such congruence but is not a
-- root of unity, so the question concerns `x ∈ Kˣ`.
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
      (∀ p : ℕ, Nat.Prime p → SplitsCompletely K p →
        ∀ n : ℕ, 0 < n →
          ∃ a : integralClosure ℤ K, ∃ d : ℕ, ¬ p ∣ d ∧
            (d : K) * (x ^ (p ^ (n - 1)) - x ^ (p ^ n)) =
              (p : K) ^ (2 * n) * algebraMap (integralClosure ℤ K) K a) →
      ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by sorry

end OMA.S_mo_331710
