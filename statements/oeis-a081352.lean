import Mathlib

namespace OMA.S_oeis_a081352

/-- La Haye's perturbation on numerator-denominator pairs. -/
def f (a b D : ℕ) : ℚ := (a:ℚ)/b + (Nat.gcd a b:ℚ)/D

/-- Compare the fraction values, then the original numerators when values tie. -/
def before (a b c d : ℕ) : Prop := a*d < c*b ∨ (a*d=c*b ∧ a<c)

def preserves (n D : ℕ) : Prop :=
  ∀ a b c d : ℕ, 0<a → a<b → b≤n → 0<c → c<d → d≤n →
    (before a b c d ↔ f a b D < f c d D)

/-- The piecewise conjectured least denominator. -/
def threshold (n : ℕ) : ℕ :=
  if n%2=0 then (n-2)*(n-1)+1 else n*(n-3)+1

theorem main : ∀ n : ℕ, 4≤n →
    (∀ D : ℕ, 0 < D → (preserves n D ↔ threshold n ≤ D)) ∧
    IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n) ∧
    (threshold n : ℤ) =
      ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3) := by
  sorry

end OMA.S_oeis_a081352
