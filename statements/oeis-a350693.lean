import Mathlib

/-!
# Sums of exactly k powers of a signed base

Source: https://oeis.org/A350693. A coefficient in column i is the number
of occurrences of the power b^i. Coefficients may exceed the base magnitude.
-/
namespace OMA.S_oeis_a350693

def value (b : ℤ) : List ℕ → ℤ
  | [] => 0
  | d :: ds => d + b*value b ds

def represents (b : ℤ) (k : ℕ) (z : ℤ) : Prop :=
  ∃ ds : List ℕ, ds.sum = k ∧ value b ds = z

/-- Strip the units column and divide the remaining target by b.
An empty units column at target zero can be deleted from any certificate. -/
def search (b : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, k, z => decide (k=0 ∧ z=0)
  | f+1, k, z => if k=0 then decide (z=0) else
      (List.range (k+1)).any fun d =>
        decide ((d≠0 ∨ z≠0) ∧ (z-d)%b=0) &&
          search b f (k-d) ((z-d)/b)

def admits (b : ℤ) (n : ℕ) : Prop :=
  b ≠ 0 ∧ (represents b n ((n:ℤ)^3) ∨ represents b n (-((n:ℤ)^3)))

theorem main :
    (∀ (b : ℤ) (k : ℕ) (z : ℤ), 2 ≤ b.natAbs →
      (represents b k z ↔ search b (k + z.natAbs) k z = true)) ∧
    (∃ B : Finset ℤ, (∀ b, admits b 12 ↔ b ∈ B) ∧ B.card=34 ∧
      (B.image Int.natAbs).card=28 ∧ (12^3-12 : ℕ).divisors.card=24) := by
  sorry

end OMA.S_oeis_a350693
