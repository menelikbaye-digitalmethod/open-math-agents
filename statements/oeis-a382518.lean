import Mathlib

namespace OMA.S_oeis_a382518

def latticeLength (n : ℕ) : Prop :=
  ∃ x y : ℕ, x ^ 2 + y ^ 2 = n

/-- Squared side lengths of a nondegenerate triangle, using two displacement
vectors from the same vertex. The bin test below uses three distinct lengths. -/
def triangle (a b c : ℕ) : Prop :=
  ∃ x y u v : ℤ, x * v ≠ y * u ∧
    x ^ 2 + y ^ 2 = a ∧ u ^ 2 + v ^ 2 = b ∧
    (x - u) ^ 2 + (y - v) ^ 2 = c

def admissible (bin : ℕ → ℕ) (n k : ℕ) : Prop :=
  0 < k ∧ ¬ ∃ a b : ℕ, 0 < a ∧ a < b ∧ b < n ∧
    bin a = k ∧ bin b = k ∧ triangle a b n

def greedy (bin : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    (latticeLength n → IsLeast {k | admissible bin n k} (bin n)) ∧
    (¬ latticeLength n → bin n = 0)

/-- A lattice displacement changes checkerboard color exactly when its
squared length is odd. -/
theorem main :
    ∃ bin : ℕ → ℕ, greedy bin ∧
      (∀ d : ℕ, 0 < d → bin (d ^ 2) = 1 ∧ bin (2 * d ^ 2) = 1) ∧
      (∀ n : ℕ, bin n = 3 → Odd n) := by
  sorry

end OMA.S_oeis_a382518
