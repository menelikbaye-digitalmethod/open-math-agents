import Mathlib

/-!
# OEIS A399898: Infinitely many missed sums in the grasshopper barrycade

Source: https://oeis.org/A399898
Reference: https://arxiv.org/abs/2609.18476

Each row is built in stages. The next target is its least unused
positive integer. Append
the least eligible helper followed by the target. A helper must be
unused and must make both new sums avoid all earlier rows.
-/

namespace OMA.S_oeis_a399898

def sumPrefix (rows : ℕ → ℕ → ℕ) (r c : ℕ) : ℕ :=
  (Finset.range c).sum (rows r)

def Available (rows : ℕ → ℕ → ℕ) (r value : ℕ) : Prop :=
  ∀ i < r, ∀ c : ℕ, 0 < c → sumPrefix rows i c ≠ value

def Fresh (row : ℕ → ℕ) (c x : ℕ) : Prop :=
  0 < x ∧ ∀ j < c, row j ≠ x

def Helper (rows : ℕ → ℕ → ℕ) (r c k x : ℕ) : Prop :=
  Fresh (rows r) c x ∧ x ≠ k ∧
    Available rows r (sumPrefix rows r c + x) ∧
    Available rows r (sumPrefix rows r c + x + k)

def IsConstruction (rows : ℕ → ℕ → ℕ) : Prop :=
  ∀ r b : ℕ, ∃ k,
    IsLeast {x | Fresh (rows r) (2 * b) x} k ∧
    IsLeast {x | Helper rows r (2 * b) k x} (rows r (2 * b)) ∧
    rows r (2 * b + 1) = k

theorem main :
    ∃ rows : ℕ → ℕ → ℕ, IsConstruction rows ∧
      {s : ℕ | 0 < s ∧ ∀ r c : ℕ, 0 < c → sumPrefix rows r c ≠ s}.Infinite := by
  sorry

end OMA.S_oeis_a399898

