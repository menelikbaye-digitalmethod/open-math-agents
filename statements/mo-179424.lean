import Mathlib

/-!
# A no-three-collinear lattice set

For every prime p, the p points (x, x² mod p), 0 ≤ x < p, lie in the
integer grid [0,p-1]² and no three distinct points are collinear. This gives
a concrete lower-bound construction relevant to the question; for any
collinearity allowance at least two it is admissible.

Source: https://mathoverflow.net/questions/179424
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_179424

def points (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range p).image (fun x => (x, x ^ 2 % p))

theorem main : ∀ p : ℕ, Nat.Prime p → (points p).card = p ∧
    (∀ z ∈ points p, z.1 < p ∧ z.2 < p) ∧
    (∀ a ∈ points p, ∀ b ∈ points p, ∀ c ∈ points p,
      a ≠ b → b ≠ c → c ≠ a →
      (a.1 : ℤ) * ((b.2 : ℤ) - c.2) + (b.1 : ℤ) * ((c.2 : ℤ) - a.2) +
        (c.1 : ℤ) * ((a.2 : ℤ) - b.2) ≠ 0) := by sorry

end OMA.S_mo_179424