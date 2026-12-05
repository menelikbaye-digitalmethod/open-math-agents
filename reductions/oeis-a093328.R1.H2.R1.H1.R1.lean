import OMAReductions.R_oeis_a093328_R1_H2_R1

/-!
# Reduction oeis-a093328.R1.H2.R1.H1.R1: base split in the 1 (mod 4) family

The parent excludes `k^p = 2 n^2 + 3` when `p ≥ 5` is prime, `p ≡ 1 (mod 4)` and
`k ≡ 1 (mod 4)`. The congruence on the base leaves two families: the special
base `k = 1` (H1) and the bases `k ≥ 5` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a093328_R1_H2_R1_H1_R1

/-- The special base `k = 1`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 → (1 : ℕ) ^ p ≠ 2 * n ^ 2 + 3

/-- Bases `k ≥ 5` with `k ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ n k p : ℕ, p.Prime → 5 ≤ p → p % 4 = 1 → 5 ≤ k → k % 4 = 1 → k ^ p ≠ 2 * n ^ 2 + 3

theorem main : H1 → H2 → OMA.R_oeis_a093328_R1_H2_R1.H1 := by
  intro h1 h2 n k p hp hp5 hp4 hk4
  have : k = 1 ∨ 5 ≤ k := by omega
  rcases this with hk1 | hge5
  · subst hk1
    exact h1 n p hp hp5 hp4
  · exact h2 n k p hp hp5 hp4 hge5 hk4

end OMA.R_oeis_a093328_R1_H2_R1_H1_R1
