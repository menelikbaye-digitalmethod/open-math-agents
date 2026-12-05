import OMAReductions.R_oeis_a007063_R1
import Mathlib

-- Reduction oeis-a007063.R1.H1.R1 of the step oeis-a007063.R1.H1.
-- A label of value n first enters the shuffled part of the array at row
-- i = (n + 1) / 3 + 1, at column p = n + 1 - i, where the distance from the
-- right edge, d = 2 * i - p, is 1, 2 or 3 according to n mod 3.  This file
-- splits the open step H1 (every such right-edge trajectory hits the
-- diagonal) into the three possible entry distances.  The split is exact:
-- each H below is a literal special case of R1's H1.
-- Credit: @hafidh561

namespace OMA.R_oeis_a007063_R1_H1_R1

/-- Right-edge entry with distance 1: p = 2 * i - 1. -/
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 1 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

/-- Right-edge entry with distance 2: p = 2 * i - 2. -/
def H2 : Prop :=
  ∀ i : ℕ, 2 ≤ i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 2 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

/-- Right-edge entry with distance 3: p = 2 * i - 3. -/
def H3 : Prop :=
  ∀ i : ℕ, 2 ≤ i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 3 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007063_R1.H1 := by
  intro h1 h2 h3 i p hi hp hlt hentry f hf step
  have hcases : p = 2 * i - 1 ∨ p = 2 * i - 2 ∨ p = 2 * i - 3 := by omega
  rcases hcases with h | h | h
  · exact h1 i hi f (hf.trans h) step
  · exact h2 i (by omega) f (hf.trans h) step
  · exact h3 i (by omega) f (hf.trans h) step

end OMA.R_oeis_a007063_R1_H1_R1
