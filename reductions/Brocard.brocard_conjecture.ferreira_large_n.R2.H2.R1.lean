import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2
import Mathlib

-- Reduction of Brocard.brocard_conjecture.ferreira_large_n.R2.H2
-- Credit: @vantawhiteout
-- Splits on p mod 3. For twin primes above 3 the residue 1 case is impossible,
-- so one of the two branches is a short contradiction step.

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R1

def H1 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime → (p + 2).Prime → p % 3 = 1 →
    4 ≤ ((Finset.Ioo (p ^ 2) ((p + 2) ^ 2)).filter Nat.Prime).card

def H2 : Prop :=
  ∀ᶠ p : ℕ in Filter.atTop, p.Prime → (p + 2).Prime → p % 3 ≠ 1 →
    4 ≤ ((Finset.Ioo (p ^ 2) ((p + 2) ^ 2)).filter Nat.Prime).card

theorem main : H1 → H2 →
    OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with p hp1 hp2
  intro hp hp2prime
  by_cases h : p % 3 = 1
  · exact hp1 hp hp2prime h
  · exact hp2 hp hp2prime h

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R1
