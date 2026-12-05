import OMAReductions.R_mo_487119_R1
import Mathlib

/-! Split the converse direction (H2 of mo-487119.R1) by whether k is prime.
H1: for prime k, finalB k = k forces 2k - 1 and 3k - 2 prime. This is a direct analysis of the
fold: the least prime factor r of 2k - 1 (resp. an odd multiple of the least prime factor of
3k - 2 in the window [k + 2, 2k - 3]) makes the second coordinate jump by more than 1.
H2: finalB k = k forces k prime. This is the remaining hard part.
Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2). -/
namespace OMA.R_mo_487119_R1_H2_R1
open OMA.S_mo_487119

def H1 : Prop := ∀ k : ℕ, k % 2 = 1 → k.Prime → finalB k = k →
    (2 * k - 1).Prime ∧ (3 * k - 2).Prime

def H2 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → finalB k = k → k.Prime

theorem main : H1 → H2 → OMA.R_mo_487119_R1.H2 := by
  intro h1 h2 k hk hk1 _ hfin
  have hp := h2 k hk hk1 hfin
  exact ⟨hp, h1 k hk hp hfin⟩

end OMA.R_mo_487119_R1_H2_R1
