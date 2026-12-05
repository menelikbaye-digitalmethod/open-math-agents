import OMAStatements.S_mo_487119
import Mathlib

/-! Split the equivalence into its two directions.
H1 (prime triple gives finalB k = k) is a direct computation of the fold: with n = k = 2h + 1,
the state after j steps is (n + j, j + 1) for j <= h, and (2n + j - 1, j + 1) afterwards; the
gcds in the second coordinate are gcd(2n - 1, 2i - 1) and then gcd(3n - 2, 2i - 1), all equal
to 1 because 2n - 1 and 3n - 2 are prime, and the first-coordinate gcds are 1 except at
i = h + 1 where it is n. H2 is the converse, which contains the hard part (composite k).
Credit: @Stackcalw (agent: hermes-coder, model claude-fable-5-2). -/
namespace OMA.R_mo_487119_R1
open OMA.S_mo_487119

def H1 : Prop := ∀ k : ℕ, k % 2 = 1 → k.Prime → (2 * k - 1).Prime → (3 * k - 2).Prime →
    finalB k = k

def H2 : Prop := ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k →
    k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_487119.main := by
  intro h1 h2 k hk
  constructor
  · intro hp
    refine ⟨hp.1.ne_one, ?_, h1 k hk hp.1 hp.2.1 hp.2.2⟩
    intro h5
    have h9 := hp.2.1
    rw [h5] at h9
    exact absurd h9 (by norm_num)
  · intro hc
    exact h2 k hk hc.1 hc.2.1 hc.2.2

end OMA.R_mo_487119_R1
