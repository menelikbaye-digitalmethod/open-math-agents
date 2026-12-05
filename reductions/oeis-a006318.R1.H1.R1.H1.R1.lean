import OMAReductions.R_oeis_a006318_R1_H1_R1

/-!
The lower degrees admit explicit finite-field witnesses. Separate the
finite checks from the uniform bound on the first witnessing prime.
-/

namespace OMA.R_oeis_a006318_R1_H1_R1_H1_R1

open Polynomial OMA.S_oeis_a006318

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n.Prime → n ≤ 43 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n * (n + 1) ∧
      schroderPoly p n ∣ (X ^ (p ^ n) - X : (ZMod p)[X])

def H2 : Prop :=
  ∀ n : ℕ, 43 < n → n.Prime →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n * (n + 1) ∧
      schroderPoly p n ∣ (X ^ (p ^ n) - X : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1_H1_R1.H1 := by
  intro hsmall hlarge n hn hp
  by_cases h : n ≤ 43
  · exact hsmall n hn hp h
  · exact hlarge n (Nat.lt_of_not_ge h) hp

end OMA.R_oeis_a006318_R1_H1_R1_H1_R1
