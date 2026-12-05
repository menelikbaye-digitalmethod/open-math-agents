import OMAReductions.R_Green40_green_40_f_eq_one_for_all_R1

-- Reduction Green40.green_40.f_eq_one_for_all.R1.H2.R1 of step Green40.green_40.f_eq_one_for_all.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Subspace-Density Reduction of Green's Problem 40 (`Green40`)

Eliminates `Green40.f`, `Filter.liminf`, `Green40.minDensity`, `⨅`, `ℝ≥0∞`, and `ENNReal`
division from `OMA.R_Green40_green_40_f_eq_one_for_all_R1.H2`, reducing `Green40.f r ≤ 1` for
`3 ≤ r` equivalently to the existence of arbitrarily long binary linear covering codes
`V ≤ 𝔽₂ n` satisfying the pure natural-number inequality
`k * (Nat.card V * Nat.card (Green40.hammingBall n r)) ≤ (k + 1) * 2 ^ n`.
-/

namespace OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1

def H1 : Prop :=
  (∀ r k N : ℕ, 3 ≤ r → 1 ≤ k →
    ∃ (n : ℕ) (V : Submodule (ZMod 2) (𝔽₂ n)),
      N ≤ n ∧ Green40.IsCoveringSubspace n r V ∧
      k * (Nat.card V * Nat.card (Green40.hammingBall n r)) ≤ (k + 1) * 2 ^ n) →
  (∀ r : ℕ, 3 ≤ r → Green40.f r ≤ 1)

def H2 : Prop :=
  ∀ r k N : ℕ, 3 ≤ r → 1 ≤ k →
    ∃ (n : ℕ) (V : Submodule (ZMod 2) (𝔽₂ n)),
      N ≤ n ∧ Green40.IsCoveringSubspace n r V ∧
      k * (Nat.card V * Nat.card (Green40.hammingBall n r)) ≤ (k + 1) * 2 ^ n

theorem main : H1 → H2 → OMA.R_Green40_green_40_f_eq_one_for_all_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green40_green_40_f_eq_one_for_all_R1_H2_R1
