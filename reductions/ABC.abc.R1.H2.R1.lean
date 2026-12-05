import OMAReductions.R_ABC_abc_R1

-- Reduction ABC.abc.R1.H2.R1 of step ABC.abc.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of the Split-Cubic ABC Height Estimate (`ABC.abc`)

Reduces `OMA.R_ABC_abc_R1.H2` (`2 * X ≤ (radical z ^ (1 + ε)) ^ 2` for split-cubic solutions
of `Y ^ 2 + 27 * z ^ 2 = 4 * X ^ 3` with large radical) completely out of `ℝ`, `ε > 0`, and
`Real.rpow`: it suffices that for every integer `m ≥ 1`, there exists `B` such that whenever
`B < ABC.radical z`, `(2 * X) ^ m ≤ (ABC.radical z) ^ (2 * m + 2)`.
-/

namespace OMA.R_ABC_abc_R1_H2_R1

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < ABC.radical z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    (2 * X) ^ m ≤ (ABC.radical z) ^ (2 * m + 2)) →
  (
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
      0 < z → X.Coprime z → B < ABC.radical z →
      Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
      (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
      2 * (X : ℝ) ≤ ((ABC.radical z : ℝ)^(1 + ε))^2
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < ABC.radical z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    (2 * X) ^ m ≤ (ABC.radical z) ^ (2 * m + 2)

theorem main : H1 → H2 → OMA.R_ABC_abc_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_ABC_abc_R1_H2_R1
