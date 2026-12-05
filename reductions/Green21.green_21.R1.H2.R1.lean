import OMAReductions.R_Green21_green_21_R1

/-!
# Reduction Green21.green_21.R1.H2.R1

For Rado's boundedness conjecture with `3 ≤ k` variables and `¬ RadoCondition a`,
every tuple whose coefficients all have the same sign admits a 1-colouring with no
monochromatic positive solution (since `∑ a_i x_i` is strictly positive or strictly
negative whenever all `x_i > 0`). Discharging both definite-sign cases and unfolding
`minColours` via `Nat.sInf_le` reduces `H2` to exhibiting an explicit `B k`-colouring
for mixed-sign tuples with nonzero nonempty subset sums.
-/

namespace OMA.R_Green21_green_21_R1_H2_R1

open Green21

def H1 : Prop :=
  (∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ), 3 ≤ k →
    (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0) →
    (∃ i : Fin k, 0 < a i) → (∃ j : Fin k, a j < 0) →
    ∃ col : ℕ → Fin (B k), ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i : Fin k, a i * (x i : ℤ) ≠ 0) →
  (∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ), 3 ≤ k → ¬ RadoCondition a → minColours a ≤ B k)

def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ), 3 ≤ k →
    (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0) →
    (∃ i : Fin k, 0 < a i) → (∃ j : Fin k, a j < 0) →
    ∃ col : ℕ → Fin (B k), ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
      (∀ i j, col (x i) = col (x j)) → ∑ i : Fin k, a i * (x i : ℤ) ≠ 0

theorem main : H1 → H2 → OMA.R_Green21_green_21_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green21_green_21_R1_H2_R1
