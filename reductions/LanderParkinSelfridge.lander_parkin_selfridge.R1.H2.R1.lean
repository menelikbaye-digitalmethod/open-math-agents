import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1

-- Reduction LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1 of step LanderParkinSelfridge.lander_parkin_selfridge.R1.H2
-- Credit: @Oceanswave

/-!
# Primitive Symmetry-Reduced Non-Existence Form of Lander–Parkin–Selfridge (`LanderParkinSelfridge`)

Rewrites `OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1.H2` in contrapositive non-existence
form (`n + m < k → ∑ i, x i ^ k ≠ ∑ j, y j ^ k`), uses left-right symmetry to assume `n ≤ m`,
and removes all common prime factors by strong descent on `∑ i, x i`, reducing the conjecture
equivalently to primitive tuples with no prime dividing every term.
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

def H1 : Prop :=
  (∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), 5 ≤ k →
    0 < n → n ≤ m → n + m < k →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    (∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)) →
    ∑ i, x i ^ k ≠ ∑ j, y j ^ k) →
  (∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), 5 ≤ k →
    0 < n → 0 < m → (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    ∑ i, x i ^ k = ∑ j, y j ^ k → k ≤ n + m)

def H2 : Prop :=
  ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), 5 ≤ k →
    0 < n → n ≤ m → n + m < k →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    (∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)) →
    ∑ i, x i ^ k ≠ ∑ j, y j ^ k

theorem main : H1 → H2 → OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1
