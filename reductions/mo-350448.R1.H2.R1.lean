import OMAReductions.R_mo_350448_R1

/-! A group element sending u to v and v to z can be recovered, among one
chosen transporter for each z, from the product of any two chosen elements.
This treats doubly transitive groups with uniformly bounded two-point
stabilizers. The remaining groups have no such action at the chosen bound. -/

namespace OMA.R_mo_350448_R1_H2_R1
open OMA.S_mo_350448

/-- A doubly transitive action of degree d gives a square-root bound if the
two-point stabilizer has order at most B, i.e. |G| ≤ B*d*(d-1). -/
def H1 : Prop := ∀ (B : ℕ), 0 < B → ∀ (G X : Type) [Group G] [Fintype G]
    [Fintype X] [MulAction G X], ∀ u v : X, u ≠ v →
    (∀ w z : X, w ≠ z → ∃ g : G, g • u = w ∧ g • v = z) →
    Fintype.card G ≤ B * Fintype.card X * (Fintype.card X - 1) →
    (1 / Real.sqrt (2 * B)) * Real.sqrt (Fintype.card G) ≤ (Sid G : ℝ)

/-- For one fixed bound B, handle the eligible groups for which every doubly
transitive action on at least two points has two-point stabilizer larger than B. -/
def H2 : Prop := ∃ B : ℕ, 0 < B ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (G : Type) [Group G] [Fintype G],
    (∀ H : Subgroup G, H.index ≤ 2 → ¬ ∀ x y : H, x*y = y*x) →
    (∀ (X : Type) [Fintype X] [MulAction G X], ∀ u v : X, u ≠ v →
      (∀ w z : X, w ≠ z → ∃ g : G, g • u = w ∧ g • v = z) →
      B * Fintype.card X * (Fintype.card X - 1) < Fintype.card G) →
    c * Real.sqrt (Fintype.card G) ≤ (Sid G : ℝ)

theorem main : H1 → H2 → OMA.R_mo_350448_R1.H2 := by
  intro solved
  rintro ⟨B, hB, c, hc, residual⟩
  let a : ℝ := 1 / Real.sqrt (2 * B)
  have apos : 0 < a := by dsimp [a]; positivity
  refine ⟨min a c, lt_min apos hc, ?_⟩
  intro G _ _ eligible
  have pos := Real.sqrt_nonneg (Fintype.card G)
  by_cases large : ∀ (X : Type) [Fintype X] [MulAction G X], ∀ u v : X, u ≠ v →
      (∀ w z : X, w ≠ z → ∃ g : G, g • u = w ∧ g • v = z) →
      B * Fintype.card X * (Fintype.card X - 1) < Fintype.card G
  · exact (mul_le_mul_of_nonneg_right (min_le_right a c) pos).trans (residual G eligible large)
  · push Not at large
    obtain ⟨X, fin, act, u, v, uv, move, bound⟩ := large
    let _ := fin
    let _ := act
    exact (mul_le_mul_of_nonneg_right (min_le_left a c) pos).trans
      (solved B hB G X u v uv move bound)

end OMA.R_mo_350448_R1_H2_R1
