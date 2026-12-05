import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2.R1 of step Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2
-- Credit: @wwise657

/-!
# Reinhart Inverse-Trace-3 Quadratic Cofactor Reduction for `Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2`

Lowers the degree-18 cubic norm-1 unit equation
`x₀^3 + A B^2 x₁^3 + A^2 B x₂^3 = 3 A B x₀ x₁ x₂ + 1`
in `OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2.H2` to the degree-12 quadratic inverse-trace-3
cofactor identity `x₀^2 = A * B * x₁ * x₂ + 1` (reflecting `x₀^2 - A B x₁ x₂ = (B V^3 - A U^3)^4`),
together with `x₀ = 9 * A * B * U^3 * V^3 + 1` and Reinhart's pure-cubic radical divisibility
congruences on `x₁` and `x₂`:

* `H1` (Quadratic inverse-trace-3 lifting to cubic norm-1 unit, standalone provable theorem):
  any `(A, B, U, V)` whose induced `(x₀, x₁, x₂)` satisfies `x₀^2 = A * B * x₁ * x₂ + 1` also
  satisfies `x₀^3 + A * B^2 * x₁^3 + A^2 * B * x₂^3 = 3 * A * B * x₀ * x₁ * x₂ + 1`.
* `H2` (Reinhart inverse-trace-3 quadratic cofactor system with trace-`x₀` formula and radical
  divisibility congruences).

We prove the full converse `trace3_of_h2` inside this module, certifying `R2.H1.R2.H2 ↔ H2`.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1

/-- Quadratic inverse-trace-3 cofactor lifting: if `(x₀, x₁, x₂)` satisfies
`x₀^2 = A * B * x₁ * x₂ + 1`, then it satisfies the cubic norm-1 unit equation. -/
def H1 : Prop :=
  ∀ A B U V : ℕ,
    let x₀ := B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3
    let x₁ := 3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)
    let x₂ := 3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)
    x₀ ^ 2 = A * B * x₁ * x₂ + 1 →
    x₀ ^ 3 + A * B ^ 2 * x₁ ^ 3 + A ^ 2 * B * x₂ ^ 3 = 3 * A * B * x₀ * x₁ * x₂ + 1

/-- Reinhart inverse-trace-3 quadratic cofactor formulation of `R2.H1.R2.H2` with explicit
`x₀ = 9 * A * B * U^3 * V^3 + 1` and pure-cubic coefficient divisibilities. -/
def H2 : Prop :=
  ∃ a b c d e f : ℕ,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    100000 < a ^ 3 * b ^ 4 * c ^ 5 ∧ 100000 < d ^ 3 * e ^ 4 * f ^ 5 ∧
    let A := b * c ^ 2
    let B := e * f ^ 2
    let U := a * b * c
    let V := d * e * f
    let x₀ := B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3
    let x₁ := 3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)
    let x₂ := 3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)
    x₀ ^ 2 = A * B * x₁ * x₂ + 1 ∧
    x₀ = 9 * A * B * U ^ 3 * V ^ 3 + 1 ∧
    3 * b * c * e ^ 2 * f ^ 2 ∣ x₁ ∧
    3 * b ^ 2 * c ^ 2 * e * f ∣ x₂

lemma sq_eq_one_of_sixth_pow_eq_one {δ : ℤ} (h6 : δ ^ 6 = 1) : δ ^ 2 = 1 := by
  have hnonneg : 0 ≤ δ ^ 2 := sq_nonneg δ
  have hcube : (δ ^ 2) ^ 3 = 1 := by linear_combination h6
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz : δ ^ 2 = 0 := by omega
    rw [hz] at hcube
    norm_num at hcube
  · have hge2 : 2 ≤ δ ^ 2 := by omega
    nlinarith [sq_nonneg (δ ^ 2 - 2)]

/-- Converse certifying losslessness: every witness to `R2.H1.R2.H2` satisfies `H2`. -/
theorem trace3_of_h2
    (h : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2.H2) : H2 := by
  rcases h with ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hb1, hb2, hnorm⟩
  refine ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hb1, hb2, ?_⟩
  dsimp only at hnorm ⊢
  set A : ℕ := b * c ^ 2
  set B : ℕ := e * f ^ 2
  set U : ℕ := a * b * c
  set V : ℕ := d * e * f
  set x₀ : ℕ := B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3
  set x₁ : ℕ := 3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)
  set x₂ : ℕ := 3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)
  set δ : ℤ := (B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3
  have hnorm_z : (x₀ : ℤ) ^ 3 + (A : ℤ) * (B : ℤ) ^ 2 * (x₁ : ℤ) ^ 3 +
      (A : ℤ) ^ 2 * (B : ℤ) * (x₂ : ℤ) ^ 3 = 3 * (A : ℤ) * (B : ℤ) * (x₀ : ℤ) * (x₁ : ℤ) * (x₂ : ℤ) + 1 := by
    exact_mod_cast hnorm
  have hid6 : (x₀ : ℤ) ^ 3 + (A : ℤ) * (B : ℤ) ^ 2 * (x₁ : ℤ) ^ 3 +
      (A : ℤ) ^ 2 * (B : ℤ) * (x₂ : ℤ) ^ 3 - 3 * (A : ℤ) * (B : ℤ) * (x₀ : ℤ) * (x₁ : ℤ) * (x₂ : ℤ) =
      δ ^ 6 := by
    dsimp [x₀, x₁, x₂, δ]
    ring
  have hδ2 : δ ^ 2 = 1 := sq_eq_one_of_sixth_pow_eq_one (by linarith)
  have hδ4 : δ ^ 4 = 1 := by linear_combination (δ ^ 2 + 1) * hδ2
  have hid4 : (x₀ : ℤ) ^ 2 - (A : ℤ) * (B : ℤ) * (x₁ : ℤ) * (x₂ : ℤ) = δ ^ 4 := by
    dsimp [x₀, x₁, x₂, δ]
    ring
  have hid2 : (x₀ : ℤ) - 9 * (A : ℤ) * (B : ℤ) * (U : ℤ) ^ 3 * (V : ℤ) ^ 3 = δ ^ 2 := by
    dsimp [x₀, δ]
    ring
  have hquad : x₀ ^ 2 = A * B * x₁ * x₂ + 1 := by
    have hz : ((x₀ ^ 2 : ℕ) : ℤ) = ((A * B * x₁ * x₂ + 1 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Nat.cast_injective hz
  have hx0_eq : x₀ = 9 * A * B * U ^ 3 * V ^ 3 + 1 := by
    have hz : (x₀ : ℤ) = ((9 * A * B * U ^ 3 * V ^ 3 + 1 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Nat.cast_injective hz
  refine ⟨hquad, hx0_eq, ?_, ?_⟩
  · refine ⟨a * d ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3), ?_⟩
    dsimp [x₁, U, V]
    ring
  · refine ⟨a ^ 2 * d * (2 * B * V ^ 3 + A * U ^ 3), ?_⟩
    dsimp [x₂, U, V]
    ring

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2.H2 := by
  rintro hLift ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hb1, hb2, hquad, _, _, _⟩
  exact ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hb1, hb2,
    hLift (b * c ^ 2) (e * f ^ 2) (a * b * c) (d * e * f) hquad⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1
