import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2

-- Reduction Erdos366.erdos_366.variants.weaker.R2.H1.R2 of step Erdos366.erdos_366.variants.weaker.R2.H1
-- Credit: @Saschadss

/-!
# Reinhart Pure-Cubic Norm-1 Unit Reduction for `Erdos366.erdos_366.variants.weaker.R2.H1`

Whereas `R2.H1.R1` maps `a^3 b^4 c^5 + 1 = d^3 e^4 f^5` to an elliptic curve `y^2 + K y = x^3`,
this reduction embeds every solution into the norm-1 unit group of the pure cubic order
`ℤ[∛(A B^2)]` (`A = b c^2`, `B = e f^2`, `U = a b c`, `V = d e f`) via the exact sixth-power
circulant norm identity:
`x₀^3 + A B^2 x₁^3 + A^2 B x₂^3 - 3 A B x₀ x₁ x₂ = (B V^3 - A U^3)^6`,
where `x₀ = B^2 V^6 + A^2 U^6 + 7 A B U^3 V^3`,
`x₁ = 3 U V^2 (B V^3 + 2 A U^3)`, and `x₂ = 3 U^2 V (2 B V^3 + A U^3)`:

* `H1` (Pure-cubic circulant norm-1 unit inversion, standalone provable theorem):
  any `(A, B, U, V)` whose positive cubic coordinates `(x₀, x₁, x₂)` have norm `1` satisfies
  `|B V^3 - A U^3| = 1`, i.e. `A U^3 + 1 = B V^3 ∨ B V^3 + 1 = A U^3`.
* `H2` (Existence of a pure-cubic norm-1 unit of radical-divisible shape above `10^5`):
  existence of positive `(a, b, c, d, e, f)` above `10^5` whose induced pure-cubic coordinates
  `(x₀, x₁, x₂)` satisfy the norm-1 unit equation `x₀^3 + A B^2 x₁^3 + A^2 B x₂^3 = 3 A B x₀ x₁ x₂ + 1`.

We also prove the exact converse `cubic_unit_of_r2h1` inside this file, certifying that `H2` is
100% lossless (`R2.H1 ↔ H2`).
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2

/-- Pure-cubic circulant norm-1 unit inversion: if `(x₀, x₁, x₂)` constructed from `(A, B, U, V)`
satisfies the norm-1 unit equation `x₀^3 + A B^2 x₁^3 + A^2 B x₂^3 = 3 A B x₀ x₁ x₂ + 1`, then
`A * U^3` and `B * V^3` are consecutive integers. -/
def H1 : Prop :=
  ∀ A B U V : ℕ,
    let x₀ := B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3
    let x₁ := 3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)
    let x₂ := 3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)
    x₀ ^ 3 + A * B ^ 2 * x₁ ^ 3 + A ^ 2 * B * x₂ ^ 3 = 3 * A * B * x₀ * x₁ * x₂ + 1 →
    A * U ^ 3 + 1 = B * V ^ 3 ∨ B * V ^ 3 + 1 = A * U ^ 3

/-- Reinhart pure-cubic norm-1 unit formulation of `R2.H1`. -/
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
    x₀ ^ 3 + A * B ^ 2 * x₁ ^ 3 + A ^ 2 * B * x₂ ^ 3 = 3 * A * B * x₀ * x₁ * x₂ + 1

/-- Converse certifying losslessness: every solution to `R2.H1` yields a pure-cubic norm-1 unit
witnessing `H2`. -/
theorem cubic_unit_of_r2h1 (h : OMA.R_Erdos366_erdos_366_variants_weaker_R2.H1) : H2 := by
  rcases h with ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hbound, hgap⟩
  refine ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hbound, by omega, ?_⟩
  dsimp only
  set A : ℕ := b * c ^ 2
  set B : ℕ := e * f ^ 2
  set U : ℕ := a * b * c
  set V : ℕ := d * e * f
  set x₀ : ℕ := B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3
  set x₁ : ℕ := 3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)
  set x₂ : ℕ := 3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)
  have hdiff : (B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3 = 1 := by
    have h1 : B * V ^ 3 = A * U ^ 3 + 1 := by
      calc
        B * V ^ 3 = d ^ 3 * e ^ 4 * f ^ 5 := by dsimp [B, V]; ring
        _ = a ^ 3 * b ^ 4 * c ^ 5 + 1 := hgap.symm
        _ = A * U ^ 3 + 1 := by dsimp [A, U]; ring
    have h1z : ((B * V ^ 3 : ℕ) : ℤ) = ((A * U ^ 3 + 1 : ℕ) : ℤ) := congrArg Nat.cast h1
    push_cast at h1z
    linarith
  have hid : (x₀ : ℤ) ^ 3 + (A : ℤ) * (B : ℤ) ^ 2 * (x₁ : ℤ) ^ 3 +
      (A : ℤ) ^ 2 * (B : ℤ) * (x₂ : ℤ) ^ 3 - 3 * (A : ℤ) * (B : ℤ) * (x₀ : ℤ) * (x₁ : ℤ) * (x₂ : ℤ) =
      ((B : ℤ) * (V : ℤ) ^ 3 - (A : ℤ) * (U : ℤ) ^ 3) ^ 6 := by
    dsimp [x₀, x₁, x₂]
    ring
  rw [hdiff, one_pow] at hid
  have hgoal_z : ((x₀ ^ 3 + A * B ^ 2 * x₁ ^ 3 + A ^ 2 * B * x₂ ^ 3 : ℕ) : ℤ) =
      ((3 * A * B * x₀ * x₁ * x₂ + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Nat.cast_injective hgoal_z

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R2.H1 := by
  rintro hInv ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hb1, hb2, hnorm⟩
  have hAU : (b * c ^ 2) * (a * b * c) ^ 3 = a ^ 3 * b ^ 4 * c ^ 5 := by ring
  have hBV : (e * f ^ 2) * (d * e * f) ^ 3 = d ^ 3 * e ^ 4 * f ^ 5 := by ring
  rcases hInv (b * c ^ 2) (e * f ^ 2) (a * b * c) (d * e * f) hnorm with h1 | h2
  · rw [hAU, hBV] at h1
    exact ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hb1, h1⟩
  · rw [hAU, hBV] at h2
    exact ⟨d, e, f, a, b, c, hd, he, hf, ha, hb, hc, hb2, h2⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2
