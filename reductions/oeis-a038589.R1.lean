import OMAStatements.S_oeis_a038589

/-!
# A038589 reduced to chord quadrature and endpoint cancellation

H1 is the exact sum of integer row lengths obtained by flooring the two roots
of `y^2 + x*y + x^2 ≤ n`.
H2 controls the smooth chord sum against the ellipse area.
H3 controls the aggregate endpoint-floor discrepancy.
-/

namespace OMA.R_oeis_a038589_R1

open Filter Asymptotics

/-- Exact one-dimensional slicing by the integer first coordinate. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ,
    (OMA.S_oeis_a038589.a n : ℝ) =
      ∑ x ∈ Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
          (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ),
        (((Int.toNat
          (⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2) - (x : ℝ)) / 2⌋ -
            ⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2)) / 2⌉ + 1)) : ℝ))

/-- The smooth sum of vertical chord lengths has the ellipse area asymptotic
with the conjectured quarter-power error. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ =>
      (∑ x ∈ Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
          (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ),
        Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2)) -
        2 * Real.pi / Real.sqrt 3 * n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)

/-- The summed floor/ceiling endpoint discrepancy is of quarter-power size. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (fun n : ℕ =>
      ∑ x ∈ Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
          (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ),
        (((Int.toNat
          (⌊(Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2) - (x : ℝ)) / 2⌋ -
            ⌈(-(x : ℝ) - Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2)) / 2⌉ + 1)) : ℝ) -
        Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ)^2))) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a038589.main := by
  classical
  intro hRows hSmooth hEndpoints
  intro ε hε
  have hs := hSmooth ε hε
  have he := hEndpoints ε hε
  convert he.add hs using 1 <;> try rfl
  funext n
  simp only [hRows n, Finset.sum_sub_distrib]
  ring

end OMA.R_oeis_a038589_R1
