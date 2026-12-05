import Mathlib

/-!
# MathOverflow 312003

Source: https://mathoverflow.net/questions/312003

Given any integer n ≥ 1, let E, F be two subsets of the 2-element subsets
{i, j} with 1 ≤ i < j ≤ n, such that every two sets in F are disjoint.
The source notes that the integral over 1 < |z| < 2 of the E-product alone
is nonzero, and asks whether it is possible that the integral of that
product times ∏_{{i,j} ∈ F} |z_i - z_j|² equals 0.

Here ℂⁿ is formalized as the Euclidean space ℝ^{n × 2}, with the Euclidean
norm matching |z| = √(|z₁|² + ⋯ + |zₙ|²), and Lebesgue measure as volume.
The integrand is taken to be 0 on the measure-zero set where some coordinate
vanishes, so that the quotients zᵢ/zⱼ are defined.
-/

open scoped ENNReal
open Complex MeasureTheory Matrix

namespace OMA.S_mo_312003

/-- Identify `ℂⁿ` with the real Euclidean space of dimension `2n`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 2)

/-- The `i`-th complex coordinate of a point of `Space n`. -/
noncomputable def coord {n : ℕ} (z : Space n) (i : Fin n) : ℂ :=
  z (i, 0) + I * z (i, 1)

/-- The open annulus `1 < |z| < 2`. -/
def annulus (n : ℕ) : Set (Space n) := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

/-- The complex factor `zᵢ/zⱼ + zⱼ/zᵢ - 2`, as a function of an unordered pair. -/
noncomputable def pairQuotient {n : ℕ} (z : Space n) : Sym2 (Fin n) → ℂ :=
  Sym2.lift ⟨fun i j => coord z i / coord z j + coord z j / coord z i - 2,
    fun i j => by ring⟩

/-- The real factor `|zᵢ - zⱼ|²`, as a function of an unordered pair. -/
noncomputable def pairDistSq {n : ℕ} (z : Space n) : Sym2 (Fin n) → ℂ :=
  Sym2.lift ⟨fun i j => (‖coord z i - coord z j‖ : ℂ) ^ 2,
    fun i j => by simp [norm_sub_rev]⟩

/-- The integrand of the integral in the question. -/
noncomputable def integrand {n : ℕ} (E F : Finset (Sym2 (Fin n))) (z : Space n) : ℂ :=
  if ∀ i : Fin n, coord z i ≠ 0 then
    (E.prod fun e => pairQuotient z e) * (F.prod fun e => pairDistSq z e)
  else
    0

/-- Two edges of `F` are vertex-disjoint. -/
def Matching {n : ℕ} (F : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint {i | i ∈ e} {i | i ∈ f}

theorem main :
    ∃ (n : ℕ) (hn : 1 ≤ n) (E F : Finset (Sym2 (Fin n))),
      (∀ e ∈ E, ¬ e.IsDiag) ∧
      (∀ e ∈ F, ¬ e.IsDiag) ∧
      Matching F ∧
      ∫ z in annulus n, integrand E F z = (0 : ℂ) := by
  sorry

end OMA.S_mo_312003
