import Mathlib

/-!
# Marginal law of the diagonal of an inverse Wishart matrix

Source: https://mathoverflow.net/questions/63316

The question asks for the joint distribution of the diagonal (x_11, ..., x_pp) of an inverse
Wishart matrix X with ν degrees of freedom and scale S. With X written as D R D, D the diagonal
of square roots of the x_i and R a correlation matrix, `main` states that the diagonal has the
density ∏_{i<j} √(x_i x_j) · (∏ x_i)^(-(ν+p+1)/2) times the integral, over correlation
matrices R, of the inverse Wishart density with scale D⁻¹ S D⁻¹ evaluated at R; the
normalising constant c is left free.
-/

open scoped BigOperators ENNReal
open MeasureTheory Matrix

namespace OMA.S_mo_63316

abbrev Diag (p : ℕ) := Fin p → ℝ
abbrev Off (p : ℕ) := {ij : Fin p × Fin p // ij.1 < ij.2}
abbrev Cov (p : ℕ) := Matrix (Fin p) (Fin p) ℝ

def fromCoords {p : ℕ} (x : Diag p) (z : Off p → ℝ) : Cov p :=
  fun i j ↦ if h : i < j then z ⟨(i,j),h⟩ else if h : j < i then z ⟨(j,i),h⟩ else x i

def correlation {p : ℕ} (r : Off p → ℝ) : Cov p := fromCoords (fun _ ↦ 1) r

noncomputable def sd {p : ℕ} (x : Diag p) : Cov p := diagonal (fun i ↦ Real.sqrt (x i))

noncomputable def weight {p : ℕ} (x : Diag p) (a : Off p) : ℝ :=
  Real.sqrt (x a.val.1)*Real.sqrt (x a.val.2)

open Classical in
noncomputable def wishartDensity {p : ℕ}
    (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) (X : Cov p) : ℝ≥0∞ :=
  if X.PosDef then c * ENNReal.ofReal
    (X.det ^ (-(ν+p+1)/2) * Real.exp (-(S*X⁻¹).trace/2)) else 0

noncomputable def inverseWishartLaw {p : ℕ} (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) :
    Measure (Diag p × (Off p → ℝ)) :=
  (volume.prod volume).withDensity (fun z ↦ wishartDensity S ν c (fromCoords z.1 z.2))

noncomputable def diagonalDensity {p : ℕ}
    (S : Cov p) (ν : ℝ) (c : ℝ≥0∞) (x : Diag p) : ℝ≥0∞ :=
  if ∀ i, 0 < x i then
    ENNReal.ofReal (∏ a : Off p, weight x a) *
      ENNReal.ofReal ((∏ i, x i) ^ (-(ν+p+1)/2)) *
      ∫⁻ r : Off p → ℝ, wishartDensity ((sd x)⁻¹*S*(sd x)⁻¹) ν c (correlation r)
  else 0

theorem main : ∀ (p : ℕ) (S : Cov p) (ν : ℝ) (c : ℝ≥0∞),
    Measurable (diagonalDensity S ν c) ∧
    Measure.map Prod.fst (inverseWishartLaw S ν c) = volume.withDensity (diagonalDensity S ν c) ∧
    (∀ (x : Diag p) (r : Off p → ℝ), (∀ i, 0<x i) →
      let X := fromCoords x (fun a ↦ weight x a*r a)
      let R := correlation r
      X.PosDef ↔ R.PosDef) ∧
    (∀ (x : Diag p) (r : Off p → ℝ), (∀ i, 0<x i) →
      let X := fromCoords x (fun a ↦ weight x a*r a)
      X.det = (∏ i, x i)*(correlation r).det ∧
      (S*X⁻¹).trace = ((sd x)⁻¹*S*(sd x)⁻¹*(correlation r)⁻¹).trace) := by
  sorry

end OMA.S_mo_63316
