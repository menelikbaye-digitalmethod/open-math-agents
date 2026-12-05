import Mathlib

open Matrix Filter
open scoped Topology

namespace OMA.S_mo_275752

abbrev Missing (n : ℕ) := Finset (Fin n)
abbrev Observed {n : ℕ} (m : Missing n) := {i : Fin n // i ∉ m}
abbrev Covariance (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def isCorrelation {n : ℕ} (C : Covariance n) : Prop := ∀ i, C i i = 1

def observedBlock {n : ℕ} (C : Covariance n) (m : Missing n) :
    Matrix (Observed m) (Observed m) ℝ := C.submatrix Subtype.val Subtype.val

def crossColumn {n : ℕ} (C : Covariance n) (m : Missing n) :
    Matrix (Observed m) Unit ℝ :=
  Matrix.of (fun i _ ↦ ∑ j ∈ m, C i.val j)

def missingTotal {n : ℕ} (C : Covariance n) (m : Missing n) : ℝ :=
  ∑ i ∈ m, ∑ j ∈ m, C i j

noncomputable def maskRisk {n : ℕ} (C : Covariance n) (m : Missing n) : ℝ :=
  missingTotal C m - ((crossColumn C m)ᴴ * (observedBlock C m)⁻¹ * crossColumn C m) () ()

def maskLMI {n : ℕ} (C : Covariance n) (m : Missing n) (t : ℝ) :
    Matrix (Observed m ⊕ Unit) (Observed m ⊕ Unit) ℝ :=
  fromBlocks (observedBlock C m) (crossColumn C m) (crossColumn C m)ᴴ
    (diagonal (fun _ : Unit ↦ missingTotal C m - t))

def feasible {n : ℕ} (C : Covariance n) (t : Missing n → ℝ) : Prop :=
  C.PosSemidef ∧ isCorrelation C ∧ ∀ m, (maskLMI C m (t m)).PosSemidef

def expectation {n : ℕ} (law t : Missing n → ℝ) : ℝ := ∑ m, law m * t m

noncomputable def risk {n : ℕ} (law : Missing n → ℝ) (C : Covariance n) : ℝ :=
  expectation law (maskRisk C)

def marginal {n : ℕ} (law : Missing n → ℝ) (i : Fin n) : ℝ :=
  ∑ m, if i ∈ m then law m else 0

noncomputable def together (m : Missing 2) : ℝ :=
  if m = ∅ ∨ m = Finset.univ then 1/2 else 0

noncomputable def apart (m : Missing 2) : ℝ :=
  if m.card = 1 then 1/2 else 0

theorem main : ∀ n : ℕ,
    (∀ (C : Covariance n), C.PosDef → ∀ m : Missing n, ∀ t : ℝ,
      (maskLMI C m t).PosSemidef ↔ t ≤ maskRisk C m) ∧
    (∀ (law : Missing n → ℝ), (∀ m, 0 ≤ law m) →
      ∀ (C : Covariance n) (t : Missing n → ℝ), feasible C t →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let D := (1-ε) • C + ε • (1 : Covariance n)
      D.PosDef ∧ isCorrelation D ∧
        (1-ε) * expectation law t + ε * expectation law (fun m ↦ m.card) ≤ risk law D) ∧
    (∀ (law : Missing n → ℝ), (∀ m, 0 ≤ law m) → ∀ U : ℝ,
      (∀ C : Covariance n, C.PosDef → isCorrelation C → risk law C ≤ U) ↔
      (∀ (C : Covariance n) (t : Missing n → ℝ), feasible C t → expectation law t ≤ U)) ∧
    (∀ C : Covariance n, maskRisk C ∅ = 0) ∧
    (∑ m, together m = 1) ∧ (∑ m, apart m = 1) ∧
    (∀ i, marginal together i = marginal apart i) ∧
    (∀ C : Covariance 2, C.PosDef → isCorrelation C →
      risk together C = 1 + C 0 1 ∧ risk apart C = 1 - (C 0 1)^2) ∧
    IsLUB {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk together C} 2 ∧
    IsGreatest {v : ℝ | ∃ C : Covariance 2, C.PosDef ∧ isCorrelation C ∧ v = risk apart C} 1 := by
  sorry

end OMA.S_mo_275752

