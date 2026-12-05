import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Compatibility of two overlapping isotropic qubit marginals

Source: https://mathoverflow.net/questions/394635

For a three-qubit state, prescribe the same isotropic state on AB and BC.
The overlap on B is maximally mixed. The two marginals admit a common
extension exactly when their fidelity with the standard Bell state lies
between 0 and 3/4, and the extension at 3/4 is unique. The threshold is
the qubit two-copy specialization of isotropic shareability by Johnson
and Viola (https://arxiv.org/abs/1305.1342).
-/

open Matrix
open scoped BigOperators ComplexOrder Complex.SMul

namespace OMA.S_mo_394635

abbrev QubitsTwo := Fin 4
abbrev QubitsThree := Fin 8

noncomputable def bell : Matrix QubitsTwo QubitsTwo ℂ :=
  fun i j ↦ if (i.val = 0 ∨ i.val = 3) ∧ (j.val = 0 ∨ j.val = 3) then 1 / 2 else 0

/-- The eigenvalues are `f` in the Bell direction and `(1 - f) / 3` in its complement. -/
noncomputable def isotropic (f : ℝ) : Matrix QubitsTwo QubitsTwo ℂ :=
  f • bell + ((1 - f) / 3 : ℝ) • (1 - bell)

/-- The first qubit of a two-qubit matrix. -/
noncomputable def marginalFirst (σ : Matrix QubitsTwo QubitsTwo ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ ∑ c : Fin 2, σ (Fin.ofNat 4 (2 * i.val + c.val)) (Fin.ofNat 4 (2 * j.val + c.val))

/-- The second qubit of a two-qubit matrix. -/
noncomputable def marginalSecond (σ : Matrix QubitsTwo QubitsTwo ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ ∑ a : Fin 2, σ (Fin.ofNat 4 (2 * a.val + i.val)) (Fin.ofNat 4 (2 * a.val + j.val))

/-- Keep AB and trace out C, with A the most significant qubit. -/
noncomputable def marginalAB (ρ : Matrix QubitsThree QubitsThree ℂ) :
    Matrix QubitsTwo QubitsTwo ℂ :=
  fun i j ↦ ∑ c : Fin 2, ρ (Fin.ofNat 8 (2 * i.val + c.val)) (Fin.ofNat 8 (2 * j.val + c.val))

/-- Keep BC and trace out A. -/
noncomputable def marginalBC (ρ : Matrix QubitsThree QubitsThree ℂ) :
    Matrix QubitsTwo QubitsTwo ℂ :=
  fun i j ↦ ∑ a : Fin 2, ρ (Fin.ofNat 8 (4 * a.val + i.val)) (Fin.ofNat 8 (4 * a.val + j.val))

def IsDensity (ρ : Matrix QubitsThree QubitsThree ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

theorem main :
    (∀ f : ℝ, marginalFirst (isotropic f) = (1 / 2 : ℝ) • 1 ∧
      marginalSecond (isotropic f) = (1 / 2 : ℝ) • 1) ∧
    (∀ f : ℝ, (∃ ρ, IsDensity ρ ∧ marginalAB ρ = isotropic f ∧ marginalBC ρ = isotropic f) ↔
      0 ≤ f ∧ f ≤ 3 / 4) ∧
    (∃! ρ, IsDensity ρ ∧ marginalAB ρ = isotropic (3 / 4) ∧
      marginalBC ρ = isotropic (3 / 4)) := by
  sorry

end OMA.S_mo_394635
