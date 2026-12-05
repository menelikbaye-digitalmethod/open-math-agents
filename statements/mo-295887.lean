import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Bruhat-Tits building of SLₙ(ℚ), hyperbolic isometries and its axis

Source: https://mathoverflow.net/questions/295887

We use the Goldman–Iwahori model of the Bruhat–Tits building of
`SLₙ(ℚ_[p])`. A point is a homothety class of splittable ultrametric norms
on `ℚ_[p]^n`. In the apartment with coordinate isomorphism `C`, logarithmic
weights `w` give the norm `maxᵢ exp(wᵢ) ‖(C v)ᵢ‖`. Two representatives
give the same point precisely when they differ by a positive scalar.

A geodesic line lies in an apartment in the full system, as in the question.
The apartment charts are Euclidean on weights modulo the constant vectors.
Thus all geodesic lines are represented by `b + t • d` for real `t` and
nonconstant `d`, with a constant-speed parametrization. The translation
hypothesis expresses that the matrix sends the point at `t` to the point
at `t + s`, where `s ≠ 0`. We express the action by pulling the norm at
`t + s` back along the matrix.

The fundamental apartment has the standard coordinate basis. Pulling it
back along matrices in `SLₙ(ℚ)` gives precisely its rational translates,
since the inverse of every such matrix belongs to the same group. The
conclusion asks for one such translate containing the entire axis.
-/

namespace OMA.S_mo_295887

open scoped Matrix NNReal

/-- The image of a rational special linear matrix in the p-adic field. -/
noncomputable def padicMatrix {n p : ℕ} [Fact p.Prime]
    (g : Matrix.SpecialLinearGroup (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ_[p] :=
  (g : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℚ_[p])

/-- The split norm in the apartment with coordinate matrix `C`. -/
noncomputable def apartmentNorm {n p : ℕ} [Fact p.Prime]
    (C : Matrix (Fin n) (Fin n) ℚ_[p]) (w : Fin n → ℝ) (v : Fin n → ℚ_[p]) : ℝ≥0 :=
  Finset.univ.sup fun i => (Real.exp (w i)).toNNReal * ‖(C *ᵥ v) i‖₊

/-- Equality of the points represented by two norms. -/
def Homothetic {V : Type*} (N M : V → ℝ≥0) : Prop :=
  ∃ a : ℝ≥0, 0 < a ∧ ∀ v, N v = a * M v

/-- Every translation axis of a rational special linear matrix is contained
in a rational translate of the fundamental apartment. -/
theorem main :
    ∀ (n p : ℕ) [Fact p.Prime], 0 < n →
      ∀ (g : Matrix.SpecialLinearGroup (Fin n) ℚ)
        (C : Matrix.GeneralLinearGroup (Fin n) ℚ_[p]) (b d : Fin n → ℝ) (s : ℝ),
        (∃ i j, d i ≠ d j) → s ≠ 0 →
        (∀ t : ℝ,
          Homothetic
            (fun v => apartmentNorm (p := p) C (b + (t + s) • d) (padicMatrix g *ᵥ v))
            (apartmentNorm (p := p) C (b + t • d))) →
        ∃ h : Matrix.SpecialLinearGroup (Fin n) ℚ, ∀ t : ℝ, ∃ w : Fin n → ℝ,
          Homothetic (apartmentNorm (p := p) C (b + t • d)) (apartmentNorm (padicMatrix h) w) := by
  sorry

end OMA.S_mo_295887
