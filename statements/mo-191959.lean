import Mathlib

/-!
# Norm condition in a Banach lattice

Source: https://mathoverflow.net/questions/191959
Credit: @Andyi955

Consider condition (J) on the norm of a (real or complex) Banach lattice `E`: whenever `x` and `y`
are disjoint (meaning `|x| ⊓ |y| = 0`),

`‖x + y‖ + ‖x - y‖ = 2 * ‖x‖ + 2 * ‖y‖`.

MathOverflow #191959 asks:
(1) Whether there is a direct proof of condition (J) for (real or complex) abstract L-spaces using
    only lattice-norm axioms and norm additivity (without Kakutani representation theory).
(2) Whether every (real or complex) Banach lattice satisfying condition (J) must be an abstract
    L-space.

## Encoding

* A real Banach lattice is a real Banach space equipped with Mathlib's `Lattice`,
  `IsOrderedAddMonoid`, `IsOrderedModule ℝ`, and `HasSolidNorm` (`|x| ≤ |y| → ‖x‖ ≤ ‖y‖`).
* A complex Banach lattice is encoded by a real Banach lattice `E` (its real part), a complex
  Banach space `F`, an `ℝ`-linear embedding `ofReal : E →ₗ[ℝ] F`, and a modulus `mod : F → E`
  satisfying the standard complex Banach lattice axioms (`IsComplexBanachLattice`): nonnegativity,
  subadditivity, complex absolute homogeneity, compatibility `mod (ofReal x) = |x|`, and
  `‖z‖ = ‖mod z‖`. Every complexification of a real Banach lattice (in the sense of Schaefer and
  Meyer-Nieberg, including complex `M(K)` and `L¹(μ)`) satisfies these axioms.
* Both the disjoint-positive additivity condition from the question (`IsDisjointAdditive`:
  `‖x + y‖ = ‖x‖ + ‖y‖` for all disjoint `x, y ≥ 0`) and the full positive-cone additivity
  condition (`IsALSpace`: `‖x + y‖ = ‖x‖ + ‖y‖` for all `x, y ≥ 0`) are proved equivalent to
  condition (J), in both the real and complex settings.
-/

namespace OMA.S_mo_191959

/-- Condition (J) on a real normed lattice: `‖x + y‖ + ‖x - y‖ = 2 * ‖x‖ + 2 * ‖y‖` whenever
`|x| ⊓ |y| = 0`. -/
def ConditionJReal (E : Type*) [NormedAddCommGroup E] [Lattice E] : Prop :=
  ∀ x y : E, |x| ⊓ |y| = 0 → ‖x + y‖ + ‖x - y‖ = 2 * ‖x‖ + 2 * ‖y‖

/-- Disjoint positive additivity of the norm: `‖x + y‖ = ‖x‖ + ‖y‖` for all disjoint `x, y ≥ 0`. -/
def IsDisjointAdditive (E : Type*) [NormedAddCommGroup E] [Lattice E] : Prop :=
  ∀ x y : E, 0 ≤ x → 0 ≤ y → x ⊓ y = 0 → ‖x + y‖ = ‖x‖ + ‖y‖

/-- Full abstract L-space (AL-space) condition: `‖x + y‖ = ‖x‖ + ‖y‖` for all `x, y ≥ 0`. -/
def IsALSpace (E : Type*) [NormedAddCommGroup E] [Lattice E] : Prop :=
  ∀ x y : E, 0 ≤ x → 0 ≤ y → ‖x + y‖ = ‖x‖ + ‖y‖

/-- Axioms for a complex Banach lattice `F` with real part `E`, embedding `ofReal : E →ₗ[ℝ] F`,
and modulus `mod : F → E`. -/
structure IsComplexBanachLattice
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ofReal : E →ₗ[ℝ] F) (mod : F → E) : Prop where
  mod_nonneg : ∀ z : F, 0 ≤ mod z
  mod_add_le : ∀ z w : F, mod (z + w) ≤ mod z + mod w
  mod_smul : ∀ (c : ℂ) (z : F), mod (c • z) = ‖c‖ • mod z
  mod_ofReal : ∀ x : E, mod (ofReal x) = |x|
  norm_eq_norm_mod : ∀ z : F, ‖z‖ = ‖mod z‖

/-- Condition (J) on a complex Banach lattice with modulus `mod : F → E`. -/
def ConditionJComplex {E F : Type*} [NormedAddCommGroup E] [Lattice E]
    [NormedAddCommGroup F] (mod : F → E) : Prop :=
  ∀ z w : F, mod z ⊓ mod w = 0 → ‖z + w‖ + ‖z - w‖ = 2 * ‖z‖ + 2 * ‖w‖

/-- **MathOverflow #191959**: In any real or complex Banach lattice, condition (J) holds if and
only if the norm is additive on disjoint positive elements, and if and only if the space is an
abstract L-space (`‖x + y‖ = ‖x‖ + ‖y‖` for all positive elements `x, y ≥ 0`). -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E],
      (ConditionJReal E ↔ IsDisjointAdditive E) ∧
      (ConditionJReal E ↔ IsALSpace E)) ∧
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [Lattice E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [HasSolidNorm E]
        [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
        (ofReal : E →ₗ[ℝ] F) (mod : F → E),
      IsComplexBanachLattice ofReal mod →
      (ConditionJComplex mod ↔ IsDisjointAdditive E) ∧
      (ConditionJComplex mod ↔ IsALSpace E)) := by
  sorry

end OMA.S_mo_191959
