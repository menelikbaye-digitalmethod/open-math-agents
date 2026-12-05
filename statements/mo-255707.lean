import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Smoothing inside the null space of a partial differential operator

Source: https://mathoverflow.net/questions/255707/smoothing-inside-the-null-space-of-a-partial-differential-operator
(Lapasotka, 26 November 2016; CC BY-SA 3.0).
Credit: @dzako

Question: Let `L` be a linear partial differential operator with smooth coefficients in an open
set `U ⊆ ℝ^n` and let `u ∈ W^{k,p}_loc(U)` with `k ∈ ℕ` and `p ∈ [1, ∞)` satisfy `L u = 0` in the
distribution sense. Can one always find a sequence of `u_j ∈ C^∞(U)` such that `L u_j = 0` and
`u_j → u` in `W^{k,p}_loc(U)`?

Conventions:
* We model `ℝ^n` as `Fin n → ℝ` with Lebesgue measure `volume`.
* `partialDeriv i f x` is the `i`-th partial derivative `∂_i f(x)` via `deriv` along coordinate `i`,
  and `multiPartial α f` applies `(partialDeriv i)^[α i]` across `i : Fin n` for a multi-index
  `α : Fin n → ℕ` of order `multiOrder α = ∑ i, α i`.
* A linear PDO with smooth coefficients on `U` is given by a finite set of multi-indices
  `S : Finset (Fin n → ℕ)` and coefficients `a : (Fin n → ℕ) → (Fin n → ℝ) → ℝ` with
  `ContDiffOn ℝ ∞ (a α) U` for all `α ∈ S`. Its classical action is
  `applyPDO S a v x = ∑ α ∈ S, a α x * multiPartial α v x`, and its formal transpose is
  `applyPDOTranspose S a φ x = ∑ α ∈ S, (-1)^(multiOrder α) * multiPartial α (fun y => a α y * φ y) x`.
* A function `u : (Fin n → ℝ) → ℝ` belongs to `W^{k,p}_loc(U)` witnessed by weak derivatives
  `D : (Fin n → ℕ) → (Fin n → ℝ) → ℝ` when `D 0 = u` and for every multi-index `β` with
  `multiOrder β ≤ k`, `D β` is locally `L^p`-integrable on `U` and satisfies
  `∫ x, u x * multiPartial β φ x = (-1)^(multiOrder β) * ∫ x, D β x * φ x` for all `φ ∈ C_c^∞(U)`.
* `u` satisfies `L u = 0` in the distribution sense on `U` if
  `∫ x, u x * applyPDOTranspose S a φ x = 0` for all `φ ∈ C_c^∞(U)`.
* `main` states the affirmative answer: for every `n ≥ 1`, open `U ⊆ ℝ^n`, smooth-coefficient
  linear PDO `(S, a)` on `U`, `k : ℕ`, `p ≥ 1`, and `u ∈ W^{k,p}_loc(U)` with `L u = 0` in `D'(U)`,
  there exists a sequence `u_j ∈ C^∞(U)` with `L u_j = 0` on `U` and `u_j → u` in `W^{k,p}_loc(U)`.
-/

namespace OMA.S_mo_255707

open MeasureTheory Filter
open scoped ContDiff Topology

/-- Partial derivative `∂_i f(x)` in the `i`-th coordinate on `Fin n → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- Multi-index partial derivative `∂^α f` for `α : Fin n → ℕ`. -/
noncomputable def multiPartial {n : ℕ} (α : Fin n → ℕ)
    (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  (List.finRange n).foldl (fun g i => (partialDeriv i)^[α i] g) f

/-- Order `|α| = ∑ i, α i` of a multi-index `α : Fin n → ℕ`. -/
def multiOrder {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, α i

/-- Classical action of the linear PDO `L v(x) = ∑ α ∈ S, a α x * ∂^α v(x)`. -/
noncomputable def applyPDO {n : ℕ} (S : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ S, a α x * multiPartial α v x

/-- Formal transpose `L^* φ(x) = ∑ α ∈ S, (-1)^|α| * ∂^α (a α · φ)(x)`. -/
noncomputable def applyPDOTranspose {n : ℕ} (S : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ S, (-1 : ℝ) ^ (multiOrder α) * multiPartial α (fun y => a α y * φ y) x

/-- Smooth compactly supported test function on an open set `U ⊆ ℝ^n` (`φ ∈ C_c^∞(U)`). -/
def IsTestFun {n : ℕ} (U : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- Witness that `u ∈ W^{k,p}_loc(U)` with weak derivatives `D β` for `|β| ≤ k`. -/
def IsWkpLoc {n : ℕ} (U : Set (Fin n → ℝ)) (k : ℕ) (p : ℝ)
    (u : (Fin n → ℝ) → ℝ) (D : (Fin n → ℕ) → (Fin n → ℝ) → ℝ) : Prop :=
  D 0 = u ∧
  ∀ β : Fin n → ℕ, multiOrder β ≤ k →
    (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ U →
      IntegrableOn (fun x => |D β x| ^ p) K volume) ∧
    (∀ φ : (Fin n → ℝ) → ℝ, IsTestFun U φ →
      ∫ x, u x * multiPartial β φ x = (-1 : ℝ) ^ (multiOrder β) * ∫ x, D β x * φ x)

/-- Affirmative answer to MathOverflow 255707: every distributional solution `u ∈ W^{k,p}_loc(U)`
of a smooth-coefficient linear PDO `L u = 0` can be approximated in `W^{k,p}_loc(U)` by smooth
solutions `u_j ∈ C^∞(U)` of `L u_j = 0`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (U : Set (Fin n → ℝ)), IsOpen U →
    ∀ (S : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → (Fin n → ℝ) → ℝ),
      (∀ α ∈ S, ContDiffOn ℝ ∞ (a α) U) →
    ∀ (k : ℕ) (p : ℝ), 1 ≤ p →
    ∀ (u : (Fin n → ℝ) → ℝ) (D : (Fin n → ℕ) → (Fin n → ℝ) → ℝ),
      IsWkpLoc U k p u D →
      (∀ φ : (Fin n → ℝ) → ℝ, IsTestFun U φ →
        ∫ x, u x * applyPDOTranspose S a φ x = 0) →
      ∃ uSeq : ℕ → (Fin n → ℝ) → ℝ,
        (∀ j, ContDiffOn ℝ ∞ (uSeq j) U) ∧
        (∀ j, ∀ x ∈ U, applyPDO S a (uSeq j) x = 0) ∧
        (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ U →
          ∀ β : Fin n → ℕ, multiOrder β ≤ k →
            Tendsto (fun j => ∫ x in K, |multiPartial β (uSeq j) x - D β x| ^ p)
              atTop (nhds 0)) := by
  sorry

end OMA.S_mo_255707
