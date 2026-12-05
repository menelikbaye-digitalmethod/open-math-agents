import Mathlib

/-!
# Positive Dirichlet eigenpairs for an operator elliptic in the interior

Source: https://mathoverflow.net/questions/508253 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

The source asks whether the classical principal eigenpair theorem extends when
the coefficient matrix may degenerate at the boundary. Eigenfunctions are
unique up to positive scaling. A smooth regular defining function presents
the bounded connected domain as a negative sublevel set. Coordinates are
given by a basis of the finite-dimensional real space. Finite-dimensional
linear changes of coordinates preserve the formulation. The displayed
operator in the question has no zeroth-order term.
-/

namespace OMA.S_mo_508253

open Set
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]

noncomputable def pd (B : Module.Basis ι ℝ E) (u : E → ℝ) (i : ι) (x : E) :=
  fderiv ℝ u x (B i)

noncomputable def op (B : Module.Basis ι ℝ E) (a : ι → ι → E → ℝ)
    (b : ι → E → ℝ) (u : E → ℝ) (x : E) :=
  -(∑ i, ∑ j, a i j x * pd B (pd B u j) i x) + ∑ i, b i x * pd B u i x

def Holder (α : ℝ) (K : Set E) (f : E → ℝ) :=
  ∃ C ≥ 0, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ C * dist x y ^ α

def PositivePair (U : Set E) (D : (E → ℝ) → E → ℝ) (eig : ℝ) (u : E → ℝ) :=
  ContDiffOn ℝ 2 u U ∧ ContinuousOn u (closure U) ∧ EqOn u 0 (frontier U) ∧
  ∀ x ∈ U, 0 < u x ∧ D u x = eig * u x

theorem main : ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [Nonempty ι] (B : Module.Basis ι ℝ E) (ρ : E → ℝ),
    ContDiff ℝ ∞ ρ → (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
    let U := {x | ρ x < 0}
    IsConnected U → Bornology.IsBounded U →
    ∀ (α : ℝ) (a : ι → ι → E → ℝ) (b : ι → E → ℝ), 0 < α → α ≤ 1 →
    (∀ i j, Holder α (closure U) (a i j)) → (∀ i, Holder α (closure U) (b i)) →
    (∀ x ∈ U, ∀ i j, a i j x = a j i x) →
    (∀ x ∈ U, ∀ ξ : ι → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j x * ξ i * ξ j) →
    ∃ (eig : ℝ) (u : E → ℝ), PositivePair U (op B a b) eig u ∧
      ∀ (μ : ℝ) (v : E → ℝ), PositivePair U (op B a b) μ v →
        μ = eig ∧ ∃ C > 0, ∀ x ∈ closure U, v x = C * u x := by
  sorry

end OMA.S_mo_508253
