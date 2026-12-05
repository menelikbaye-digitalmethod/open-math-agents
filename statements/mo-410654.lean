import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Multiplier on a Sobolev space

Source: https://mathoverflow.net/questions/410654

The local Lipschitz question asks whether a real function bounded above and below whose
multiplication preserves $W^{1,2}(\mathbb R^n)$ has a locally Lipschitz representative.
The space $\mathbb R \times \mathbb R^d$, with product Lebesgue measure, ranges over
every positive dimension $n=d+1$.

We use the bounded-energy approximation characterization of $W^{1,2}$. An $L^2$
function belongs to the space exactly when it can be approximated arbitrarily closely
in $L^2$ by compactly supported $C^1$ functions with uniformly bounded $L^2$ energy.
Density gives one direction. For the converse, pass to a weakly convergent subsequence
of the derivatives in $L^2$ and use integration by parts to identify the weak limit
as the distributional derivative. Equivalence of finite-dimensional norms allows
the energy to use the operator norm of the derivative for the product norm.
-/

open MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_410654

/-- A model of Euclidean space in positive dimension. -/
abbrev Space (d : ℕ) := ℝ × (Fin d → ℝ)

/-- The squared $L^2$ norms of a function and its derivative, added together. -/
noncomputable def energy {d : ℕ} (u : Space d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ‖u x‖ₑ ^ 2 + ‖fderiv ℝ u x‖ₑ ^ 2

/-- Membership in $W^{1,2}$ on the whole Euclidean space. -/
def Sobolev {d : ℕ} (u : Space d → ℝ) : Prop :=
  MemLp u 2 volume ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ v : Space d → ℝ, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧
        energy v ≤ C ∧ eLpNorm (fun x ↦ v x - u x) 2 volume < ENNReal.ofReal ε

/-- Does a bounded Sobolev multiplier have a locally Lipschitz representative? -/
theorem main : ∀ (d : ℕ) (b : Space d → ℝ),
    (∃ l r : ℝ, ∀ x, l ≤ b x ∧ b x ≤ r) →
    (∀ u : Space d → ℝ, Sobolev u → Sobolev (fun x ↦ b x * u x)) →
    ∃ g : Space d → ℝ, LocallyLipschitz g ∧ b =ᵐ[volume] g := by sorry

end OMA.S_mo_410654
