import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Fourier approximation of bumps on the unit circle

Source: MathOverflow user3293260, question 393960, May 2021
(https://mathoverflow.net/questions/393960, CC BY-SA 4.0).
Lean statement by @er3s56.

The question asks which sets of integer frequencies allow arbitrarily narrow
bumps, and in particular asks for a Sidon set with this property which is
closed under doubling. We use the harmonic-analytic Sidon inequality. A
rational angle is a point of finite multiplicative order. Rotation of the
circle preserves every frequency span, so the choice of rational centers
gives the same bump requirement as testing the center 1.
-/

namespace OMA.S_mo_393960

/-- The character of integer frequency k, as a continuous complex function. -/
noncomputable def character (k : ℤ) : C(Circle, ℂ) :=
  ⟨fun z => ((z ^ k : Circle) : ℂ), continuous_subtype_val.comp (continuous_zpow k)⟩

/-- Uniform closure of the complex span of the characters with frequencies in E. -/
noncomputable def spectralSpan (E : Set ℤ) : Submodule ℂ C(Circle, ℂ) :=
  (Submodule.span ℂ (character '' E)).topologicalClosure

def IsBump (p : Circle) (δ : ℝ) (f : C(Circle, ℂ)) : Prop :=
  0 < δ ∧ f p = 1 ∧ ‖f‖ ≤ 1 + δ ∧
    ∀ z : Circle, δ < ‖(z : ℂ) - (p : ℂ)‖ → ‖f z‖ < δ

def IsBumpBasis (F : Set C(Circle, ℂ)) : Prop :=
  ∀ p : Circle, IsOfFinOrder p → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, δ < ε ∧ ∃ f ∈ F, IsBump p δ f

/-- The coefficient bound is uniform over all finite frequency sets and coefficients. -/
def IsSidon (E : Set ℤ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E → ∀ a : ℤ → ℂ,
    (∑ k ∈ s, ‖a k‖) ≤ C₀ * ‖∑ k ∈ s, a k • character k‖

theorem main : ∃ E : Set ℤ,
    IsSidon E ∧ (∀ k ∈ E, 2 * k ∈ E) ∧ IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)) := by
  sorry

end OMA.S_mo_393960
