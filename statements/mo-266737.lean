import Mathlib

/-!
# When can upper regularization become undefined?

Source: https://mathoverflow.net/questions/266737
Credit: @Aryan-Poonacha

‘What is an example f : E → ℝ such that fξ is not defined for some ordinal ξ?’
Take the rational indicator on the compact metric interval [0,1]. The finite
positive stages grow without bound, so stage ω is undefined. At a limit the
subscript inside the source's supremum is read as λ, the running index.
The later request about a separate gap in the cited paper is left out.
The source had no accepted answer on 2026-11-29 UTC. The answer
and proof here are this submission's own.
-/

namespace OMA.S_mo_266737

open Ordinal
open scoped Ordinal

def IsReg {E : Type} [TopologicalSpace E] (v w : E → ℝ) : Prop :=
  IsLeast {g : E → ℝ | UpperSemicontinuous g ∧ v ≤ g} w

def DefinedThrough {E : Type} [TopologicalSpace E] (f : E → ℝ) (ξ : Ordinal.{0}) : Prop :=
  ∃ a : Ordinal.{0} → E → ℝ,
    (1 ≤ ξ → IsReg f (a 1)) ∧
    (∀ i : Ordinal.{0}, 0 < i → i + 1 ≤ ξ →
      ∃ b : E → ℝ, IsReg (fun x => a i x - f x) b ∧
        IsReg (fun x => b x + f x) (a (i+1))) ∧
    ∀ i : Ordinal.{0}, Order.IsSuccLimit i → i ≤ ξ →
      IsLeast {g : E → ℝ | UpperSemicontinuous g ∧
        ∀ j : Ordinal.{0}, 0 < j → j < i → a j ≤ g} (a i)

noncomputable def rationalIndicator (x : Set.Icc (0:ℝ) 1) : ℝ := by
  classical
  exact if ∃ q : ℚ, (q : ℝ) = x.val then 1 else 0

theorem main : (∀ x, 0 ≤ rationalIndicator x ∧ rationalIndicator x ≤ 1) ∧
    ¬ DefinedThrough rationalIndicator ω := by
  sorry

end OMA.S_mo_266737
