import Mathlib

/-!
The Lagrangian dual function in the question is concave along any
one-dimensional multiplier line, whenever its infima are finite. This uses
no uniqueness or differentiability of minimizers and applies to arbitrary
nonempty feasible sets.

Source: https://mathoverflow.net/questions/232628
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_232628

noncomputable def dual {X : Type} (f h : X → ℝ) (t : ℝ) : ℝ := sInf (Set.range (fun x => f x+t*h x))

theorem main : ∀ (X : Type) [Nonempty X] (f h : X → ℝ),
    (∀ t, BddBelow (Set.range (fun x => f x+t*h x))) →
    ∀ (s t θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      (1-θ)*dual f h s + θ*dual f h t ≤ dual f h ((1-θ)*s+θ*t) := by sorry

end OMA.S_mo_232628