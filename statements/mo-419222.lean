import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic

/-!
# Dominated convergence theorem for Banach limits

Source: https://mathoverflow.net/questions/419222
Credit: @marcusbuffett

This formulates the author's clarification that each term is uniformly bounded
by a term of a summable real sequence. The domain is the space of all bounded
complex-valued functions on the nonnegative reals with the supremum norm.
The conclusion applies to every continuous linear functional on this space,
including Banach limits.
-/

namespace OMA.S_mo_419222

noncomputable abbrev Bounded := lp (fun _ : NNReal => ℂ) ⊤

theorem main : ∀ (L : Bounded →L[ℂ] ℂ) (f : ℕ → Bounded) (g : ℕ → ℝ),
    Summable g → (∀ n t, ‖f n t‖ ≤ g n) →
    ∃ F : Bounded, (∀ t, HasSum (fun n => f n t) (F t)) ∧
      HasSum (fun n => L (f n)) (L F) := by
  sorry

end OMA.S_mo_419222
