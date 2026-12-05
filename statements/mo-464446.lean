import Mathlib

/-!
# Invertibility of message passing with invertible parametrization

Source: https://mathoverflow.net/questions/464446
Credit: @Aryan-Poonacha

Following the source answer, invertibility means recoverability on the
image. The scalar parameter only receives squared Euclidean distances.
-/

namespace OMA.S_mo_464446

noncomputable def message {n d : ℕ} (g : ℝ → ℝ)
    (x : Fin n → Fin d → ℝ) (i : Fin n) (k : Fin d) : ℝ :=
  x i k + ∑ j ∈ Finset.univ.erase i,
    (x i k - x j k) * g (∑ l, (x i l - x j l) ^ 2)

theorem main : ∀ (n d : ℕ) (g : ℝ → ℝ), Set.InjOn g (Set.Ici 0) →
    ∃ inv, Function.LeftInverse inv (message (n := n) (d := d) g) := by
  sorry

end OMA.S_mo_464446
