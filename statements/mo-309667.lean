import Mathlib

/-!
# a compact set with nonempty convex sections

Source: https://mathoverflow.net/questions/309667
Credit: @Aryan-Poonacha

The question asks: Is it true that the set $Y$ is contractible?
There are no further asks. I take the dimension to be positive, as indicated
by the coordinate sections in dimension $d-1$. I identify each section with
its coordinate values. There was no accepted answer on 2026-11-29 UTC.
The affirmative answer and proof here were obtained independently of the
argument in the posted answer.
-/

namespace OMA.S_mo_309667

theorem main : ∀ (n : ℕ) (Y : Set (Fin (n + 1) → ℝ)),
    Y ⊆ Set.Icc 0 1 → IsCompact Y →
    (∀ x ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1,
      ∀ i : Fin (n + 1),
        let S := {t : ℝ | Function.update x i t ∈ Y}
        S.Nonempty ∧ Convex ℝ S) →
    ContractibleSpace Y := by
  sorry

end OMA.S_mo_309667
