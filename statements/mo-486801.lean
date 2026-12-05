import Mathlib

/-!
# Given three skewforms on C^6, is there always a common three-dimensional isotropic subspace?

Source: https://mathoverflow.net/questions/486801 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `V = C^6` and let `alpha_1, alpha_2, alpha_3 : V × V -> C` be three alternating
bilinear forms. Is there always a 3-dimensional subspace `U <= V` such that `alpha_i|U = 0` for
`i = 1, 2, 3`? (The asker notes that this would follow from the Main Theorem of
Buhler-Gupta-Harris (1987) on common isotropic subspaces, whose proof he is unsure about, and
that the special case is illustrative.)

`main` states the affirmative answer for this special case; a disproof would answer no.

Formalization notes.
* `V` is `Fin 6 → ℂ`. A bilinear form is a `ℂ`-bilinear map `V → V → ℂ`; alternating means
  `alpha v v = 0` for every `v`.
* `alpha_i|U = 0` means `alpha_i u w = 0` for all `u, w` in `U` (the subspace is isotropic).
* The general statement of Buhler-Gupta-Harris for `k` forms in dimension `n` is not formalized.
-/

namespace OMA.S_mo_486801

/-- Three alternating bilinear forms on `ℂ⁶` have a common isotropic subspace of dimension 3. -/
theorem main : ∀ α : Fin 3 → (Fin 6 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) →ₗ[ℂ] ℂ,
    (∀ i v, α i v v = 0) →
    ∃ U : Submodule ℂ (Fin 6 → ℂ), Module.finrank ℂ U = 3 ∧
      ∀ i, ∀ u ∈ U, ∀ w ∈ U, α i u w = 0 := by
  sorry

end OMA.S_mo_486801
