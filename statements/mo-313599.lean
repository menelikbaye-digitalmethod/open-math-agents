import Mathlib

/-!
# Mednykh's formula for the symmetric group S_3 in genus 1 and 2

The question recalls Mednykh's formula: for a finite group `G` and a closed Riemann surface
`Σ_g` of genus `g` with Euler characteristic `χ = 2 - 2g`,
`|Hom(π₁(Σ_g), G)| / |G| = |G|^(-χ) * Σ_V (dim V)^χ`, the sum running over the irreducible
complex representations `V` of `G`.

Formalized here: only the special case `G = S_3 = Equiv.Perm (Fin 3)` and genus `g = 1, 2`
(the question itself does not state this case; it is an instance of the quoted formula).
`Hom(π₁(Σ_g), G)` is encoded by the standard presentation
`π₁ = ⟨a₁,b₁,…,a_g,b_g | ∏ [a_i,b_i]⟩`, i.e. as the set of `g`-tuples of pairs in `G` whose
product of commutators is `1`. The irreducible complex representations of `S_3` are the trivial,
the sign and the 2-dimensional one, so the dimension list `[1, 1, 2]` is used on the right
side (this classical fact is input, not proved here). The modular analogue asked about in the
question is NOT formalized.

Source: https://mathoverflow.net/questions/313599
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_313599

theorem main : ∀ g ∈ ({1, 2} : Finset ℕ),
    ((Finset.univ.filter (fun t : Fin g → Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) =>
        (List.ofFn (fun i => (t i).1 * (t i).2 * (t i).1⁻¹ * (t i).2⁻¹)).prod = 1)).card : ℚ) / 6 =
      (6 : ℚ) ^ (-(2 - 2 * (g : ℤ))) *
        (([1, 1, 2] : List ℕ).map (fun d => (d : ℚ) ^ (2 - 2 * (g : ℤ)))).sum := by sorry

end OMA.S_mo_313599
