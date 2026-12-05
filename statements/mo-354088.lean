import Mathlib

/-!
# Number of $O_K$-submodules of given index (or given elementary divisors)

Source: https://mathoverflow.net/questions/354088
Credit: @marcusbuffett
-/

namespace OMA.S_mo_354088

open scoped BigOperators

open scoped NumberField

/-- Count the generating tuples of the specified quotient module and
divide by the number of its automorphisms. The cardinal identity also
makes sense when some of the ideals are zero. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K] (d : ℕ)
    (I : Fin d → Ideal (𝓞 K)) (_ : Monotone I),
    let R := 𝓞 K
    let Q := (i : Fin d) → R ⧸ I i
    Cardinal.mk {N : Submodule R (Fin d → R) //
      Nonempty (((Fin d → R) ⧸ N) ≃ₗ[R] Q)} *
      Cardinal.mk (Q ≃ₗ[R] Q) =
    Cardinal.mk {v : Fin d → Q // Submodule.span R (Set.range v) = ⊤} := by
  sorry

end OMA.S_mo_354088
