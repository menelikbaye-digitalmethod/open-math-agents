import Mathlib

/-!
# Finite simple subgroups of GL_n(ℂ)

Source: https://mathoverflow.net/questions/290783
Credit: @Andyi955

Let `n` be a fixed positive integer. Is it true that there are only finitely many isomorphism
classes of finite nonabelian simple subgroups of `GL_n(ℂ)`?

Here `GL_n(ℂ)` is modeled as `Matrix.GeneralLinearGroup (Fin n) ℂ`. Having only finitely many
isomorphism classes of finite nonabelian simple subgroups is stated as the existence of a finite
family `H : Fin N → Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)` such that every finite
nonabelian simple subgroup `G` of `GL_n(ℂ)` is isomorphic (`Nonempty (G ≃* H i)`) to `H i` for
some `i : Fin N`.
-/

namespace OMA.S_mo_290783

/-- For every positive integer `n`, there are only finitely many isomorphism classes of finite
nonabelian simple subgroups of `GL_n(ℂ)`. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ (N : ℕ) (H : Fin N → Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)),
        ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
          Finite G → IsSimpleGroup G → (¬ ∀ x y : G, x * y = y * x) →
            ∃ i : Fin N, Nonempty (G ≃* H i) := by
  sorry

end OMA.S_mo_290783
