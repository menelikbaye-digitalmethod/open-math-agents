import Mathlib

/-!
# On Artinian rings

Source: https://mathoverflow.net/questions/277765
Credit: @pankajarm

What is stated: Refutation of the implication in the post for finitely generated modules: there
exists a commutative ring `R` which is not Artinian (`¬ IsArtinianRing R`), yet for every finitely
generated `R`-module `M` and every finitely generated `R`-module `N`, whenever `N` cogenerates `M`
(every nonzero element of `M` is sent to a nonzero element by some `R`-linear map `M →ₗ[R] N`),
`M` embeds into a finite direct sum of copies of `N` (`∃ (k : ℕ) (Φ : M →ₗ[R] (Fin k → N)),
Function.Injective Φ`).

Reading choices: As observed on the MathOverflow thread, allowing arbitrary (not finitely
generated) modules `M` makes the hypothesis fail for every nonzero ring (by taking `N = R` and
`M = R^I` for a large index set `I`), leaving only the zero ring. Restricting `M` to finitely
generated `R`-modules gives the intended non-vacuous condition, matching the thread resolution that
the ring need not be Artinian.

Asks left out: None.

How it is settled: Witnessed by `R = ℤ`, which is not Artinian (the ideals `(2^n)` form a strictly
descending chain). Given finitely generated `ℤ`-modules `M, N` with `N` cogenerating `M`, a uniform
nonzero annihilator of the torsion of `N` lets us find finitely many maps `M →ₗ[ℤ] N` whose joint
kernel lies in the torsion submodule of `M`; since the torsion of `M` is finite, finitely many more
maps separate its remaining nonzero elements.
-/

namespace OMA.S_mo_277765

theorem main :
    ∃ (R : Type) (_ : CommRing R),
      ¬ IsArtinianRing R ∧
      ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
        [AddCommGroup N] [Module R N] [Module.Finite R N],
        (∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] N, f m ≠ 0) →
        ∃ (k : ℕ) (Φ : M →ₗ[R] (Fin k → N)), Function.Injective Φ := by
  sorry

end OMA.S_mo_277765
