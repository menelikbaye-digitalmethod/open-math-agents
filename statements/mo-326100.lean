import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Connected components in flat families

Source: https://mathoverflow.net/questions/326100
Credit: @yhay81

Let `f : X → S` be a proper flat family of schemes with non-empty geometrically reduced
fibers over a Noetherian integral scheme `S`. The question asks whether `X` has finitely many
subschemes such that the restriction of `f` to each of them is proper and flat over `S` with
non-empty geometrically connected and geometrically reduced fibers. As noted in the comments,
the intended question asks for the existence of at least one such non-empty subscheme (to
decompose `X` into geometrically connected components), and `X = Spec ℚ(i) → S = Spec ℚ` is a
counterexample because `X` has no non-empty proper closed subschemes while its geometric fiber
`Spec (ℚ(i) ⊗[ℚ] ℂ) ≃ Spec (ℂ × ℂ)` is disconnected.

Stated here for affine finite flat families `Spec B → Spec A` where `A` is a Noetherian
integral domain, `B` is a finite flat `A`-algebra whose fibers `B ⊗[A] K` over every field `K`
over `A` are nontrivial and reduced: whether there exists a proper ideal `I : Ideal B` (so
`Spec (B ⧸ I)` is a non-empty closed subscheme of `Spec B`) such that `B ⧸ I` is flat over `A`
and for every algebraically closed field `K` over `A`, `PrimeSpectrum ((B ⧸ I) ⊗[A] K)` is
connected.

Not stated here: non-affine proper families, non-closed subschemes (for `Spec ℚ(i)` the only
non-empty subscheme of any kind is `Spec ℚ(i)` itself), or the vacuous empty family of
subschemes noted in the second comment.
-/

namespace OMA.S_mo_326100

open scoped TensorProduct

theorem main :
    ∀ (A B : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
      [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Flat A B],
      (∀ (K : Type) [Field K] [Algebra A K], Nontrivial (B ⊗[A] K) ∧ IsReduced (B ⊗[A] K)) →
      ∃ I : Ideal B, I ≠ ⊤ ∧ Module.Flat A (B ⧸ I) ∧
        ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra A K],
          IsConnected (Set.univ : Set (PrimeSpectrum ((B ⧸ I) ⊗[A] K))) := by
  sorry

end OMA.S_mo_326100
