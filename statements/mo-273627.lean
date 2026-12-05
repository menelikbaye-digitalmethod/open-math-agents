import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Injective dimension is infinite?

Source: https://mathoverflow.net/questions/273627

Let `A` be a non-selfinjective finite-dimensional algebra over a field `K`, and let `M` be a
nonprojective finite-dimensional `A`-module such that `Ext^i_A(M, A) = 0` for all `i ≥ 1`.
Does `M` necessarily have infinite injective dimension?

Note: for a finite-dimensional `K`-algebra `A`, an `A`-module `M` is finite-dimensional over `K`
if and only if it is finitely generated over `A` (`Module.Finite A M`). Moreover, `A` is left
self-injective if and only if it is right self-injective, and both `Ext^i_A(M, A)` and the
injective dimension of `M` computed in `ModuleCat A` agree with those in the category of
finite-dimensional `A`-modules.
-/

namespace OMA.S_mo_273627

theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
      ¬ Module.Injective A A →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
        ¬ Module.Projective A M →
        (∀ i : ℕ, 1 ≤ i →
          Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A A) i)) →
        CategoryTheory.injectiveDimension (ModuleCat.of A M) = ⊤ := by
  sorry

end OMA.S_mo_273627
