import Mathlib

/-!
# An obstruction to an epic non-monic map becoming monic upon precomposition

Harrison Smith, https://mathoverflow.net/questions/203469 (2015-04-21), asks what
can be inferred from a composable pair with `f` epic and monic, `g` epic but not
monic, and the composite epic and monic. The author seeks criteria other than
balancedness which rule out such diagrams, and explicitly suggests pullbacks.

We give one necessary condition, not a classification: there is a map `k` into
the target of `f` across which `f` cannot be pulled back with epic projection.
In fact we exclude even a commutative square above `k` having epic projection,
without requiring the square to be a pullback. Thus in a category with pullbacks
where epimorphisms are stable under base change, the proposed diagram is
impossible. This criterion also applies, for example, in meet-semilattices
regarded as categories, which need not be balanced. No assumption that the
ambient category has pullbacks is needed for the stated obstruction.
-/

namespace OMA.S_mo_203469

open CategoryTheory
universe u v

theorem main : ∀ (C : Type u) [Category.{v} C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    [Epi f] [Mono f] [Epi g], ¬ Mono g → ∀ [Epi (f ≫ g)] [Mono (f ≫ g)],
    ∃ (T : C) (k : T ⟶ B), ¬ ∃ (P : C) (e : P ⟶ T) (a : P ⟶ A), Epi e ∧ e ≫ k = a ≫ f := by
  sorry

end OMA.S_mo_203469
