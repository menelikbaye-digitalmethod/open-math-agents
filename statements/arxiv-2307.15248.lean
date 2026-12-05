import Mathlib

/-!
# A p-group with a faithful irreducible representation has non-trivial cyclic center

Source: https://arxiv.org/abs/2307.15248 (Guy Henniart, Masao Oi, On Swan exponents of symmetric
and exterior square Galois representations, Appendix A, Lemma A.4)

> Let G be a p-group.
> If G has a faithful irreducible representation, then the center Z(G) of G is a non-trivial
> cyclic group.

What is stated: the lemma for a finite non-trivial p-group G and a faithful irreducible
finite-dimensional complex representation ρ of G (the paper works with representations of finite
groups on complex vector spaces). The hypothesis that G is non-trivial is implicit in the paper
and is added here: for the trivial group, the one-dimensional trivial representation is faithful
and irreducible while Z(G) is trivial.

Conventions:
* p-group: `IsPGroup p G` (every element has p-power order) with `Finite G`, `p` prime;
* a representation of G on V is `ρ : Representation ℂ G V` (a monoid hom G →* (V →ₗ[ℂ] V)),
  with V finite-dimensional over ℂ;
* irreducible: `ρ.IsIrreducible` (Mathlib: V ≠ 0 and ρ has no subrepresentations other than 0
  and V);
* faithful: `Function.Injective ρ` (trivial kernel);
* Z(G) is `Subgroup.center G`; non-trivial cyclic: `Nontrivial (Subgroup.center G)` and
  `IsCyclic (Subgroup.center G)`.
-/

namespace OMA.S_arxiv_2307_15248

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [Nontrivial G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V),
    IsPGroup p G → ρ.IsIrreducible → Function.Injective ρ →
      Nontrivial (Subgroup.center G) ∧ IsCyclic (Subgroup.center G) := by
  sorry

end OMA.S_arxiv_2307_15248
