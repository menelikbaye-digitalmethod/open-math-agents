import Mathlib

/-!
# Finite generation of the homology of a Torelli subgroup

Source: https://mathoverflow.net/questions/253036 (qqqqqqw, 2016-10-25; CC BY-SA).
Credit: @Toolbloxindex

For the natural map from the automorphisms of the free product of $n$ copies of
$\mathbb Z/k\mathbb Z$ to $GL_n(\mathbb Z/k\mathbb Z)$, the source asks
“Is it known if the group homology of the kernel of this map is finitely generated in each homological degree?”
The assertion is that this finite generation holds for every $n$ and every positive $k$.

Conventions: The number of factors and the homological degree are natural numbers, including zero.
The modulus is a positive natural number. The factors are the additive groups of `ZMod k`, written
multiplicatively, and their free product is `Monoid.CoprodI` indexed by `Fin n`. The map on
automorphisms is induced by `GrpCat.abelianize`. The abelianization is the product of $n$ copies of
$\mathbb Z/k\mathbb Z$, whose standard coordinates identify its automorphisms with
$GL_n(\mathbb Z/k\mathbb Z)$. Homology is `groupHomology` with the trivial integral representation,
and finite generation as an abelian group is `Module.Finite ℤ`.

Not stated here: The comparison with free products of copies of $\mathbb Z$.
-/

namespace OMA.S_mo_253036

/-- The free product of `n` copies of the cyclic group of order `k` for positive `k`. -/
abbrev cyclicFreeProduct (n k : ℕ) : Type :=
  Monoid.CoprodI fun _ : Fin n => Multiplicative (ZMod k)

/-- The subgroup of automorphisms of the free product acting trivially on its abelianization. -/
def torelliKernel (n k : ℕ) : Subgroup (CategoryTheory.Aut (GrpCat.of (cyclicFreeProduct n k))) :=
  (CategoryTheory.Functor.mapAut (GrpCat.of (cyclicFreeProduct n k)) GrpCat.abelianize).ker

theorem main : ∀ (n k : ℕ), (0 < k → ∀ d : ℕ,
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ ↥(torelliKernel n k) ℤ) d)) := by
  sorry

end OMA.S_mo_253036
