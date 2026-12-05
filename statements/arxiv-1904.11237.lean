import Mathlib

/-!
# Qualitative counting closed geodesics

Karlhofer, Kędra, Marcinkowski and Trost, https://arxiv.org/abs/1904.11237,
Conjecture 1.4, specialized to a proposed counterexample.

Take the Riemannian product of two copies of the regular ideal-square punctured
torus with the basepoint in Example 1.7. Its symmetric universal cover is
H² × H², of rank two, and the product lattice is preserved by the product Cartan
involution. Lemma 3.1 and Example 1.7 identify the closed-geodesic generators
with the pairs of reduced palindromes. These generate the entire product since
each free generator, supported in either factor, is one of the pairs.
Conjecture 1.4 would imply finite diameter for this particular lattice.
-/

namespace OMA.S_arxiv_1904_11237

open FreeGroup

/-- Reversal is taken after free reduction (the alphabet includes inverse letters). -/
def IsPalindrome (g : FreeGroup Bool) : Prop := g.toWord.reverse = g.toWord

/-- The fundamental group of the product of the two based punctured tori. -/
abbrev Lattice := FreeGroup Bool × FreeGroup Bool

/-- The product involution inverts each free generator in each factor. By Lemma 3.1
and Example 1.7 a based closed geodesic represents a pair of palindromes, with the
identity allowed. Constant components can be paired with any speed in the other factor. -/
def IsBasedGeodesic (g : Lattice) : Prop := IsPalindrome g.1 ∧ IsPalindrome g.2

/-- Bounded word length for the closed-geodesic generating set on this rank-two space. -/
def HasFiniteDiameter : Prop :=
  ∃ R : ℕ, ∀ g : Lattice, ∃ xs : List Lattice,
    xs.prod = g ∧ (∀ h ∈ xs, IsBasedGeodesic h) ∧ xs.length ≤ R

theorem main : HasFiniteDiameter := by sorry

end OMA.S_arxiv_1904_11237
