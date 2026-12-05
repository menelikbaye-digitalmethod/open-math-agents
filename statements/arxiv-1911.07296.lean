import Mathlib

namespace OMA.S_arxiv_1911_07296

universe u

/-- Primary conjugacy (p-conjugacy) in a semigroup `S`: `a ∼p b` iff `a = u v` and `b = v u` for
some `u, v ∈ S¹`. Here `S¹` is taken to be `WithOne S`, the semigroup with an identity adjoined;
when `S` is already a monoid this gives the same relation as using `S` itself, since a factor
equal to an identity forces `a = b` in both cases. -/
def PConj {S : Type u} [Semigroup S] (a b : S) : Prop :=
  ∃ x y : WithOne S, (a : WithOne S) = x * y ∧ (b : WithOne S) = y * x

/-- Theorem 1.1 of Borralho, *The transitivity of primary conjugacy in a class of semigroups*
(arXiv:1911.07296): if `n > 1` and a semigroup `S` satisfies `xy ∈ {yx, (xy)ⁿ}` for all
`x, y ∈ S`, then primary conjugacy is transitive in `S`. The power `(xy)ⁿ` is computed in
`S¹ = WithOne S`; since `n ≥ 1` it lies in `S`. -/
theorem main :
    ∀ (S : Type u) [Semigroup S] (n : ℕ), 1 < n →
      (∀ x y : S, x * y = y * x ∨ ((x * y : S) : WithOne S) = ((x * y : S) : WithOne S) ^ n) →
      ∀ a b c : S, PConj a b → PConj b c → PConj a c := by
  sorry

end OMA.S_arxiv_1911_07296
