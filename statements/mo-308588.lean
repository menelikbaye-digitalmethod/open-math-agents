import Mathlib

/-!
# Numbers of distinct products obtained by permuting 3 factors (Question 1)

Source: https://mathoverflow.net/questions/308588
Credit: @sarrazola

Question 1 of the source (Stefan Kohl): let `G` be a group and assume that there exist
`a, b, c ∈ G` such that `abc, acb, bac, bca, cab, cba` are precisely 5 distinct elements.
Does it follow that there exist `d, e, f ∈ G` such that `def, dfe, edf, efd, fde, fed` are
precisely 4 distinct elements?

Stated here in the affirmative, for arbitrary (not necessarily finite) groups, as in the source.
"Precisely `k` distinct elements" is the cardinality of the set of the six products.
Not stated here: the fallback part of Question 1 (whether non-existence forces `G` to be
infinite, which the affirmative answer makes moot) and Question 2.
-/

namespace OMA.S_mo_308588

/-- The set `{xyz, xzy, yxz, yzx, zxy, zyx}` of the products of `x, y, z` in all six orders. -/
def products {G : Type*} [Group G] (x y z : G) : Set G :=
  {x * y * z, x * z * y, y * x * z, y * z * x, z * x * y, z * y * x}

theorem main : ∀ (G : Type*) [Group G],
    (∃ a b c : G, (products a b c).ncard = 5) →
      ∃ d e f : G, (products d e f).ncard = 4 := by
  sorry

end OMA.S_mo_308588
