import Mathlib

/-!
# What natural numbers can be considered as the product of orders of elements of a finite (abelian) group

Source: https://mathoverflow.net/questions/141774
Credit: @bry789123-star

The post starts from Putnam 2009 A5: there is no finite abelian group such that
the product of the orders of its elements equals 2^2009.  With P(G) the product
of the orders of all elements of G and B the set of values P(G) over finite
abelian groups G, the post records this as: 2^2009 is not in B.
Stated here: for every finite abelian group G, P(G) is different from 2^2009.
-/

namespace OMA.S_mo_141774

theorem main : ∀ (G : Type*) [CommGroup G] [Fintype G], ∏ x : G, orderOf x ≠ 2 ^ 2009 := by
  sorry

end OMA.S_mo_141774
