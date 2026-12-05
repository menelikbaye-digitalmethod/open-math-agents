import Mathlib

/-!
# Last index of length-preserving terms in the mod-two Adem expansion

Source: https://mathoverflow.net/questions/497814

The Steenrod algebra is presented as the free associative algebra on the squares
modulo the two-sided ideal of the mod-two Adem relations and `Sq⁰ = 1`. An expansion
in the admissible basis is represented by the finite support of its nonzero coefficients.
-/

open scoped BigOperators

namespace OMA.S_mo_497814

abbrev WordAlgebra := FreeAlgebra (ZMod 2) ℕ

def Sq (n : ℕ) : WordAlgebra :=
  FreeAlgebra.ι (ZMod 2) n

/-- The two sides of an Adem relation, expressed as a difference. -/
def ademRelation (a b : ℕ) : WordAlgebra :=
  Sq a * Sq b - ∑ j ∈ Finset.range (a / 2 + 1),
    ((Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) •
      (Sq (a + b - j) * Sq j))

def ademIdeal : TwoSidedIdeal WordAlgebra :=
  TwoSidedIdeal.span
    ({Sq 0 - 1} ∪ {r | ∃ a b : ℕ, a < 2 * b ∧ r = ademRelation a b})

def Admissible (I : List ℕ) : Prop :=
  (∀ i ∈ I, 0 < i) ∧ I.IsChain (fun a b => 2 * b ≤ a)

def sqWord (I : List ℕ) : WordAlgebra :=
  (I.map Sq).prod

theorem main : ∀ (n : ℕ) (I : List ℕ) (support : Finset (List ℕ)),
    I ≠ [] → Admissible I → (∀ J ∈ support, Admissible J) →
    Sq n * sqWord I - (∑ J ∈ support, sqWord J) ∈ ademIdeal →
    ∀ J ∈ support, J.length = I.length →
      I.getLast?.getD 0 ≤ J.getLast?.getD 0 := by
  sorry

end OMA.S_mo_497814
