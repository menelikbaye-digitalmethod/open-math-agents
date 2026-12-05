import Mathlib
import Mathlib.Analysis.Real.Hyperreal

/-!
# Non-ultrametric absolute values with higher-rank positive values

Source: https://mathoverflow.net/questions/444974

Allow an absolute value to take values in an ordered field. An Archimedean
ordered target rules out distinct multiplicative Archimedean classes above
one. With a non-Archimedean target such classes can occur even though the
absolute value obeys the ordinary triangle inequality and fails the
ultrametric inequality. Absolute value on the hyperreals is an example.
-/

namespace OMA.S_mo_444974

structure OrderedAbsoluteValue {K L : Type*} [Field K] [Field L] [LinearOrder L]
    (v : K → L) : Prop where
  nonnegative : ∀ x, 0 ≤ v x
  zero_iff : ∀ x, v x = 0 ↔ x = 0
  one : v 1 = 1
  multiplicative : ∀ x y, v (x * y) = v x * v y
  triangle : ∀ x y, v (x + y) ≤ v x + v y

def HigherRank {K L : Type*} [Field L] [LinearOrder L] (v : K → L) : Prop :=
  ∃ x y, 1 < v x ∧ 1 < v y ∧ ∀ n : ℕ, (v x) ^ n < v y

def Ultrametric {K L : Type*} [Add K] [LinearOrder L] (v : K → L) : Prop :=
  ∀ x y, v (x + y) ≤ max (v x) (v y)

theorem main :
    (∀ (K L : Type*) [Field L] [LinearOrder L] [IsStrictOrderedRing L] [Archimedean L]
      (v : K → L), ¬ HigherRank v) ∧
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      OrderedAbsoluteValue (abs : K → K) ∧ ¬ Ultrametric (abs : K → K)) ∧
    HigherRank (abs : Hyperreal → Hyperreal) := by
  sorry

end OMA.S_mo_444974
