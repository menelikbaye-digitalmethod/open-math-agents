import Mathlib

open Polynomial

namespace OMA.S_mo_332957

def BezoutCofactor {K : Type} [Field K] (f P : Polynomial K) : Prop :=
  ∃ Q : Polynomial K, P * f + Q * f.derivative = 1

-- Source https://mathoverflow.net/questions/332957.
-- IsCoprime f f.derivative means that f has no repeated geometric root.
-- The minimum-degree cofactor comes from the unique reduced inverse of f
-- modulo f.derivative in positive derivative degree. The bound is attained
-- in every degree d between 2 and p-1 by X^d - X.
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)),
      f ≠ 0 → f.natDegree < p → IsCoprime f f.derivative →
      ∃ P, BezoutCofactor f P ∧ P.natDegree ≤ f.natDegree - 2 ∧
        (∀ S, BezoutCofactor f S → P.natDegree ≤ S.natDegree) ∧
        (2 ≤ f.natDegree → ∀ S, BezoutCofactor f S → S.natDegree < f.derivative.natDegree → S = P)) ∧
    (∀ (p k : ℕ) [Fact p.Prime], k + 2 < p →
      let f : Polynomial (ZMod p) := X ^ (k + 2) - X
      (∃ P, BezoutCofactor f P ∧ P.natDegree = k) ∧
      (∀ P, BezoutCofactor f P → k ≤ P.natDegree)) := by sorry

end OMA.S_mo_332957
