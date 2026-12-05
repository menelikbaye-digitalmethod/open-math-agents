import Mathlib

/-!
# Coverage by the displayed 13-link chain

Source: https://math.stackexchange.com/questions/4934709
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This checks the coverage assertion for the question's displayed 13-link chain.
The endpoints are the fourteen listed vertices in order. Rational parameters
certify membership on the corresponding real segments.
-/

namespace OMA.S_mse_4934709

abbrev Point := ℚ × ℚ × ℚ

def vertex : Fin 14 → Point :=
  ![(2,1,1), (0,3,1), (0,0,1), (2,0,1), (0,2,-1), (3,2,2), (-1,2,2),
    (2,-1,2), (2,2,2), (0,0,2), (2,2,0), (2,0,0), (0,0,0), (0,2,0)]

def pointOn (i : Fin 13) (t : ℚ) : Point :=
  let a := vertex i.castSucc
  let b := vertex i.succ
  (a.1 + t*(b.1-a.1), a.2.1 + t*(b.2.1-a.2.1), a.2.2 + t*(b.2.2-a.2.2))

theorem main : ∀ x y z : Fin 3, ∃ i : Fin 13, ∃ t : ℚ,
    0 ≤ t ∧ t ≤ 1 ∧ pointOn i t = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  sorry

end OMA.S_mse_4934709