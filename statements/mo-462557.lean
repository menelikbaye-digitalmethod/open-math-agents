import Mathlib

/-!
# Six-link upper bound for the binary cube

Source: https://mathoverflow.net/questions/462557
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question states that six links suffice for the three-dimensional grid
with two points per side. We formalize this upper bound with a closed chain
of six nondegenerate and pairwise distinct segments. The rational parameters
also certify coverage when the segments are viewed in real space.
-/

namespace OMA.S_mo_462557

abbrev Point := ℚ × ℚ × ℚ

def pointOn (v : Fin 7 → Point) (i : Fin 6) (t : ℚ) : Point :=
  let a := v i.castSucc
  let b := v i.succ
  (a.1 + t*(b.1-a.1), a.2.1 + t*(b.2.1-a.2.1), a.2.2 + t*(b.2.2-a.2.2))

theorem main : ∃ v : Fin 7 → Point,
    v 0 = v 6 ∧
    (∀ i : Fin 6, v i.castSucc ≠ v i.succ) ∧
    (∀ i j : Fin 6, i ≠ j →
      ¬ ((v i.castSucc = v j.castSucc ∧ v i.succ = v j.succ) ∨
         (v i.castSucc = v j.succ ∧ v i.succ = v j.castSucc))) ∧
    (∀ x y z : Fin 2, ∃ i : Fin 6, ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧
      pointOn v i t = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ))) := by
  sorry

end OMA.S_mo_462557