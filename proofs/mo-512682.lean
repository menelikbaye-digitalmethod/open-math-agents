import OMAStatements.S_mo_512682
import Mathlib

namespace Counterexample
open OMA.S_mo_512682

def f : DihedralGroup 3 → (Fin 5 → ℤ)
  | .r i => if i = 0 then ![0,0,0,0,0]
      else if i = 1 then ![-1,-1,0,0,0] else ![0,-1,0,0,0]
  | .sr i => if i = 0 then ![0,-1,0,0,-1]
      else if i = 1 then ![0,0,0,0,-1] else ![1,0,0,0,-1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem cocycle : ∀ g h, f (g * h) = f g + (ρ g).mulVec (f h) := by
  decide

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512682.main) := by
  intro h
  obtain ⟨m, hm⟩ := h Counterexample.f Counterexample.cocycle
  have he := congrFun (hm (DihedralGroup.sr 0)) (4 : Fin 5)
  norm_num [Counterexample.f, OMA.S_mo_512682.ρ, OMA.S_mo_512682.S,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at he
  change (-1 : ℤ) = -m 4 - m 4 at he
  omega
