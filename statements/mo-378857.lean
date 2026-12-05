import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The permanent over a finite field is the weighted sum of perfect matchings
of the bipartite support graph. Even over an odd finite field, orthogonality
does not prevent cancellation of the matching weights.

Source: https://mathoverflow.net/questions/378857
-/

namespace OMA.S_mo_378857

open Matrix

noncomputable def matchings {ι R : Type} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (U : Matrix ι ι R) : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ j, U (σ j) j ≠ 0)

theorem main :
    (∀ (ι R : Type) [Fintype ι] [DecidableEq ι] [CommSemiring R] (U : Matrix ι ι R),
      U.permanent = ∑ σ ∈ matchings U, ∏ j, U (σ j) j) ∧
    (∃ U : Matrix (Fin 2) (Fin 2) (ZMod 7),
      Uᵀ * U = 1 ∧ (matchings U).card = 2 ∧ U.permanent = 0) := by sorry

end OMA.S_mo_378857
