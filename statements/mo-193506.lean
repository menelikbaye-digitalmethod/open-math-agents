import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic

open Finset Real

namespace OMA.S_mo_193506

theorem main :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (K : ℕ),
      0 < K →
      (Finset.univ.sum a = 2 * K) →
      ((∃ S : Finset ι, S.sum a = K) ↔
        (∃ S : Finset ι,
          (S.sum (fun i => (a i : ℝ))) /
            (S.prod (fun i => Real.exp ((a i : ℝ) / (K : ℝ))))
            ≥ (K : ℝ) / Real.exp 1)) := by
  sorry

end OMA.S_mo_193506
