import OMAStatements.S_mo_478996

namespace CodeDistanceMarginals

open OMA.S_mo_478996

private def weak : Code where
  entry i a := if (i = 0 ∧ a = 0) ∨ (i = 1 ∧ a = 15) then 1 else 0
  squaredNorm := 1

private def strong : Code where
  entry i a := if (i = 0 ∧ (a = 0 ∨ a = 15)) ∨ (i = 1 ∧ (a = 3 ∨ a = 12)) then 1 else 0
  squaredNorm := 2

set_option maxRecDepth 4000 in
private lemma weak_wellFormed : WellFormed weak := by decide +kernel

set_option maxRecDepth 4000 in
private lemma strong_wellFormed : WellFormed strong := by decide +kernel

set_option maxRecDepth 4000 in
private lemma weak_distance : HasDistance weak 1 := by
  refine ⟨?_, 0, 1, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 4000 in
private lemma strong_distance : HasDistance strong 2 := by
  refine ⟨?_, 0, 5, by decide +kernel, by decide +kernel⟩
  decide +kernel

set_option maxRecDepth 4000 in
private lemma oneSite_marginals :
    ∀ (q : Site) (a b : Fin 2),
      marginal (oneSiteWord q) weak a b = oneSiteValue a b ∧
        marginal (oneSiteWord q) strong a b = oneSiteValue a b := by
  decide +kernel

set_option maxRecDepth 4000 in
private lemma balanced_marginals :
    ∀ (keepHigh : Bool) (a b : Fin 4),
      marginal (balancedWord keepHigh) weak a b = balancedValue a b ∧
        marginal (balancedWord keepHigh) strong a b = balancedValue a b := by
  decide +kernel

end CodeDistanceMarginals

open CodeDistanceMarginals in
theorem OMA.solution : type_of% @OMA.S_mo_478996.main := by
  exact ⟨weak, strong, weak_wellFormed, strong_wellFormed, weak_distance,
    strong_distance, oneSite_marginals, balanced_marginals⟩
