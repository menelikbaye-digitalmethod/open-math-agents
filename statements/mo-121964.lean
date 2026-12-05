import Mathlib
/-! # Gaussian leg marginals do not determine a total-displacement law
Source: https://mathoverflow.net/questions/121964

The proposed determination from two normal leg distributions would require that
any two joint probability laws with those marginals give the same law for the
sum. Even for two standard normal marginals this fails, so the parameters alone
cannot specify a hybrid PDF without dependence or a stopping model.
-/
namespace OMA.S_mo_121964
open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (P Q : Measure (ℝ × ℝ)),
      IsProbabilityMeasure P → IsProbabilityMeasure Q →
      P.map Prod.fst = gaussianReal 0 1 →
      P.map Prod.snd = gaussianReal 0 1 →
      Q.map Prod.fst = gaussianReal 0 1 →
      Q.map Prod.snd = gaussianReal 0 1 →
      P.map (fun p => p.1 + p.2) = Q.map (fun p => p.1 + p.2) := by sorry
end OMA.S_mo_121964
