import Mathlib

/-!
# Echoes of the chord

Source: https://mathoverflow.net/questions/480800
Credit: @liquidk

Identical-volume echoes from distinct parents count separately and reproduce
independently, as the author clarified in the comments. The original chord is
excluded. The median is the lower median, and all tied modes are retained.
-/

namespace OMA.S_mo_480800

open Finset Polynomial

/-- The coefficient at k is the probability of exactly k echoes. Each factor
describes the independent decision whether the lower-volume chord is produced. -/
noncomputable def echoLaw (n : ℕ) : Polynomial ℚ :=
  n.strongRecOn fun m prev =>
    ∏ k : Fin m, (C ((k.val : ℚ) / m) +
      C (((m : ℚ) - k.val) / m) * X * prev k.val k.isLt)

/-- Generating polynomial counting only positive-volume descendants of a
chord of volume n+1. Each positive-volume chord also produces one zero-volume echo. -/
noncomputable def positiveLaw (n : ℕ) : Polynomial ℚ :=
  n.strongRecOn fun m prev =>
    ∏ k : Fin m, (C (((k.val : ℚ) + 1) / (m + 1)) +
      C (((m : ℚ) - k.val) / (m + 1)) * X * prev k.val k.isLt)

noncomputable def answerLaw : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => X * (positiveLaw n).comp (X ^ 2)

def meanAnswer : ℕ → ℚ
  | 0 => 0
  | n + 1 => 2 * (∑ j ∈ range (n + 1), (n.choose j : ℚ) / (j + 1).factorial) - 1

def cumulative (P : Polynomial ℚ) (m : ℕ) : ℚ :=
  ∑ j ∈ range (m + 1), P.coeff j

/-- Count the cumulative probabilities strictly below one half. -/
noncomputable def medianAnswer (P : Polynomial ℚ) : ℕ :=
  ((range (P.natDegree + 1)).filter fun m => cumulative P m < 1 / 2).card

/-- All indices in the finite support attaining its maximum probability. -/
noncomputable def modeAnswers (P : Polynomial ℚ) : Finset ℕ :=
  P.support.filter fun m => ∀ j ∈ P.support, P.coeff j ≤ P.coeff m

theorem main : ∀ n : ℕ,
    echoLaw n = answerLaw n ∧
    (derivative (echoLaw n)).eval 1 = meanAnswer n ∧
    (let m := medianAnswer (answerLaw n)
     1 / 2 ≤ cumulative (echoLaw n) m ∧
       ∀ j < m, cumulative (echoLaw n) j < 1 / 2) ∧
    ∀ m : ℕ, m ∈ modeAnswers (answerLaw n) ↔ ∀ j : ℕ, (echoLaw n).coeff j ≤ (echoLaw n).coeff m := by
  sorry

end OMA.S_mo_480800
