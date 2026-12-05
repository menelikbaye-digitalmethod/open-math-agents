import Mathlib

/-!
# The value of the asymmetric two-player coin game

Source: https://mathoverflow.net/questions/331250
Credit: DreamConspiracy (question), @Brean0 (threshold formula and formalization).

The state is the ratio of Alice's remaining target to Bob's remaining target.
A stationary policy assigns a positive stake to each positive ratio. The
finite rational table below determines the value for every positive real ratio.
-/

namespace OMA.S_mo_331250

/-- A policy depends only on the current normalized state. -/
def Admissible (s : ℝ → ℝ) : Prop := ∀ a, 0 < a → 0 < s a

/-- Probability of an Alice win in at most the given number of further flips,
starting from positive remaining targets in the ratio `a : 1`. -/
noncomputable def winBy (s : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, a =>
    let x := s a
    ((if a ≤ x then 1 else winBy s n (a - x)) +
     (if 1 ≤ x then 0 else winBy s n (a / (1 - x)))) / 2

/-- The probability of ever winning under a given policy. An infinite play
on which Alice never wins contributes zero. -/
noncomputable def policyValue (s : ℝ → ℝ) (a : ℝ) : ℝ :=
  sSup (Set.range fun n => winBy s n a)

/-- Supremum over all admissible stationary policies, as in the question. -/
noncomputable def gameValue (a : ℝ) : ℝ :=
  sSup {p | ∃ s, Admissible s ∧ p = policyValue s a}

/-- Combine the heads and tails thresholds when inverting one round. -/
def combine : WithTop ℚ → WithTop ℚ → WithTop ℚ
  | none, none => ⊤
  | some h, none => ((1 + h : ℚ) : WithTop ℚ)
  | none, some t => (t : WithTop ℚ)
  | some h, some t => ((min t (t * (1 + h) / (1 + t)) : ℚ) : WithTop ℚ)

/-- Entry `j` of row `n` is a strict threshold for reaching `j` winning leaves
out of `2^n`. Entry zero is infinity. Indices beyond the row have value zero. -/
def threshold : ℕ → ℕ → WithTop ℚ
  | 0, j => if j = 0 then ⊤ else 0
  | n + 1, j =>
    let K := 2 ^ n
    if j ≤ K then ⊤
    else if 2 * K < j then 0
    else
      let T := threshold n
      let first := j - K
      ((List.range (K - first + 1)).map fun u =>
        let i := first + u
        combine (T i) (T (j - i))).foldl max (combine (T first) (T K))

/-- Every real ratio lies below infinity. Finite thresholds use strict
comparison in the reals, including at rational endpoints. -/
def below (a : ℝ) : WithTop ℚ → Prop
  | none => True
  | some t => a < (t : ℝ)

/-- Fraction of positive entries' indices whose threshold exceeds `a`. -/
noncomputable def tableValue (n : ℕ) (a : ℝ) : ℝ := by
  classical
  exact ((Finset.range (2 ^ n)).filter (fun i => below a (threshold n (i + 1)))).card /
    (2 ^ n : ℝ)

/-- The stationary game value at each positive real target ratio equals
the supremum of its explicitly computed dyadic values. -/
theorem main : ∀ a : ℝ, 0 < a →
    gameValue a = sSup (Set.range fun n => tableValue n a) := by
  sorry

end OMA.S_mo_331250
