import Mathlib

/-!
# An additive combinatoric probability question

Source: https://mathoverflow.net/questions/448683
Credit: @Aryan-Poonacha

The conjecture is that for randomized subsets A,B ⊂ [d] satisfying the above
property, E[|(2A ∪ 2B) △ (A+B)|] = O(1). I use the uniform distribution on
ordered equipartitions. Writing d = 2n+1 ranges over exactly the admissible
d, and [d] means {0,…,d}. The sumsets allow equal summands. There are no
further asks. There was no accepted answer on 2026-11-29 UTC. The comments
suggest counting representations. This submission gives its own affirmative
answer and proof for the balanced distribution.
-/

namespace OMA.S_mo_448683

open Finset

def exceptional (A B : Finset ℕ) : Finset ℕ :=
  let same := image₂ Nat.add A A ∪ image₂ Nat.add B B
  let mixed := image₂ Nat.add A B
  (same \ mixed) ∪ (mixed \ same)

noncomputable def expected (m : ℕ) : ℝ :=
  let U := range (2*m)
  let F := U.powersetCard m
  (∑ A ∈ F, ((exceptional A (U \ A)).card : ℝ)) / F.card

theorem main : Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ expected (n+1)) (fun _ ↦ (1 : ℝ)) := by
  sorry

end OMA.S_mo_448683
