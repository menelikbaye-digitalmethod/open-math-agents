import Mathlib

/-!
# What can I further assume about the speeds of runners of Lonely Runner Conjecture WLOG?

Source: https://mathoverflow.net/questions/206427
Credit: @zarnab222-dev

The source states the Lonely Runner Conjecture for a set V of k distinct positive integers: some
t in [0, 1] has ||t v|| >= 1/(k+1) for every v in V, where ||x|| is the distance from x to the
nearest integer. It asserts that it is trivially verifiable that one can also assume WLOG:
for every integer r with 2 <= r <= k+1 some v in V is divisible by r. This states that
assumption is without loss of generality: for each k >= 1, the conjecture for all such V is
equivalent to the conjecture for those V that also satisfy the divisibility condition. (The
second WLOG condition of the source, for even r in [k+2, 2k+1], is not stated.) The distance
||x|| is |x - round x|, and V is a Finset of positive naturals with exactly k elements.
-/

namespace OMA.S_mo_206427

/-- The distance from x to the nearest integer. -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

/-- The conclusion of the Lonely Runner Conjecture for the speed set V with k runners. -/
def Lonely (k : ℕ) (V : Finset ℕ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ V, 1 / ((k : ℝ) + 1) ≤ nd (t * v)

/-- V is a set of k distinct positive integers. -/
def Speeds (k : ℕ) (V : Finset ℕ) : Prop := V.card = k ∧ ∀ v ∈ V, 0 < v

theorem main : ∀ k : ℕ, 1 ≤ k →
    ((∀ V : Finset ℕ, Speeds k V → (∀ r ∈ Finset.Icc 2 (k + 1), ∃ v ∈ V, r ∣ v) → Lonely k V) ↔
      (∀ V : Finset ℕ, Speeds k V → Lonely k V)) := by
  sorry

end OMA.S_mo_206427
