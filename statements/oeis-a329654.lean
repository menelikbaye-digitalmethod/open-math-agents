import Mathlib

/-!
# A329654: a(n) = numerator(b(n)), where b(0) = b(1) = 1 and b(n) = n*b(n-1)/b(n-2) for n >= 1.

Source: https://oeis.org/A329654
Credit: @marcusbuffett

Conjecture in the comments of the entry (Andres Cicuttin, 2019): for the general recurrence
B(0) = x, B(1) = y and B(n) = n*B(n-1)/B(n-2) for n > 1, with {x,y} any pair of nonzero real
numbers, B(n)/n approaches a cycle of six different constant values which depend on the chosen
seed {x,y}.

Formalization notes:
* The statement concerns the real recurrence B for an arbitrary nonzero seed, not the integer
  numerators a(n) of the special seed (1,1); the seed (1,1) is a special case of the claim.
* The recurrence starts at index two, as in the source: `b (n+2) = (n+2) * b (n+1) / b n`.
* Approaching a cycle of six values means: for each residue i in 1..6, the subsequence
  B(6m+i)/(6m+i) converges to a finite limit c(i); the six limits are pairwise different.
* The same conjecture is recorded in https://oeis.org/A329813; the
  definitions below follow the merged statement of that entry.
-/

namespace OMA.S_oeis_a329654

open Filter Topology

/-- `b` satisfies B(n) = n*B(n-1)/B(n-2) for every n ≥ 2. -/
def recurrence (b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, b (n+2) = ((n : ℝ)+2) * b (n+1) / b n

/-- B(n)/n approaches a cycle of six pairwise different finite constants `c 1, ..., c 6`. -/
def limitCycle (b : ℕ → ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ i : ℕ, 0 < i → i < 7 →
    Tendsto (fun n : ℕ => b (6*n+i) / ((6*n+i : ℕ) : ℝ)) atTop (𝓝 (c i))) ∧
  (∀ i j : ℕ, 0 < i → i < j → j < 7 → c i ≠ c j)

/-- For every nonzero real seed, B(n)/n approaches a cycle of six different constants. -/
theorem main :
    ∀ b : ℕ → ℝ, b 0 ≠ 0 → b 1 ≠ 0 → recurrence b → ∃ c, limitCycle b c := by
  sorry

end OMA.S_oeis_a329654
