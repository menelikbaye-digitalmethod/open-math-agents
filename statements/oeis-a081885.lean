import Mathlib

/-!
# A081885: Steps to reach an integer iterating x -> x*ceiling(x) from n + 1/16

Source: https://oeis.org/A081885
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Number of steps needed to reach an integer starting with n + 1/16 and iterating the map
x -> x*ceiling(x).
Conjecture: Let b(n, m) denote the number of steps needed to reach an integer starting with
n + 1/2^m and iterating the map x -> x*ceiling(x); then sum_{k=1..n} b(k, m) is asymptotic
to (m + 1) * n.
-/

namespace OMA.S_oeis_a081885

def step (x : ℚ) : ℚ :=
  x * ((⌈x⌉ : ℤ) : ℚ)

noncomputable def b (n m : ℕ) : ℕ :=
  sInf {t : ℕ | (step^[t] ((n : ℚ) + 1 / (2 : ℚ) ^ m)).den = 1}

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      Filter.Tendsto
        (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (b k m : ℝ)) / (((m + 1 : ℕ) : ℝ) * (n : ℝ)))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a081885
