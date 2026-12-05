import Mathlib

/-!
# A082528: Least k such that x(k)=0 where x(1)=n x(k)=k^3*floor(x(k-1)/k^3).

Source: https://oeis.org/A082528
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture : define sequence a(n,m) m real >0 as the least k such that x(k)=0 where x(1)=n x(k)=k^m*floor(x(k-1)/k^m) then a(n,m) is asymptotic to (c(m)*n)^(1/(m+1)). where c(m) is a constant depending on m.
-/

namespace OMA.S_oeis_a082528

noncomputable def xSeq (n : ℕ) (m : ℝ) : ℕ → ℝ
  | 0 => (n : ℝ)
  | 1 => (n : ℝ)
  | k + 2 =>
    let base : ℝ := ((k + 2 : ℕ) : ℝ) ^ m
    base * ((Int.floor (xSeq n m (k + 1) / base) : ℤ) : ℝ)

noncomputable def a (n : ℕ) (m : ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ xSeq n m k = 0}

theorem main :
    ∀ m : ℝ, 0 < m →
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto
          (fun n : ℕ => (a n m : ℝ) / ((c * (n : ℝ)) ^ (1 / (m + 1))))
          Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_oeis_a082528
