import Mathlib

/-!
# Bound for the quadratic-root factor in the Hecke trace

Kimball Martin and Thomas Pharis, *Rank bias for elliptic curves mod p*,
the bound for pₖ(t,n) used in the proof of Proposition 2.2.
https://arxiv.org/abs/2103.02115

For an integer trace t with t² < 4n, the two roots of X² − tX + n
are distinct complex conjugates. Their divided difference for the
power k − 1 is the factor pₖ(t,n) in the trace formula.
-/

namespace OMA.S_arxiv_2103_02115

noncomputable def quadraticRoot (t : ℤ) (n : ℕ) (sign : ℝ) : ℂ :=
  ⟨(t : ℝ) / 2, sign * Real.sqrt (4 * (n : ℝ) - (t : ℝ) ^ 2) / 2⟩

noncomputable def traceFactor (k : ℕ) (t : ℤ) (n : ℕ) : ℂ :=
  let u := quadraticRoot t n 1
  let v := quadraticRoot t n (-1)
  (u ^ (k - 1) - v ^ (k - 1)) / (u - v)

theorem main : ∀ (k : ℕ) (t : ℤ) (n : ℕ), 2 ≤ k →
    t ^ 2 < 4 * (n : ℤ) →
    ‖traceFactor k t n‖ < 2 * (4 * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
  sorry

end OMA.S_arxiv_2103_02115
