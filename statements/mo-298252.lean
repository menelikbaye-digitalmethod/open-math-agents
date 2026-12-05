import Mathlib

/-! For the smoothing process on ℤ², sites have independent rate-one Poisson
clocks and average their four neighbors. The backwards random walk gives the
expectation by the Poisson series below (Ferrari–Niederhauser, equations
(12)–(16)). The statement gives its time regularity for bounded initial data
and, locally, for general data satisfying the displayed moment condition.
Source: https://mathoverflow.net/questions/298252
Reference: https://arxiv.org/abs/math/0312402
Credit: @ihor-sokoliuk -/
namespace OMA.S_mo_298252

abbrev Site := ℤ × ℤ

/-- The k-step simple-random-walk average of f, starting at the given site. -/
noncomputable def walk (f : Site → ℝ) : ℕ → Site → ℝ
  | 0, x => f x
  | k+1, (a,b) => (walk f k (a+1,b) + walk f k (a-1,b) +
      walk f k (a,b+1) + walk f k (a,b-1)) / 4

/-- At physical time t≥0 this is the mean given by Poissonizing the walk.
Complex time is used to assert analyticity of that same explicit series. -/
noncomputable def mean (f : Site → ℝ) (x : Site) (z : ℂ) : ℂ :=
  Complex.exp (-z) * ∑' k : ℕ, ((walk f k x / k.factorial : ℝ) : ℂ) * z ^ k

theorem main : (∀ (f : Site → ℝ) (x : Site) (R : NNReal) (z : ℂ),
    ‖z‖ < (R : ℝ) →
    Summable (fun k : ℕ => walk (fun y => |f y|) k x / k.factorial * (R : ℝ)^k) →
    AnalyticAt ℂ (mean f x) z) ∧
    (∀ (f : Site → ℝ), (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      ∀ (x : Site) (z : ℂ), AnalyticAt ℂ (mean f x) z) := by
  sorry

end OMA.S_mo_298252
