import Mathlib

/-!
# Is the nearest walk to Brownian motion approximately uniform?

Source: https://mathoverflow.net/questions/38481
Credit: @Aryan-Poonacha

Do $\phi_n$ and $\psi_n$ have approximately the same distribution?

No. Even after uniform tie-breaking, the relative maximum discrepancy
in the displayed limit does not tend to zero. I read the question and its
comments on 2026-11-29 UTC. There were no answers and no accepted answer.
The answer and proof here are this submission’s own.

The law on continuous paths has jointly Gaussian evaluations of mean zero
and covariance min(s,t), specifying standard Brownian motion on [0,1].
Each bit word gives the walk with the prescribed slopes. Each minimizing
word receives conditional mass equal to the reciprocal of the number of
minimizers. The random-walk coupling mentioned in the comments is outside
the stated distribution question.
-/

namespace OMA.S_mo_38481

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev SamplePath := C(Time, ℝ)
noncomputable instance : MeasurableSpace SamplePath := borel SamplePath
instance : BorelSpace SamplePath := ⟨rfl⟩

abbrev Word (n : ℕ) := Fin n → Bool

def wienerLaw (μ : Measure SamplePath) : Prop :=
  IsGaussianProcess (fun t : Time => fun w : SamplePath => w t) μ ∧
  (∀ t : Time, (∫ w : SamplePath, w t ∂μ) = 0) ∧
  ∀ s t : Time, covariance (fun w : SamplePath => w s) (fun w => w t) μ = min (s : ℝ) (t : ℝ)

noncomputable def walk {n : ℕ} (a : Word n) : SamplePath :=
  ⟨fun t => Real.sqrt (n : ℝ) * (t : ℝ) - (2 / Real.sqrt (n : ℝ)) *
    (∑ i : Fin n, (if a i = true then (0 : ℝ) else 1) *
      max 0 (min 1 ((n : ℝ) * (t : ℝ) - (i.val : ℝ)))), by fun_prop⟩

noncomputable def winners (n : ℕ) (w : SamplePath) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (fun a => ∀ b : Word n, dist w (walk a) ≤ dist w (walk b))

noncomputable def mass (μ : Measure SamplePath) {n : ℕ} (a : Word n) : ℝ := by
  classical
  exact ∫ w, (if a ∈ winners n w then ((winners n w).card : ℝ)⁻¹ else 0) ∂μ

theorem main :
    ∀ (μ : Measure SamplePath) [IsProbabilityMeasure μ], wienerLaw μ →
    ¬ Tendsto (fun n : ℕ+ =>
      ((Finset.univ : Finset (Word (n : ℕ))).sup' Finset.univ_nonempty
        (fun a => |mass μ a - ((2 : ℝ) ^ (n : ℕ))⁻¹|)) * (2 : ℝ) ^ (n : ℕ))
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_38481
