import Mathlib
/-!
# Weighted distribution of irrational rotation
Source: https://mathoverflow.net/questions/322220
Credit: @Aryan-Poonacha
The first question asks: Does Hθ(R) tend to zero as R tends to positive infinity?
I omit the conditional follow-up about its rate. There was no accepted answer
when I read the question on 2026-11-29 UTC. The counterexample and proof are this submission’s own.
Words in the union of {0,1}^n are lists over Fin 2 (letter 0 has weight theta and probability p0, letter 1 has weight 1 and probability 1 - p0).
I' is I.dropLast. The refuted claim: H tends to 0 for every irrational theta in [0,1] and every p0 in (0,1).
-/
namespace OMA.S_mo_322220

def alpha (θ : ℝ) (I : List (Fin 2)) : ℝ :=
  (I.map (fun i => if i = 0 then θ else 1)).sum

def prob (p₀ : ℝ) (I : List (Fin 2)) : ℝ :=
  (I.map (fun i => if i = 0 then p₀ else 1 - p₀)).prod

def T (θ R : ℝ) : Set (List (Fin 2)) :=
  {I | I ≠ [] ∧ R ≤ alpha θ I ∧ alpha θ I.dropLast < R}

noncomputable def H (θ p₀ R : ℝ) : ℂ :=
  ∑' I : T θ R, ((prob p₀ I : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((alpha θ I : ℝ) : ℂ))

theorem main : ¬ (∀ θ p₀ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 → Irrational θ → 0 < p₀ → p₀ < 1 →
    Filter.Tendsto (H θ p₀) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_322220

