import Mathlib

/-!
Source: https://mathoverflow.net/questions/356870
Credit: @joaonevess

Question: “For any sufficiently large $d\in\mathbb{N}$, does there exist a
probability measure $\Psi$ supported on the Euclidean ball in $\mathbb{R}^d$
for which $|\widehat{\Psi}[\omega]|\le C\cdot
\exp(-\|\omega\|^{0.99}_2)$ for all $\omega$, or perhaps for all $\omega$
satisfying $\|\omega\|_2 \gtrsim \log(d)$ (here $C$ is any dimension-independent
constant)? More modestly, it would even be good to know if there is any such
distribution $\Psi$ satisfying super-algebraic decay, perhaps outside of a
radius of $d^{o(1)}$.”

The sole answer, beginning “Unfortunately, I think one can't get any kind
of decay within a radius of order $\sqrt{d}$”, gives the obstruction by
radial symmetrization. The proof finds a coordinate direction with second
moment at most 1/d and uses the quadratic lower bound for cosine at a
frequency of norm sqrt(d).

The answer's unit-radius convention is used. Support means the closed unit
ball has full mass. The transform is Mathlib's characteristic function,
with phase e^(i⟨x,ω⟩). Reversing the sign conjugates the transform.
The logarithmic lower cutoff is a fixed positive multiple of log d.
Super-algebraic decay is read in the same dimension-uniform sense as the
preceding bound, with a constant for each inverse power of the frequency
norm and a common positive cutoff bounded eventually by d^ε for every ε>0.
The alternatives are a disjunction. The parenthetical about signed measures
is motivation for the probability-measure question. There are no numerical
data, and the normalization agrees with a transform of value one at zero.
-/

open MeasureTheory Filter

namespace OMA.S_mo_356870

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def UnitBallProbabilities (D : ℕ) (μ : (d : ℕ) → Measure (Vec d)) : Prop :=
  ∀ d, D ≤ d → IsProbabilityMeasure (μ d) ∧ (∀ᵐ x ∂μ d, ‖x‖ ≤ 1)

def DecayBound (D : ℕ) (μ : (d : ℕ) → Measure (Vec d))
    (radius : ℕ → ℝ) (bound : ℝ → ℝ) : Prop :=
  ∀ d, D ≤ d → ∀ ω : Vec d, radius d ≤ ‖ω‖ → ‖charFun (μ d) ω‖ ≤ bound ‖ω‖

noncomputable def StretchedExponential (C t : ℝ) : ℝ := C * Real.exp (-(t ^ (99 / 100 : ℝ)))

theorem main :
  (∃ D μ C, 0 < C ∧ UnitBallProbabilities D μ ∧
    DecayBound D μ (fun _ => 0) (StretchedExponential C)) ∨
  (∃ D μ C K, 0 < C ∧ 0 < K ∧ UnitBallProbabilities D μ ∧
    DecayBound D μ (fun d => K * Real.log d) (StretchedExponential C)) ∨
  (∃ D μ R, UnitBallProbabilities D μ ∧ (∀ d, 0 < R d) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, R d ≤ (d : ℝ) ^ ε) ∧
    ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 < C ∧ DecayBound D μ R (fun t => C / t ^ k)) := by
  sorry

end OMA.S_mo_356870
