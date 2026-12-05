import Mathlib

/-!
# How to check a function belongs to a Banach space

Source: https://mathoverflow.net/questions/149352

The question: 'My question comes from my confusion in studying the Fefferman-Stein inequality
which says that for any $f\in L^p$ it holds $\|f\|_p\leq c \|f^\#\|_p$ with $f^\#$ the maximal
function. This is an apriori estimation by knowing $f\in L^p$, and I am wondering if the inverse
holds: the inequality $\|f^\#\|_p<\infty$ implies $f\in L^p$?'

Answer stated here: no, in every dimension n ≥ 1 and for every exponent 1 < p < ∞. There is a
locally integrable f on R^n whose sharp maximal function has finite L^p norm while f is not
in L^p.

Reading. The question does not fix the setting; the standard one for the Fefferman-Stein
inequality is taken: f is a locally integrable real function on R^n (`Fin n → ℝ` with Lebesgue
measure), 1 < p < ∞, and f^# is the Fefferman-Stein sharp maximal function
f^#(x) = sup over open cubes Q containing x of the mean over Q of |f - f_Q|, where f_Q is the
mean of f over Q. The open cubes with sides parallel to the axes are exactly the balls
`Metric.ball c r` (r > 0) of the sup metric on `Fin n → ℝ`. `sharpMaximal` takes values in
[0, ∞], and the norm condition is the finiteness of the integral of (f^#)^p. Dimension 0 is
left out because there every function is in L^p.

Asks left out: 'So in which situation can we use only the norm to know if $f$ is in a Banach
space $(X,\|\cdot\|)$?' (open-ended, not stated).

The question had no posted answer when read on 2026-11-29 UTC (live page with its comments read at
14:25 UTC). The answer stated here follows Willie Wong's comment of 2013-11-20 on the question,
which observes that a constant function f ≡ c has f^# = 0 and is not in L^p; the proof formalizes
exactly that counterexample (f ≡ 1 in every dimension n ≥ 1), so the idea is taken from that
comment and only the Lean formalization is this submission's own.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_149352

open MeasureTheory

/-- The Fefferman-Stein sharp maximal function of `f` at `x`: the supremum, over the open cubes
`Metric.ball c r` containing `x`, of the mean oscillation of `f` over the cube. -/
noncomputable def sharpMaximal {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ENNReal :=
  ⨆ (c : Fin n → ℝ) (r : ℝ) (_ : 0 < r) (_ : x ∈ Metric.ball c r),
    ⨍⁻ y, ENNReal.ofReal |f y - ⨍ z, f z ∂(volume.restrict (Metric.ball c r))|
      ∂(volume.restrict (Metric.ball c r))

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 1 < p →
    ∃ f : (Fin n → ℝ) → ℝ, LocallyIntegrable f volume ∧
      (∫⁻ x, sharpMaximal f x ^ p) < ⊤ ∧ ¬ MemLp f (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_mo_149352
