import Mathlib

/-!
# Definition and Convergence of Iteratively Reweighted Least Squares

Source: https://mathoverflow.net/questions/106920
Credit: @pankajarm

What is stated: the asker minimises J(m) = sum_i rho(|x_i - m|) over real m, for a penalty rho
that is convex and differentiable, by the fixed point iteration
m(k+1) = (sum_i w_i(k) x_i) / (sum_i w_i(k)) with weights w_i(k) = rho'(|x_i - m(k)|) / |x_i - m(k)|,
and asks: does it even converge? The Lean statement says that under exactly these hypotheses the
answer is no. There is a penalty rho (the proof uses rho(r) = r^4) that is convex and
differentiable on the whole line and monotone on [0, infinity), and two data points x_0, x_1, such
that for EVERY sequence m obeying the iteration whose start m(0) is not one of the data points and
is not already a critical point of J (third hypothesis on m): (a) all
weights at all steps are strictly positive, so every step is a genuine weighted mean and no 0/0
ever occurs, and (b) the sequence m(k) has no limit.
Reading choices: `irlsWeight rho xi m` is the asker's weight rho'(|xi - m|)/|xi - m|, with
rho' the Mathlib derivative `deriv rho`; `irlsStep` is the asker's update. Division in Lean is
total, but clause (a) shows no division by zero happens along the sequences considered. The start
is excluded only when it is a data point (where the asker's weight is a 0/0 expression) or a
critical point of J (where the asker already notes the iteration stays put), the latter written
as: the derivative of J at m(0), computed as in the question as sum_i w_i (x_i - m(0)), is nonzero.
N = 2 data points. Monotonicity of rho on [0, infinity) is added so that J itself is convex.
Asks left out: whether this is the standard IRLS algorithm (terminology); which extra hypotheses
on rho (for instance rho'(r)/r nonincreasing, as for the Huber loss) restore convergence; the
notion of a contraction in probability.
How it is settled: refuted by the explicit example rho(r) = r^4, x = (-1, 1), where the update is
m -> -2m/(1+m^2); the proof file shows the iterates keep |m(k)| >= |m(1)| > 0 while any limit
would have to be 0.
-/

namespace OMA.S_mo_106920

/-- The asker's weight `rho'(|xi - m|) / |xi - m|`. -/
noncomputable def irlsWeight (ρ : ℝ → ℝ) (xi m : ℝ) : ℝ :=
  deriv ρ |xi - m| / |xi - m|

/-- One step of the asker's iteration: the weighted mean of the data with the current weights. -/
noncomputable def irlsStep (ρ : ℝ → ℝ) {N : ℕ} (x : Fin N → ℝ) (m : ℝ) : ℝ :=
  (∑ i, irlsWeight ρ (x i) m * x i) / (∑ i, irlsWeight ρ (x i) m)

theorem main : ∃ ρ : ℝ → ℝ, ConvexOn ℝ Set.univ ρ ∧ Differentiable ℝ ρ ∧
    MonotoneOn ρ (Set.Ici 0) ∧
    ∃ x : Fin 2 → ℝ, ∀ m : ℕ → ℝ,
      (∀ k, m (k + 1) = irlsStep ρ x (m k)) →
      (∀ i, m 0 ≠ x i) →
      (∑ i, irlsWeight ρ (x i) (m 0) * (x i - m 0) ≠ 0) →
      (∀ k i, 0 < irlsWeight ρ (x i) (m k)) ∧
      ¬ ∃ L : ℝ, Filter.Tendsto m Filter.atTop (nhds L) := by sorry

end OMA.S_mo_106920
