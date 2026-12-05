import Mathlib

/-!
# No sample-size-only deterministic bound on the empirical dual gap

Yannik, “Bounds on minimum solutions to empirical and theoretical objective
functions”, MathOverflow 381266 (2021), https://mathoverflow.net/q/381266.
Formalization by AndrewG179. We give a worst-case, not an expected-error or
high-probability, answer. Even for unit strong convexity on the real line and
P=Q uniform on {0,a}, for every positive sample size and proposed error bound,
two possible samples give opposite gaps exceeding that bound in magnitude.
Each sample repeats one support point in both marginals. The population
integrals below are exactly the two-point averages. The empirical variables
are the values and gradients in the question. For background on dual
potentials see Hütter–Rigollet, arXiv:1905.05828, §2, equation (2.3).
-/
namespace OMA.S_mo_381266

def population (a : ℝ) : Set ℝ := {v | ∃ f g : ℝ → ℝ,
  StrongConvexOn Set.univ 1 f ∧ StrongConvexOn Set.univ 1 g ∧
  (∀ x y, x*y ≤ f x + g y) ∧ v = (f 0 + f a + g 0 + g a)/2}

def empirical {n : ℕ} (x y : Fin n → ℝ) : Set ℝ := {v | ∃ f g df dg : Fin n → ℝ,
  (∀ i j, x i * y j ≤ f i + g j) ∧
  (∀ i j, f j + df j * (x i - x j) + (x j - x i)^2/2 ≤ f i) ∧
  (∀ i j, g j + dg j * (y i - y j) + (y j - y i)^2/2 ≤ g i) ∧
  v = ((∑ i, f i) + ∑ i, g i) / n}

theorem main : ∀ (n : ℕ), 0 < n → ∀ B : ℝ, ∃ a : ℝ, 0 < a ∧ ∃ s u v : ℝ,
    IsLeast (population a) s ∧
    IsLeast (empirical (fun _ : Fin n => 0) (fun _ => 0)) u ∧
    IsLeast (empirical (fun _ : Fin n => a) (fun _ => a)) v ∧
    B < s-u ∧ B < v-s := by sorry

end OMA.S_mo_381266
