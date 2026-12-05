import Mathlib

/-!
# Isoperimetric inequality for $\epsilon$-expansion of a set only along a certain subspace

Source: https://mathoverflow.net/questions/409804
Credit: @pankajarm

What is stated: Question 1 of the post, for a subspace of dimension k < n. The question asks
whether the measure of the directional expansion A_V^eps = A + (V ∩ B(0, eps)) of a Borel set
A of standard Gaussian measure p has a lower bound in terms of p, k and eps analogous to the
Gaussian isoperimetric bound Phi(Phi^{-1}(p) + eps). The theorem says that for k < n and
eps ≥ 0 the only such bound is the trivial one, p itself:
(first conjunct) gamma_n(A) ≤ gamma_n(A_V^eps) for every subspace V and every set A;
(second conjunct) for every p in (0, 1) there are a subspace V of dimension k and a Borel set
A with gamma_n(A) = p and gamma_n(A_V^eps) = p. So no bound of isoperimetric type, strictly
above p, can hold in terms of p, k and eps alone when k < n.
Reading choices: R^n is Fin n → ℝ, gamma_n is the product of n copies of the standard real
Gaussian gaussianReal 0 1 (the definition gauss), the Euclidean norm of v is written
sqrt (sum of v i ^ 2), and A_V^eps is the definition expand: all x = v + a with a in A, v in V
and Euclidean norm of v at most eps. Measures are ENNReal valued, so p appears as
ENNReal.ofReal p. The second conjunct exhibits one subspace V of dimension k (a coordinate
subspace); by rotation invariance the same happens for every V, but that is not stated.
Asks left out: Question 2 (the average over a Haar random subspace V) is not stated.
How it is settled: proved; A is a half-space bounded by a hyperplane containing V, which the
expansion along V leaves unchanged, with the threshold chosen by the intermediate value
theorem for the Gaussian distribution function.
-/

namespace OMA.S_mo_409804

open MeasureTheory ProbabilityTheory

/-- The standard Gaussian measure on `Fin n → ℝ`. -/
noncomputable def gauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

/-- The expansion of `A` by vectors of `V` of Euclidean norm at most `ε`. -/
def expand {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (A : Set (Fin n → ℝ)) (ε : ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∃ a ∈ A, ∃ v ∈ V, Real.sqrt (∑ i, v i ^ 2) ≤ ε ∧ x = v + a}

theorem main : ∀ (n k : ℕ), k < n → ∀ (ε : ℝ), 0 ≤ ε →
    (∀ (V : Submodule ℝ (Fin n → ℝ)) (A : Set (Fin n → ℝ)),
        gauss n A ≤ gauss n (expand V A ε)) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      ∃ V : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ V = k ∧
        ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧ gauss n A = ENNReal.ofReal p ∧
          gauss n (expand V A ε) = ENNReal.ofReal p) := by sorry

end OMA.S_mo_409804
