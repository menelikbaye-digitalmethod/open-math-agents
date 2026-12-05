import Mathlib

/-!
# Largest eigenvalue and rescaling a symmetric Bernoulli matrix

Source: https://mathoverflow.net/questions/290828

The first question asks whether scaling a symmetric Bernoulli matrix by
1 / √n before taking its largest eigenvalue gives the same distribution
as scaling the largest eigenvalue by 1 / √n.

Formalization notes:
* A sample assigns a Boolean to each strictly upper triangular position.
  True represents one, false represents zero, and the entry is reflected
  below the diagonal. The diagonal is identically one.
* The measure is a probability law on samples. Each upper triangular
  coordinate has Bernoulli law with parameter p. The equality holds
  for every such joint law.
* The largest eigenvalue is the supremum of the real spectrum, which
  is finite and nonempty for the symmetric matrices of positive size
  appearing here.
* The identity of laws holds at every positive size, so it also answers
  the comparison as n tends to infinity.
-/

open MeasureTheory

namespace OMA.S_mo_290828

abbrev Upper (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def sampleMatrix (n : ℕ) (s : Upper n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if hij : i < j then
      if s ⟨(i, j), hij⟩ then 1 else 0
    else if hji : j < i then
      if s ⟨(j, i), hji⟩ then 1 else 0
    else 1

noncomputable def largestEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (spectrum ℝ A)

theorem main : ∀ (n : ℕ) (p : Set.Icc (0 : ℝ) 1), 0 < n →
    ∀ (μ : Measure (Upper n → Bool)) [IsProbabilityMeasure μ],
    (∀ ij : Upper n, μ.map (fun s => s ij) = ProbabilityTheory.bernoulliMeasure true false p) →
    μ.map (fun s => largestEigenvalue ((Real.sqrt (n : ℝ))⁻¹ • sampleMatrix n s)) =
      μ.map (fun s => largestEigenvalue (sampleMatrix n s) / Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_mo_290828
