import Mathlib

namespace OMA.S_arxiv_2509_21253

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

private abbrev Lattice (d : ℕ) := Fin d → ℤ
private abbrev Bond (d : ℕ) := Sym2 (Lattice d)
private abbrev UnitInterval := Set.Icc (0 : ℝ) 1

private noncomputable def euclideanNorm {d : ℕ} (x : Lattice d) : ℝ :=
  Real.sqrt (∑ i, (x i : ℝ) ^ 2)

private def connected {d : ℕ} (radius : ℝ) (ω : Bond d → Bool) (x y : Lattice d) : Prop :=
  Relation.ReflTransGen (fun u v =>
    u ≠ v ∧ euclideanNorm (v - u) ≤ radius ∧ ω (s(u, v)) = true) x y

/-- Each unordered pair has an independent Bernoulli coordinate. The
connection relation only uses pairs within the permitted bond range. -/
private noncomputable def law (d : ℕ) (p : UnitInterval) : Measure (Bond d → Bool) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

private noncomputable def criticalParameter (d : ℕ) (radius : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p : UnitInterval, (p : ℝ) = r ∧
    0 < law d p {ω | {x | connected radius ω 0 x}.Infinite}}

private noncomputable def hitProbability {d : ℕ} (radius : ℝ) (p : UnitInterval)
    (z : Lattice d) (A : Finset (Lattice d)) : ℝ :=
  (law d p {ω | ∃ x ∈ A, connected radius ω z x}).toReal

private noncomputable def tau {d : ℕ} (radius : ℝ) (p : UnitInterval) (z : Lattice d) : ℝ :=
  (law d p {ω | connected radius ω 0 z}).toReal

private noncomputable def rieszCapacity {d : ℕ} (A : Finset (Lattice d)) : ℝ :=
  (sInf {energy : ℝ | ∃ μ : Lattice d → ℝ, (∀ x ∈ A, 0 ≤ μ x) ∧
    (∑ x ∈ A, μ x) = 1 ∧
    energy = ∑ x ∈ A, ∑ y ∈ A,
      (1 + euclideanNorm (y - x)) ^ (4 - (d : ℝ)) * μ x * μ y})⁻¹

/-- Asselah, Schapira and Sousi, arXiv:2509.21253
(https://arxiv.org/html/2509.21253), the comparison following
Proposition 1.6. Critical bond percolation under the two-point
asymptotic (1.1) has p-capacity comparable to Bessel–Riesz capacity
uniformly over finite sets. The model includes nearest neighbors
at unit bond range and the spread-out model at larger ranges. -/
theorem main :
    ∀ d : ℕ, 6 < d → ∀ radius : ℝ, 1 ≤ radius → ∀ p : UnitInterval,
      (p : ℝ) = criticalParameter d radius →
      let far := Filter.comap (@euclideanNorm d) atTop
      (∃ a : ℝ, 0 < a ∧ Tendsto (fun z => tau radius p z *
        euclideanNorm z ^ ((d : ℝ) - 2)) far (𝓝 a)) →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A : Finset (Lattice d),
        ∃ pCapacity : ℝ,
          Tendsto (fun z => hitProbability radius p z A / tau radius p z) far (𝓝 pCapacity) ∧
          c * rieszCapacity A ≤ pCapacity ∧ pCapacity ≤ C * rieszCapacity A := by
  sorry

end OMA.S_arxiv_2509_21253
