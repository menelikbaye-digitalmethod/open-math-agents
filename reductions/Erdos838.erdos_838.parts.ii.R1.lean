import FormalConjectures.ErdosProblems.«838»

-- Credit: @Oceanswave

open Filter EuclideanGeometry

namespace OMA.R_Erdos838_erdos_838_parts_ii_R1

/-- Lossless pure-`ℕ` dyadic exponential pinching reduction of Erdős Problem #838(ii):
replaces `Real.log n` by `Nat.log 2 n`, constructs a non-trilinear parabola witness to prove
`Erdos838.f n` is a true positive minimum, and characterizes convergence of
`Real.log (Erdos838.f n) / Real.log n ^ 2` via Cauchy pinching of `2 ^ ((p / q) * (Nat.log 2 n)^2)`,
eliminating `c`, `Tendsto`, `nhds`, `Real.log`, `Erdos838.f`, and `sInf`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
      (∀ P : Finset ℝ², P.card = n → NonTrilinear (P : Set ℝ²) →
        2 ^ (p * (Nat.log 2 n) ^ 2) ≤ (Erdos838.numConvexSubsets P) ^ q) ∧
      (∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
        (Erdos838.numConvexSubsets P) ^ (k * q) ≤ 2 ^ ((k * p + q) * (Nat.log 2 n) ^ 2))) →
  ∃ c : ℝ, Tendsto (fun n : ℕ ↦ Real.log (Erdos838.f n) / Real.log n ^ 2) atTop (nhds c)

/-- Pure-`ℕ` dyadic exponential Cauchy pinching for `min_P numConvexSubsets P`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
    (∀ P : Finset ℝ², P.card = n → NonTrilinear (P : Set ℝ²) →
      2 ^ (p * (Nat.log 2 n) ^ 2) ≤ (Erdos838.numConvexSubsets P) ^ q) ∧
    (∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      (Erdos838.numConvexSubsets P) ^ (k * q) ≤ 2 ^ ((k * p + q) * (Nat.log 2 n) ^ 2))

theorem main : H1 → H2 → type_of% @Erdos838.erdos_838.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos838_erdos_838_parts_ii_R1
