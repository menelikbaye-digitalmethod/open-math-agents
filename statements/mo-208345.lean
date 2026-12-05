import Mathlib

/-!
# Convolution strictly increases entropy of shift-invariant measures on {0,1}^ℕ

Source: https://mathoverflow.net/questions/208345

Credit: Sudharsan Rajendiran

Let `μ`, `ν` be shift-invariant probability measures on the one-sided Bernoulli space
`{0,1}^ℕ`, both of positive entropy and neither equal to the `(1/2,1/2)`-Bernoulli measure.
The asker knows that `H(μ ∗ ν) ≥ max(H(μ), H(ν))` and asks how to prove the strict
inequality `H(μ ∗ ν) > max(H(μ), H(ν))`. No answer settles it (one answer checks the
Bernoulli case). We state the strict inequality, as the asker proposes.

Formalization conventions.
* `{0,1}^ℕ` is `ℕ → Bool` with the product σ-algebra; the group operation is coordinatewise
  addition mod 2, i.e. `xor`, and `μ ∗ ν` is the image of `μ × ν` under it.
* The shift is `x ↦ (n ↦ x (n + 1))`; shift-invariance is `map shift μ = μ`.
* `H` is the Kolmogorov–Sinai entropy with respect to the time-zero partition (a generator):
  with `H_n(μ) = ∑_{w ∈ {0,1}^n} -μ[w] log μ[w]` over the cylinders `[w]` of length `n`,
  `H(μ) = lim H_n(μ)/n`, which for shift-invariant `μ` equals `inf_{n ≥ 1} H_n(μ)/n` by
  subadditivity; we use the infimum.
* The `(1/2,1/2)`-Bernoulli measure is characterised by `μ[w] = 2^(-n)` for every cylinder
  of length `n`.
-/

namespace OMA.S_mo_208345

open MeasureTheory

/-- The one-sided shift on `ℕ → Bool`. -/
def shift (x : ℕ → Bool) : ℕ → Bool := fun n => x (n + 1)

/-- The cylinder set of sequences beginning with the word `w` of length `n`. -/
def cyl {n : ℕ} (w : Fin n → Bool) : Set (ℕ → Bool) := {x | ∀ i : Fin n, x i = w i}

/-- The block entropy `H_n(μ) = ∑_w -μ[w] log μ[w]`. -/
noncomputable def blockEntropy (μ : Measure (ℕ → Bool)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Bool, Real.negMulLog (μ.real (cyl w))

/-- The entropy `H(μ) = inf_{n ≥ 1} H_n(μ) / n` (equal to `lim H_n(μ)/n` for shift-invariant `μ`). -/
noncomputable def entropy (μ : Measure (ℕ → Bool)) : ℝ :=
  ⨅ n : ℕ, blockEntropy μ (n + 1) / (n + 1)

/-- The convolution `μ ∗ ν` for coordinatewise addition mod 2. -/
noncomputable def conv (μ ν : Measure (ℕ → Bool)) : Measure (ℕ → Bool) :=
  (μ.prod ν).map (fun p => fun n => xor (p.1 n) (p.2 n))

/-- `μ` is the `(1/2,1/2)`-Bernoulli measure. -/
def IsUniformBernoulli (μ : Measure (ℕ → Bool)) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Bool), μ.real (cyl w) = (1 / 2 : ℝ) ^ n

theorem main :
    ∀ (μ ν : Measure (ℕ → Bool)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ.map shift = μ → ν.map shift = ν →
      0 < entropy μ → 0 < entropy ν →
      ¬ IsUniformBernoulli μ → ¬ IsUniformBernoulli ν →
      max (entropy μ) (entropy ν) < entropy (conv μ ν) := by
  sorry

end OMA.S_mo_208345
