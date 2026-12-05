import Mathlib

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_arxiv_2110_07115

abbrev Mat (N : ℕ) := Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ

noncomputable section

local instance (N : ℕ) : MeasurableSpace (Mat N) := borel (Mat N)

def IsUnitary {N : ℕ} (U : Mat N) : Prop :=
  U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1

/-- The normalized Haar law on the unitary group, viewed in the ambient matrices. -/
def IsHaarLaw (N : ℕ) (μ : Measure (Mat N)) : Prop :=
  IsProbabilityMeasure μ ∧ μ {U | IsUnitary U} = 1 ∧
    ∀ W : Mat N, IsUnitary W → Measure.map (fun U => W * U) μ = μ

def mix {N : ℕ} (A : Mat N) : Mat N :=
  fun i j => A (i.1, j.1) (i.2, j.2)

noncomputable def normalizedTrace (N : ℕ) (A : Mat N) : ℂ :=
  Matrix.trace A / (N : ℂ) ^ 2

def variableMatrix {N : ℕ} (U : Mat N) (k : ℕ) : Mat N :=
  if k = 0 then U else mix (U ^ k)

/-- A true letter denotes the adjoint and a false letter denotes the original matrix. -/
def wordMatrix {N : ℕ} (A : Mat N) (w : List Bool) : Mat N :=
  w.foldl (fun B adj => B * (if adj then A.conjTranspose else A)) 1

abbrev StarPolynomial := List Bool →₀ ℂ

def evalPolynomial {N : ℕ} (A : Mat N) (p : StarPolynomial) : Mat N :=
  p.sum (fun w c => c • wordMatrix A w)

/-- The standard circular moment counts noncrossing pairings of opposite letters. -/
noncomputable def circularMoment (w : List Bool) : ℂ :=
  ({p : Equiv.Perm (Fin w.length) | Function.Involutive p ∧
    (∀ i, p i ≠ i ∧ w.get (p i) ≠ w.get i) ∧
    ∀ i j, i < j → j < p i → ¬ p i < p j}.ncard : ℂ)

noncomputable def centered (N : ℕ) (μ : Measure (Mat N)) (k : ℕ)
    (p : StarPolynomial) (U : Mat N) : Mat N :=
  let ev := fun V : Mat N => evalPolynomial (variableMatrix V k) p
  ev U - (∫ V, normalizedTrace N (ev V) ∂μ) • 1

noncomputable def mixedMoment (N : ℕ) (μ : Measure (Mat N)) {r : ℕ}
    (a : Fin r → ℕ) (p : Fin r → StarPolynomial) : ℂ :=
  ∫ U, normalizedTrace N ((List.ofFn (fun i => centered N μ (a i) (p i) U)).foldl (· * ·) 1) ∂μ

/-- Corollary 5.3 of https://arxiv.org/abs/2110.07115. -/
theorem main :
    ∀ m : ℕ, 0 < m → ∀ μ : (N : ℕ) → Measure (Mat N),
      (∀ N, 0 < N → IsHaarLaw N (μ N)) →
      (∀ (k : Fin (m + 1)) (w : List Bool),
        Tendsto (fun N => ∫ U, normalizedTrace N (wordMatrix (variableMatrix U k.val) w) ∂(μ N))
          atTop (𝓝 (if k.val = 0 then (if w.count true = w.count false then 1 else 0)
            else circularMoment w))) ∧
      ∀ r : ℕ, 0 < r → ∀ (a : Fin r → Fin (m + 1)) (p : Fin r → StarPolynomial),
        (∀ i j, i.val + 1 = j.val → a i ≠ a j) →
        Tendsto (fun N => mixedMoment N (μ N) (fun i => (a i).val) p) atTop (𝓝 0) := by
  sorry

end

end OMA.S_arxiv_2110_07115
