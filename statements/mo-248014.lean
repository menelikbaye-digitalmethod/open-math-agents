import Mathlib

/-!
# A theta-function inequality for large random sign matrices

Source: https://mathoverflow.net/questions/248014 (Dierk Bormann, Conjecture 1).
Credit: @dmooney

Independent signs label entries in the unstructured ensemble, diagonals in the
Toeplitz ensemble, and cyclic diagonals in the circulant ensemble. A rectangular
circulant matrix uses the first rows of the square circulant matrix.
The theta series at zero is written as the real Gaussian sum from equation (2).
-/

namespace OMA.S_mo_248014

open MeasureTheory Filter

inductive Ensemble
  | circulant
  | toeplitz
  | general

/-- Number of independent signs needed to sample an `m` by `n` matrix. -/
def seedCount (ensemble : Ensemble) (m n : ℕ) : ℕ :=
  match ensemble with
  | .circulant => n
  | .toeplitz => m + n - 1
  | .general => m * n

def seedIndex {m n : ℕ} (ensemble : Ensemble) (i : Fin m) (j : Fin n) :
    Fin (seedCount ensemble m n) :=
  match ensemble with
  | .circulant =>
    ⟨(j.val + n - i.val % n) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  | .toeplitz => ⟨j.val + (m - 1 - i.val), by
      have := i.isLt
      have := j.isLt
      simp only [seedCount]
      omega⟩
  | .general => finProdFinEquiv (i, j)

def signMatrix {m n : ℕ} (ensemble : Ensemble)
    (seed : Fin (seedCount ensemble m n) → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ if seed (seedIndex ensemble i j) then 1 else -1

/-- The probability of an event under independent fair signs. -/
noncomputable def signProbability (d : ℕ) (event : (Fin d → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter event).card : ℝ) / Fintype.card (Fin d → Bool)

/-- The real theta sum whose period matrix is `i A / π`, evaluated at zero. -/
noncomputable def theta {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑' k : Fin n → ℤ,
    Real.exp (-(dotProduct (fun i ↦ (k i : ℝ)) (A.mulVec (fun i ↦ (k i : ℝ)))))

noncomputable def a₀ : ℝ := ∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2))

abbrev Orthogonal (n : ℕ) := ↥(Matrix.orthogonalGroup (Fin n) ℝ)

local instance (n : ℕ) : MeasurableSpace (Orthogonal n) := borel _

noncomputable def orthogonalAverage {n : ℕ} (haar : Measure (Orthogonal n))
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ R : Orthogonal n, theta (R.val.transpose * A * R.val) ∂haar

theorem main :
    ∃ haar : (n : ℕ) → Measure (Orthogonal n),
      (∀ n, (haar n).IsHaarMeasure ∧ IsProbabilityMeasure (haar n)) ∧
      ∀ (η ξ : ℝ), 0 < η → η < ξ →
      ∀ (ensemble : Ensemble) (m n : ℕ → ℕ),
        Monotone n → Tendsto n atTop atTop →
        (∀ t, m t < n t ∧ η ≤ (m t : ℝ) * Real.log (n t) / n t ∧
          (m t : ℝ) * Real.log (n t) / n t ≤ ξ) →
        ∃ γ C p : ℝ, 0 < γ ∧ 0 < C ∧ C < a₀ ∧ 0 < p ∧ p < 1 ∧
          ∃ N : ℕ, ∀ t, N ≤ n t →
            p ≤ signProbability (seedCount ensemble (m t) (n t)) (fun seed ↦
              let M := signMatrix ensemble seed
              let A := 1 + γ • (M.transpose * M)
              theta A ≤ C ^ n t * orthogonalAverage (haar (n t)) A) := by
  sorry

end OMA.S_mo_248014
