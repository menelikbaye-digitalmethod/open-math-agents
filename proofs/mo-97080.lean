import OMAStatements.S_mo_97080
import Mathlib

-- Disproof: A = [[1, 1], [-3, -3]] is similar to the Laplacian L = [[-1, 1], [1, -1]], and with
-- u = (1, 0) the matrix A diag u has the eigenvalue 1, so implication 2 fails. Implication 5 also
-- fails (solution5): L itself with v = (-1, 5), w = (1, 0) gives alpha = -1 and eigenvalue 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_97080
open OMA.S_mo_97080

/-- The undirected one-edge Laplacian on two vertices. -/
def L0 : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

/-- A matrix similar to `L0` (via `P0`). -/
def A0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -3, -3]

def P0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -2, 1]

lemma L0_lap : IsLaplacian L0 := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L0]
  · intro i
    fin_cases i <;> simp [L0, Fin.sum_univ_two]

lemma A0_sim : SimilarToLaplacian A0 := by
  refine ⟨L0, P0, L0_lap, ?_, ?_⟩
  · simp [P0, Matrix.det_fin_two_of]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A0, P0, L0, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma L0_sim : SimilarToLaplacian L0 := by
  refine ⟨L0, 1, L0_lap, by simp, by simp⟩

lemma charpoly2 (a b c d : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).map
      (fun x : ℝ => (x : ℂ))).det = (z - a) * (z - d) - b * c := by
  rw [Matrix.det_fin_two]
  simp

lemma A0_stable : StarNegStable A0 := by
  intro z hz
  rw [A0, charpoly2] at hz
  have h : z * (z + 2) = 0 := by
    have : (z - ((1 : ℝ) : ℂ)) * (z - ((-3 : ℝ) : ℂ)) - ((1 : ℝ) : ℂ) * ((-3 : ℝ) : ℂ) =
        z * (z + 2) := by push_cast; ring
    rw [← this]; exact hz
  rcases mul_eq_zero.mp h with h1 | h1
  · exact Or.inl h1
  · right
    have : z = -2 := by linear_combination h1
    rw [this]; norm_num

lemma L0_stable : StarNegStable L0 := by
  intro z hz
  rw [L0, charpoly2] at hz
  have h : z * (z + 2) = 0 := by
    have : (z - ((-1 : ℝ) : ℂ)) * (z - ((-1 : ℝ) : ℂ)) - ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
        z * (z + 2) := by push_cast; ring
    rw [← this]; exact hz
  rcases mul_eq_zero.mp h with h1 | h1
  · exact Or.inl h1
  · right
    have : z = -2 := by linear_combination h1
    rw [this]; norm_num

/-- Implication 2 fails for `A0` with `u = (1, 0)`: `A0 * diag u` has the eigenvalue `1`. -/
lemma fail2 : ¬ StarNegStable (A0 * Matrix.diagonal ![1, 0]) := by
  intro h
  have e : A0 * Matrix.diagonal ![1, 0] = !![1, 0; -3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A0, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e] at h
  rcases h 1 (by rw [charpoly2]; push_cast; ring) with h1 | h1
  · exact one_ne_zero h1
  · norm_num at h1

/-- Implication 5 fails for `L0` itself with `v = (-1, 5)`, `w = (1, 0)`: `w . v = -1` and
`L0 + v w^T` has the eigenvalue `1`. -/
lemma fail5 : ¬ StarNegStable (L0 + Matrix.vecMulVec ![-1, 5] ![1, 0]) := by
  intro h
  have e : L0 + Matrix.vecMulVec ![-1, 5] ![1, 0] = !![-2, 1; 6, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L0] <;> norm_num
  rw [e] at h
  rcases h 1 (by rw [charpoly2]; push_cast; ring) with h1 | h1
  · exact one_ne_zero h1
  · norm_num at h1

theorem solution : ¬ (∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℝ, SimilarToLaplacian A →
    (∀ u : Fin n → ℝ, StarNegStable A → (∀ i, 0 ≤ u i) →
      StarNegStable (A * Matrix.diagonal u)) ∧
    (∀ v w : Fin n → ℝ, StarNegStable A → w ⬝ᵥ v ≤ 0 →
      StarNegStable (A + Matrix.vecMulVec v w))) := by
  intro h
  exact fail2 ((h 2 A0 A0_sim).1 ![1, 0] A0_stable (fun i => by fin_cases i <;> simp))

end OMA.P_mo_97080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97080.main) := OMA.P_mo_97080.solution
