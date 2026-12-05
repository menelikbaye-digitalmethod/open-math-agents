import Mathlib

/-!
# Fitting noisy measurements with nearly parallel equations

Question by arataj, https://mathoverflow.net/questions/26152 (CC BY-SA 2.5).
Formalization: @thomasharvey94.

For any full-column-rank design the least-squares solution is an average
of exact square subsystem fits, with weights equal to squared determinants.
This volume-sampling identity is discussed by Derezinski and Warmuth,
https://arxiv.org/abs/1705.06908. We use ordered row selections: duplicates
and singular selections have weight zero, and the same factorial multiplies
the numerator and denominator. The explicit two-variable minimization theorem
addresses the nearly parallel line pairs in the question.

For any number of variables we also give a residual and parameter-error
certificate from the normal equations. Input rows and observations may first
be divided by their respective measurement-error scales. The scalar k in the
certificate is a lower bound on the squared smallest singular value.
-/

open scoped BigOperators Matrix
noncomputable section
namespace OMA.S_mo_26152

def dot {m : ℕ} (u v : Fin m → ℝ) := ∑ i, u i * v i
def wedge {m : ℕ} (a b : Fin m → ℝ) (i j : Fin m) := a i * b j - a j * b i
def mass {m : ℕ} (a b : Fin m → ℝ) := ∑ i, ∑ j, (wedge a b i j)^2
def average {m : ℕ} (a b u v : Fin m → ℝ) :=
  (∑ i, ∑ j, (wedge a b i j)^2 * (wedge u v i j / wedge a b i j)) / mass a b
def prediction {m d : ℕ} (A : Fin m → Fin d → ℝ) (x : Fin d → ℝ) := fun i => dot (A i) x
def loss {m : ℕ} (u y : Fin m → ℝ) := ∑ i, (u i - y i)^2

theorem main :
    (∀ (m : ℕ) (a b y : Fin m → ℝ), 0 < mass a b →
      let x₁ := average a b y b
      let x₂ := average a b a y
      ∀ s t : ℝ, loss (fun i => a i*x₁+b i*x₂) y ≤ loss (fun i => a i*s+b i*t) y) ∧
    (∀ (m d : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ),
      (Aᵀ*A).det ≠ 0 → ∀ j : Fin d, ((Aᵀ*A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j =
        (∑ f : Fin d → Fin m, (A.submatrix f id).det^2 *
            ((A.submatrix f id)⁻¹ *ᵥ (y ∘ f)) j) /
          (∑ f : Fin d → Fin m, (A.submatrix f id).det^2)) ∧
    (∀ (m d : ℕ) (A : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ),
      (∀ j, (∑ i, (prediction A x i - y i) * A i j) = 0) →
      ∀ h : Fin d → ℝ,
        loss (prediction A (x+h)) y = loss (prediction A x) y + dot (prediction A h) (prediction A h) ∧
        ∀ k E : ℝ, 0 < k → k * dot h h ≤ dot (prediction A h) (prediction A h) →
          loss (prediction A (x+h)) y ≤ E → dot h h ≤ (E - loss (prediction A x) y) / k) := by
  sorry

end OMA.S_mo_26152
