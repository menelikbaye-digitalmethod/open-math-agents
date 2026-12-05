import Mathlib

/-!
# In-sample principal-component scores and their normal approximation

Source: Alexander Klein, https://mathoverflow.net/questions/122963 (CC BY-SA 3.0).
Formalization: @thomasharvey94.

The component of interest is the vector of scores on the same centered sample
that supplied the loadings. Its variance uses divisor n. For Gaussian rows the
score in a fixed observation is a spherical coordinate in dimension d=n-1,
scaled by sqrt d. Selecting a positive component by the feature Gram matrix
allows ordering it by eigenvalue. The sign convention must likewise depend
only on the Gram matrix when using signed scores.

The theorem records the centered Gaussian invariance, score standardization,
normal coupling, two exact beta-density integrals, and counterexamples with
prescribed small-variance score shapes. Squared scores under the spherical
model have the classical d times Beta(1/2,(d-1)/2) law for d>1. The proof identifies this distribution by matching every moment on the unit
interval. A rotation gives the spherical recurrence, and the beta density
satisfies the same recurrence. The finite-sample counterexamples require no probability
model. All covariance comparisons there use the unscaled centered Gram matrix.
-/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory RealInnerProductSpace
noncomputable section
namespace OMA.S_mo_122963
namespace PCAScores

def columnA {n : ℕ} (M : ℝ) (i : Fin n × Bool) := if i.2 then M else -M

def columnB {n : ℕ} (u : Fin n → ℝ) (i : Fin n × Bool) := u i.1

def kurt {ι : Type*} [Fintype ι] (v : ι → ℝ) :=
  (Fintype.card ι : ℝ) * (∑ i, (v i)^4) / (∑ i, (v i)^2)^2

def sparse (k : ℕ) : Fin (k+2) → ℝ := Fin.cons 1 (Fin.cons (-1) (fun _ => 0))

end PCAScores

namespace PCARate

abbrev normal := gaussianReal 0 1

abbrev product (d : ℕ) := Measure.pi fun _ : Fin d => normal

def energy {d : ℕ} (g : Fin d → ℝ) := ∑ i, (g i)^2

def sphereScore {d : ℕ} (g : Fin d → ℝ) (j : Fin d) :=
  (Real.sqrt d / Real.sqrt (energy g)) * g j

def errSq {d : ℕ} (g : Fin d → ℝ) (j : Fin d) := (sphereScore g j-g j)^2

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def direction {d : ℕ} (z : Space d) : Space d := ‖z‖⁻¹ • z

def directionLaw (d : ℕ) := (stdGaussian (Space d)).map direction

end PCARate

namespace PCAGeometry

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ones (n : ℕ) : E n := WithLp.toLp 2 (fun _ => 1)

abbrev H (n : ℕ) : Submodule ℝ (E n) := (ℝ ∙ ones n)ᗮ

def center {n : ℕ} (hn : 0<n) (x : E n) : H n :=
  ⟨x - (⟪ones n,x⟫ / n) • ones n, by
    have ones_inner (z : E n) : ⟪ones n,z⟫ = ∑ i, z i := by simp [PiLp.inner_apply, ones]
    have ones_sq : ⟪ones n,ones n⟫ = (n:ℝ) := by rw [ones_inner]; simp [ones]
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      ones_sq, div_mul_cancel₀ _ hn', sub_self]⟩

def contrast {n : ℕ} (hn : 0<n) (i : Fin n) : H n :=
  center hn (EuclideanSpace.single i 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def gram {p : ℕ} (X : Fin p → V) (a b : Fin p) : ℝ := ⟪X a,X b⟫

def score {p : ℕ} (X : Fin p → V) (v : Fin p → ℝ) : V := ∑ a, v a • X a

def normalized (x : V) : V := ‖x‖⁻¹ • x

def mix {p q : ℕ} (M : Fin p → Fin q → ℝ) (Z : Fin q → V) (a : Fin p) : V :=
  ∑ b, M a b • Z b

def joint {p q : ℕ} (M : Fin p → Fin q → ℝ) (load : (Fin p → Fin p → ℝ) → Fin p → ℝ)
    (Z : Fin q → V) : (Fin p → Fin p → ℝ) × V :=
  let X := mix M Z
  (gram X, normalized (score X (load (gram X))))

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

end PCAGeometry

open PCAScores PCAGeometry PCARate in
theorem main :
    (∀ (n q : ℕ) (hn : 0<n), MeasurePreserving
      (fun Z : Fin q → E n => fun b => center hn (Z b))
      (Measure.pi fun _ : Fin q => stdGaussian (E n))
      (Measure.pi fun _ : Fin q => stdGaussian (H n))) ∧
    (∀ (n p q : ℕ) (M : Fin p → Fin q → ℝ)
      (load : (Fin p → Fin p → ℝ) → Fin p → ℝ), Measurable load →
      ∀ (U : H n ≃ₗᵢ[ℝ] H n),
        (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
          (fun Z => ((joint M load Z).1, U (joint M load Z).2)) =
        (Measure.pi fun _ : Fin q => stdGaussian (H n)).map (joint M load)) ∧
    (∀ (n p : ℕ) (hn : 1<n) (X : Fin p → H n) (v : Fin p → ℝ)
      (lambda : ℝ), 0<lambda → ∀ i : Fin n,
      (∀ a, ∑ b, gram X a b * v b = lambda*v a) → (∑ a, (v a)^2)=1 →
      ‖normalized (score X v)‖ = 1 ∧
      Real.sqrt n * ((score X v : H n) : E n) i / Real.sqrt lambda =
        Real.sqrt ((n:ℝ)-1) * ⟪‖contrast (by omega) i‖⁻¹ • contrast (by omega) i,
                                  normalized (score X v)⟫) ∧
    (∀ (n p q : ℕ), 1<n →
      ∀ (M : Fin p → Fin q → ℝ) (load : (Fin p → Fin p → ℝ) → Fin p → ℝ),
      Measurable load → ∀ (i : Fin n) (j : Fin (n-1)),
      (∀ᵐ Z ∂(Measure.pi fun _ : Fin q => stdGaussian (H n)),
        score (mix M Z) (load (gram (mix M Z))) ≠ 0) →
      (Measure.pi fun _ : Fin q => stdGaussian (H n)).map
          (fun Z : Fin q → H n => Real.sqrt n * ((joint M load Z).2 : E n) i) =
        (product (n-1)).map (fun g => sphereScore g j)) ∧
    (∀ (d : ℕ), 0<d → ∀ i : Fin d,
      (product d).map (fun g => g i) = normal ∧
      Real.sqrt (∫ g, (sphereScore g i-g i)^2 ∂(product d)) ≤ Real.sqrt (2/(d:ℝ)) ∧
      (∫ g, sphereScore g i ∂(product d)) = 0 ∧
      (∫ g, (sphereScore g i)^2 ∂(product d)) = 1 ∧
      (∫ g, (sphereScore g i)^4 ∂(product d)) = 3*d/(d+2)) ∧
    (∀ (d : ℕ), 1<d → ∀ i : Fin d,
      (product d).map (fun g => (sphereScore g i)^2 / (d:ℝ)) =
        betaMeasure (1/2) (((d:ℝ)-1)/2)) ∧
    (∀ (d : ℝ), 1<d →
      (∫ x, (d*x)*betaPDFReal (1/2) ((d-1)/2) x) = 1 ∧
      (∫ x, (d*x)^2*betaPDFReal (1/2) ((d-1)/2) x) = 3*d/(d+2)) ∧
    (∀ (n : ℕ) (u : Fin n → ℝ) (M : ℝ), (∑ i, u i)=0 →
      (∑ i, (u i)^2) < n*M^2 →
      (∑ i : Fin n × Bool, columnA M i) = 0 ∧
      (∑ i, columnB u i) = 0 ∧ (∑ i, columnA M i * columnB u i) = 0 ∧
      (∑ i, (columnB u i)^2) < (∑ i : Fin n × Bool, (columnA M i)^2) ∧
      kurt (columnB u) = kurt u) ∧
    (∀ k : ℕ, (∑ i, sparse k i) = 0 ∧ kurt (sparse k) = (k+2:ℝ)/2) ∧
    kurt (fun b : Bool => if b then (1:ℝ) else -1) = 1 := by
  sorry

end OMA.S_mo_122963
