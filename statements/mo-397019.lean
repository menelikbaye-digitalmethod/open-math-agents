import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Distribution of the unbiased covariance estimator with missing observations

Under independent Bernoulli observation of every entry, the corrected sample
second-moment matrix has a finite-mask joint characteristic function. The
theorem gives the mean, covariance, and centered-Gaussian diagonal Laplace
transform as well. For the centered rows in the original question the second
moment matrix is their covariance.

Source: https://mathoverflow.net/questions/397019
Estimator: K. Lounici, Bernoulli 20 (2014), 1029–1058.
-/

open MeasureTheory ProbabilityTheory
namespace OMA.S_mo_397019
noncomputable section

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Row (m : ℕ) := Finset (Fin m) × Vec m
abbrev Mat (m : ℕ) := Fin m → Fin m → ℝ

def coords {m : ℕ} (i j : Fin m) : Finset (Fin m) := {i,j}

/-- A row contribution to Lounici's estimate, with one inverse observation
probability on the diagonal and two off the diagonal. -/
def entry {m : ℕ} (δ : ℝ) (r : Row m) (i j : Fin m) : ℝ :=
  (if coords i j ⊆ r.1 then (δ^(coords i j).card)⁻¹ else 0) * (r.2 i*r.2 j)

def estimate {m n : ℕ} (δ : ℝ) (r : Fin n → Row m) (i j : Fin m) : ℝ :=
  (∑ t, entry δ (r t) i j)/(n:ℝ)

def probe {m : ℕ} (H A : Mat m) : ℝ := ∑ i, ∑ j, H i j*A i j

def phase (s : ℝ) : ℂ := Complex.exp ((s : ℂ)*Complex.I)

abbrev Mask (m : ℕ) := Finset (Fin m)

/-- The probability of the coordinate mask under independent Bernoulli sampling. -/
noncomputable def weight {m : ℕ} (δ : ℝ) (S : Mask m) : ℝ :=
  δ^S.card * (1-δ)^(m-S.card)

/-- The joint distribution of the masked estimator through its characteristic
function in every matrix direction, with its entry moments and the closed
diagonal transform for Gaussian coordinates. -/
theorem main : ∀ (m n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1),
    (∃ B : Measure (Mask m), IsProbabilityMeasure B ∧ ∀ S, B.real {S} = weight δ S) ∧
    ∀ (B : Measure (Mask m)) [IsProbabilityMeasure B] (P : Measure (Vec m)) [IsProbabilityMeasure P]
      (hB : ∀ S, B.real {S} = weight δ S),
    let Q := Measure.pi fun _ : Fin n => B.prod P
    (∀ H : Mat m, (∫ r, phase (probe H (estimate δ r)) ∂Q) =
      (∑ S : Mask m, (weight δ S : ℂ) * ∫ x, phase (probe H (entry δ (S,x)) / (n:ℝ)) ∂P)^n) ∧
    (∀ i j : Fin m, Integrable (fun x : Vec m => x i*x j) P →
      (∫ r, estimate δ r i j ∂Q) = ∫ x, x i*x j ∂P) ∧
    (∀ i j k l : Fin m, MemLp (fun x : Vec m => x i*x j) 2 P →
      MemLp (fun x : Vec m => x k*x l) 2 P →
      covariance (fun r => estimate δ r i j) (fun r => estimate δ r k l) Q =
        ((δ ^ (coords i j ∩ coords k l).card)⁻¹ * (∫ x, (x i*x j)*(x k*x l) ∂P) -
          (∫ x, x i*x j ∂P)*(∫ x, x k*x l ∂P)) / (n:ℝ)) ∧
    (∀ (j : Fin m) (v : NNReal), P.map (fun x => x j) = gaussianReal 0 v →
      ∀ t : ℝ, 0 ≤ t → (∫ r, Real.exp (-t*estimate δ r j j) ∂Q) =
        (1-δ + δ*(Real.sqrt (1+2*(v:ℝ)*t/(δ*n)))⁻¹)^n) := by
  sorry

end
end OMA.S_mo_397019
