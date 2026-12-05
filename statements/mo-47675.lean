import Mathlib

/-!
# Grid refinement in Bretthorst's interpolation and deconvolution model

Question by Pascal Orosco, https://mathoverflow.net/questions/47675 (CC BY-SA 2.5).
Model: G. L. Bretthorst, “Bayesian Interpolation and Deconvolution” (1992),
https://bayes.wustl.edu/glb/deconvolution.pdf, Eqs. 17, 27–30, 52, 112.
Formalization: @thomasharvey94.

Indices 0 through m are physical pixels. The citation uses two extra ghost
pixels and unscaled second differences. Its fixed boundary multipliers .999
and 1.001 give extrapolation lengths L=1000 and R=1001. The recovered pixel
operator inverts arbitrary second-difference and ghost residuals. Taking inner
products of its physical rows gives cov; fast evaluates the same Green sum in
a fixed number of arithmetic operations. blend handles general sampled linear
responses including the convolution response in the question.

In the interpolation example, input data are the two endpoint readings (1,1)
and fixed epsilon=1. Completing the square in the report's Eq. 52 gives the
location and squared Cauchy scale parameters below, with m=2n. At a measured
endpoint the posterior concentrates at 1. At an unmeasured midpoint its
location and scale both grow linearly with m. Positive limiting scale divided
by m rules out a tight posterior. This answers the unconditional convergence
question in the negative for the printed model.

For deconvolution, the last two conjuncts give an invariant common choice of
units and a sufficient limit criterion using the data Gram matrix, cross
covariance and target variance. A singular limiting Gram matrix, a fitted
regularizer and the known-noise posterior are outside this criterion.
-/
open Finset Filter Matrix
open scoped Topology BigOperators Matrix
noncomputable section
namespace OMA.S_mo_47675


def L : ℝ := 1000
def R : ℝ := 1001
def b : ℝ := 1001 / 1000

def G (m k i : ℝ) := (L + min k i) * (m + R - max k i) / (m + L + R)

def cov (m k l : ℕ) : ℝ :=
  (∑ i ∈ range (m+1), G m k i * G m l i) + G m k 0 * G m l 0 + G m k m * G m l m / b^2

def powerSum (a c d n : ℝ) := a*n*(n-1)*(2*n-1)/6 + c*n*(n-1)/2 + d*n

def fast (m k l : ℝ) : ℝ :=
  let U := m + R
  let sum₁ := (U-k)*(U-l)*powerSum 1 (2*L) (L^2) (k+1)
  let sum₂ := (k+L)*(U-l)*(powerSum (-1) (U-L) (U*L) (l+1) - powerSum (-1) (U-L) (U*L) (k+1))
  let sum₃ := (k+L)*(l+L)*(powerSum 1 (-2*U) (U^2) (m+1) - powerSum 1 (-2*U) (U^2) (l+1))
  (sum₁ + sum₂ + sum₃ + (L*(U-k))*(L*(U-l)) + ((k+L)*R)*((l+L)*R)/b^2) / (m+L+R)^2

def potential (m : ℕ) (z : ℕ → ℝ) (k : ℝ) := ∑ i ∈ range (m+1), G m k i * z i

/-- Apply all physical and ghost residuals to recover a pixel. The left residual
is u[-1] - .999*u[0] and the right residual is u[m] - 1.001*u[m+1]. -/
def recover (m : ℕ) (z : ℕ → ℝ) (left right k : ℝ) :=
  potential m (fun i => z i + (if i=0 then left else 0) - (if i=m then right/b else 0)) k +
    (if k = -1 then left else 0) - (if k = m+1 then right/b else 0)

/-- Covariance of two sampled linear responses on the physical grid. -/
def blend (m : ℕ) (u v : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (m+1), u k * ∑ l ∈ range (m+1), v l * C k l

def filtered (m : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ range (m+1), u k * G m k i

/-- A, c and j are data covariance, cross covariance and target variance, all
in common units. η is the observation noise variance in those same units. -/
def filterParameters {N : ℕ} (y : Fin N → ℝ) (η : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (c : Fin N → ℝ) (j : ℝ) : ℝ × ℝ :=
  let P := (A + η • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
  (c ⬝ᵥ (P *ᵥ y), (y ⬝ᵥ (P *ᵥ y)) * (j - c ⬝ᵥ (P *ᵥ c)) / ((N:ℝ)-1))

/-- Two observations with value one and fixed epsilon one. The source's Eq. 52
has Cauchy degrees of freedom for these two data. -/
def pointLocation (a b d e f : ℝ) := ((d-b)*e+(a-b)*f)/(a*d-b^2)
def pointScaleSq (a b d e f j : ℝ) :=
  ((a+d-2*b)/(a*d-b^2))*(j - (d*e^2-2*b*e*f+a*f^2)/(a*d-b^2))
def parameters (m k : ℕ) : ℝ × ℝ :=
  let a := cov m 0 0 + 1
  let bc := cov m 0 m
  let d := cov m m m + 1
  let e := cov m 0 k
  let f := cov m k m
  (pointLocation a bc d e f, pointScaleSq a bc d e f (cov m k k))

theorem main :
    (∀ (m : ℕ) (z : ℕ → ℝ) (left right : ℝ),
      let u := recover m z left right
      (u (-1) - (999/1000 : ℝ)*u 0 = left) ∧ (u m-b*u (m+1) = right) ∧
      ∀ k : ℕ, k ≤ m → 2*u k-u (k-1)-u (k+1) = z k) ∧
    (∀ m k l : ℕ, k ≤ l → l ≤ m → cov m k l = fast m k l) ∧
    (∀ (m : ℕ) (u v : ℕ → ℝ), blend m u v (cov m) =
      (∑ i ∈ range (m+1), filtered m u i * filtered m v i) +
        filtered m u 0 * filtered m v 0 + filtered m u m * filtered m v m / b^2) ∧
    (Tendsto (fun n : ℕ => (parameters (2*n) 0).1) atTop (𝓝 1) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) 0).2) atTop (𝓝 0) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) n).1 / (2*n:ℝ)) atTop (𝓝 ((1/L+1/R)/8)) ∧
     Tendsto (fun n : ℕ => (parameters (2*n) n).2 / (2*n:ℝ)^2) atTop (𝓝 ((1/L^2-1/(L*R)+1/R^2)/48))) ∧
    (∀ (N : ℕ) (y c : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (r j s : ℝ),
      0 < s → (A+r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0 →
      filterParameters y (s*r) (s • A) (s • c) (s*j) = filterParameters y r A c j) ∧
    (∀ (N : ℕ) (y : Fin N → ℝ) (η j : ℕ → ℝ) (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
      (c : ℕ → Fin N → ℝ) (A₀ : Matrix (Fin N) (Fin N) ℝ) (c₀ : Fin N → ℝ) (j₀ : ℝ),
      Tendsto η atTop (𝓝 0) → Tendsto A atTop (𝓝 A₀) → Tendsto c atTop (𝓝 c₀) →
      Tendsto j atTop (𝓝 j₀) → A₀.det ≠ 0 →
      Tendsto (fun n => filterParameters y (η n) (A n) (c n) (j n)) atTop
        (𝓝 (filterParameters y 0 A₀ c₀ j₀))) := by
  sorry

end OMA.S_mo_47675
