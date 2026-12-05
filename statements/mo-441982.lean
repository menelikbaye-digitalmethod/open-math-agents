import Mathlib

/-!
# Mean and mode of absolute characteristic-polynomial coefficients

Source: https://mathoverflow.net/questions/441982
Credit: @strickvl
-/
noncomputable section
open Finset Polynomial Filter
open scoped Topology
namespace OMA.S_mo_441982

/-- In the affine space of monic degree-d polynomials, the ith hyperplane
is evaluation at i equal to zero. -/
def intersection (d : ℕ) (s : Finset ℕ) : Set ℝ[X] :=
  {p | (p.Monic ∧ p.natDegree = d) ∧ ∀ i ∈ s, p.eval (i : ℝ) = 0}

/-- Whitney's subset formula grouped by dimension. All the surviving
subsets of cardinality k have codimension k in this arrangement. -/
def coeff (d j : ℕ) : ℕ := by
  classical exact (((range (2*d)).powerset).filter
    (fun s => (intersection d s).Nonempty ∧ d-s.card=j)).card

def arrangementMean (d : ℕ) : ℝ :=
  (∑ j ∈ range (d+1), ((j * coeff d j : ℕ) : ℝ)) /
    (∑ j ∈ range (d+1), (coeff d j : ℝ))

def coeffLaw (P : ℤ[X]) (j : ℕ) : ℝ :=
  |(P.coeff j : ℝ)| / ∑ i ∈ range (P.natDegree+1), |(P.coeff i : ℝ)|

def mean (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), p j * j

def variance (p : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), p j * (j - mean p n)^2

/-- A geometric family has unbounded mean-mode distance with precise
asymptotic. For any nonzero polynomial with unimodal unsigned coefficients,
including chromatic polynomials, the variance gives a sharp lattice bound. -/
theorem main :
    (∀ d j : ℕ, coeff d j = if j ≤ d then (2*d).choose (d-j) else 0) ∧
    (∀ d j : ℕ, 0 < j → coeff d j < coeff d 0) ∧
    (∀ d : ℕ, arrangementMean d = (d : ℝ)*d.centralBinom / (4^d + (d.centralBinom : ℝ))) ∧
    Tendsto arrangementMean atTop atTop ∧
    Tendsto (fun d : ℕ => arrangementMean d / Real.sqrt ((d : ℝ)/Real.pi)) atTop (𝓝 1) ∧
    ∀ (P : ℤ[X]), P ≠ 0 → ∀ m ≤ P.natDegree,
      (∀ i < m, coeffLaw P i ≤ coeffLaw P (i+1)) →
      (∀ i, m ≤ i → i < P.natDegree → coeffLaw P (i+1) ≤ coeffLaw P i) →
      let D := |mean (coeffLaw P) P.natDegree - m|
      D*(D+1) ≤ 3 * variance (coeffLaw P) P.natDegree := by
  sorry

end OMA.S_mo_441982
