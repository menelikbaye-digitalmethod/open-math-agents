import Mathlib

namespace OMA.S_arxiv_2504_18739

open MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Lattice (d : ℕ) := Fin d → ℤ

def embed {d : ℕ} (m : Lattice d) : Space d := fun j => (m j : ℝ)

def radius {d : ℕ} (x : Space d) : ℝ := Real.sqrt (∑ j, x j ^ 2)

def coeff (d : ℕ) : ℝ := Real.Gamma ((d : ℝ) / 2 + 1) / Real.pi ^ ((d : ℝ) / 2)

def sampled {d : ℕ} (j k : Fin d) (m : Lattice d) : ℝ :=
  coeff d * (m j : ℝ) * (m k : ℝ) / (radius (embed m)) ^ (d + 2)

def heat {d : ℕ} (t : ℝ) (x : Space d) : ℝ :=
  (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(radius x ^ 2) / (2 * t))

def periodHeat {d : ℕ} (t : ℝ) (x : Space d) : ℝ :=
  ∑' m : Lattice d, heat t (x - embed m)

def partialAt {d : ℕ} (j : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  deriv (fun s : ℝ => f (Function.update x j (x j + s))) 0

def projected {d : ℕ} (j k : Fin d) (m : Space d) : ℝ :=
  -(∫ t in Set.Ioi (0 : ℝ), ∫ x : Space d, periodHeat t x *
    partialAt j (fun z => heat t z / periodHeat t z) x *
    partialAt k (fun z => heat t (z - m) / periodHeat t z) x)

/-- The integrable correction in the decomposition following (6.3). -/
def continuousCorrection {d : ℕ} (j k : Fin d) (x : Space d) : ℝ :=
  if 1 ≤ radius x then projected j k x + coeff d * x j * x k / radius x ^ (d + 2)
  else 0

def finiteNorm {ι : Type} (s : Finset ι) (p : ℝ) (f : ι → ℝ) : ℝ :=
  (∑ x ∈ s, |f x| ^ p) ^ p⁻¹

def discBound {d : ℕ} (p : ℝ) (K : Lattice d → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (s t : Finset (Lattice d)) (f g : Lattice d → ℝ),
    |∑ x ∈ t, ∑ y ∈ s, g x * K (x - y) * f y| ≤
    C * finiteNorm s p f * finiteNorm t (p / (p - 1)) g

def intNorm {d : ℕ} (p : ℝ) (f : Space d → ℝ) : ℝ :=
  (∫ x, |f x| ^ p) ^ p⁻¹

def Test {d : ℕ} (f : Space d → ℝ) : Prop := ContDiff ℝ ⊤ f ∧ HasCompactSupport f

def fourierTest {d : ℕ} (f : Space d → ℝ) (ξ : Space d) : ℂ :=
  ∫ x : Space d, (f x : ℂ) * Complex.exp
    (-2 * (Real.pi : ℂ) * Complex.I * ((∑ j, x j * ξ j : ℝ) : ℂ))

def classicalPair {d : ℕ} (j k : Fin d) (f g : Space d → ℝ) : ℝ :=
  ∫ ξ : Space d, -(ξ j * ξ k / radius ξ ^ 2) *
    ((fourierTest f ξ) * (star (fourierTest g ξ))).re

/-- The distributional convention is the explicit decomposition in Section 6. -/
def continuousPair {d : ℕ} (j k : Fin d) (f g : Space d → ℝ) : ℝ :=
  -classicalPair j k f g +
    ∫ x : Space d, g x * (∫ z : Space d, continuousCorrection j k z * f (x - z))

def contBound {d : ℕ} (p : ℝ) (pair : (Space d → ℝ) → (Space d → ℝ) → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (f g : Space d → ℝ), Test f → Test g →
    |pair f g| ≤ C * intNorm p f * intNorm (p / (p - 1)) g

def sharp (bound : ℝ → Prop) (C : ℝ) : Prop :=
  bound C ∧ ∀ B, bound B → C ≤ B

def sameNorm {d : ℕ} (p C : ℝ) (D P : Lattice d → ℝ)
    (K : (Space d → ℝ) → (Space d → ℝ) → ℝ) : Prop :=
  sharp (discBound p D) C ∧ sharp (discBound p P) C ∧ sharp (contBound p K) C

theorem main : ∀ d : ℕ, 2 ≤ d → ∀ p : ℝ, 1 < p →
    (∀ j k : Fin d, j ≠ k →
      sameNorm p ((max p (p / (p - 1)) - 1) / 2)
        (sampled j k) (fun m => projected j k (embed m)) (continuousPair j k) ∧
      sameNorm p (max p (p / (p - 1)) - 1)
        (sampled j j - sampled k k)
        (fun m => projected j j (embed m) - projected k k (embed m))
        (continuousPair j j - continuousPair k k)) ∧
    (∀ j : Fin d, ∃ C, sharp (contBound p (classicalPair j j)) C ∧
      sameNorm p C (sampled j j) (fun m => projected j j (embed m)) (continuousPair j j)) := by
  sorry

end
end OMA.S_arxiv_2504_18739
