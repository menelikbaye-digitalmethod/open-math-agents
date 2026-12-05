import Mathlib

/-!
# The nearest Gaussian observations and the nearest means

Source: https://mathoverflow.net/questions/382719, by bolzano.

Compare the indices of the m smallest Euclidean norms in independent Gaussian
observations with the indices chosen using their means. Each observation has
identity covariance in positive dimension. Break deterministic ties by index.
The population has n+1 members. The empty-population case has error zero.

The risk has an exact sum of one-dimensional integrals. For any radius, the
degree-k elementary symmetric sums of the two kinds of crossing probabilities
give an upper bound, where k = ceil(t/2). Any fixed inside and outside subsets
of at least k members give a product lower bound. These bounds quantify the
dependence on the mean configuration. The underlying order-statistic method
is classical; related literature includes Glueck et al. (2009), Probabilities
for separating sets of order statistics.
-/
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal symmDiff
noncomputable section
namespace OMA.S_mo_382719
abbrev I (n : ℕ) := Fin (n+1)
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
def key {n : ℕ} (s : I n → ℝ) (i : I n) : ℝ ×ₗ I n := toLex (s i,i)
def Nearest {n : ℕ} (s : I n → ℝ) (m : ℕ) (A : Finset (I n)) : Prop :=
  A.card=m ∧ ∀ i∈A, ∀ j∉A, key s i < key s j
def bad {n : ℕ} (A : Finset (I n)) (m t : ℕ) : Set (I n → ℝ) :=
  {s | ∃ B, Nearest s m B ∧ t ≤ (A ∆ B).card}
def cuts {n : ℕ} (A : Finset (I n)) (m t : ℕ) : Finset (Finset (I n) × I n) := by
  classical exact univ.filter fun (B,h) => B.card=m ∧ t ≤ (A ∆ B).card ∧ h∈B
def segment {n : ℕ} (j h : I n) (r : ℝ) : Set ℝ := if j≤h then Iic r else Iio r
def side {n : ℕ} (B : Finset (I n)) (j h : I n) (r : ℝ) : Set ℝ :=
  if j∈B then segment j h r else (segment j h r)ᶜ
def mass {n : ℕ} (law : I n → Measure ℝ) (B : Finset (I n)) (h : I n) : ℝ≥0∞ :=
  ∫⁻ r, ∏ j : Fin n, law (h.succAbove j) (side B (h.succAbove j) h r) ∂law h
def radiusLaw {d : ℕ} (μ : V d) : Measure ℝ := (stdGaussian (V d)).map (fun z => ‖μ+z‖)
def gaussianRisk {n d : ℕ} (μ : I n → V d) (A : Finset (I n)) (m t : ℕ) : ℝ≥0∞ :=
  (Measure.pi fun _ : I n => stdGaussian (V d)) {z | (fun i => ‖μ i+z i‖) ∈ bad A m t}

def subsetBound {n : ℕ} (law : I n → Measure ℝ) (G : Finset (I n)) (k : ℕ) (X : Set ℝ) : ℝ≥0∞ :=
  ∑ T ∈ G.powersetCard k, ∏ j ∈ T, law j X

theorem main : ∀ (n d m t : ℕ) (μ : I n → V d), m≤n+1 → 0<t →
    (∃! A, Nearest (fun i => ‖μ i‖) m A) ∧
    ∀ A, Nearest (fun i => ‖μ i‖) m A →
      gaussianRisk μ A m t = ∑ q ∈ cuts A m t, mass (fun i => radiusLaw (μ i)) q.1 q.2 ∧
      (∀ r : ℝ, gaussianRisk μ A m t ≤
        subsetBound (fun i => radiusLaw (μ i)) A ((t+1)/2) (Ioi r) +
        subsetBound (fun i => radiusLaw (μ i)) Aᶜ ((t+1)/2) (Iic r)) ∧
      ∀ (r : ℝ) (G H : Finset (I n)), G ⊆ A → H ⊆ Aᶜ →
        (t+1)/2 ≤ G.card → (t+1)/2 ≤ H.card →
        (∏ i ∈ G, radiusLaw (μ i) (Ioi r)) * (∏ i ∈ H, radiusLaw (μ i) (Iic r)) ≤
          gaussianRisk μ A m t := by sorry

end OMA.S_mo_382719
