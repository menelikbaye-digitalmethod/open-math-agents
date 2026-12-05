import Mathlib

namespace OMA.S_arxiv_2611_33646

open Manifold Bundle MeasureTheory Filter
open scoped Manifold ContDiff BigOperators Bundle ENNReal Topology

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Model n) (TangentSpace (𝓡 n) (M := M))

/-- Pull the tangent metric back by the inverse of a chart. -/
noncomputable def chartMetric {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (p : M) (x : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let inv := (chartAt (Model n) p).symm
  let D := mfderiv (𝓡 n) (𝓡 n) inv x
  fun i j =>
    g.inner (inv x) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

noncomputable def coordinateDerivative {n : ℕ} (i : Fin n)
    (f : Model n → ℝ) (x : Model n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Christoffel symbols of the Levi-Civita connection in the chart. -/
noncomputable def christoffel {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g x)⁻¹) a b *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

/-- The upper component a of the curvature of the coordinate triple i, j, k. -/
noncomputable def curvature {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y a j k) x -
    coordinateDerivative j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k -
      christoffel g x a j b * christoffel g x b i k)

abbrev ChartMetric (n : ℕ) := Model n → Matrix (Fin n) (Fin n) ℝ

/-- The Ricci contraction with positive scalar curvature on a round sphere. -/
noncomputable def ricci {n : ℕ} (g : ChartMetric n) (x : Model n) (j k : Fin n) : ℝ :=
  ∑ a, curvature g x a a j k

noncomputable def scalar {n : ℕ} (g : ChartMetric n) (x : Model n) : ℝ :=
  ∑ i, ∑ j, ((g x)⁻¹) i j * ricci g x i j

noncomputable def schouten {n : ℕ} (g : ChartMetric n) (x : Model n) (i j : Fin n) : ℝ :=
  (ricci g x i j - scalar g x / (2 * ((n : ℝ) - 1)) * g x i j) / ((n : ℝ) - 2)

/-- The trace-free curvature tensor, with the fourth index lowered by the metric. -/
noncomputable def weyl {n : ℕ} (g : ChartMetric n) (x : Model n) (i j k l : Fin n) : ℝ :=
  (∑ a, g x a l * curvature g x a i j k) -
    (g x i l * schouten g x j k + g x j k * schouten g x i l -
      g x i k * schouten g x j l - g x j l * schouten g x i k)

abbrev ChartTensor (n r : ℕ) := Model n → (Fin r → Fin n) → ℝ

/-- The derivative index is placed first in the covariant tensor. -/
noncomputable def covariantDerivative {n r : ℕ} (g : ChartMetric n) (T : ChartTensor n r) :
    ChartTensor n (r + 1) :=
  fun x I =>
    let J : Fin r → Fin n := I ∘ Fin.succ
    coordinateDerivative (I 0) (fun y => T y J) x -
      ∑ j, ∑ a, christoffel g x a (I 0) (J j) * T x (Function.update J j a)

noncomputable def weylDerivative {n : ℕ} (g : ChartMetric n) : (r : ℕ) → ChartTensor n (r + 4)
  | 0 => fun x I => weyl g x (I 0) (I 1) (I 2) (I 3)
  | r + 1 => covariantDerivative g (weylDerivative g r)

/-- All chart components of the indicated covariant derivative vanish at p. -/
def VanishesAt {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (r : ℕ) (p : M) :
    Prop :=
  ∀ I, weylDerivative (chartMetric g p) r (chartAt (Model n) p p) I = 0

noncomputable def laplacian {n : ℕ} (g : ChartMetric n) (f : Model n → ℝ) (x : Model n) : ℝ :=
  ∑ i, ∑ j, ((g x)⁻¹) i j *
    (coordinateDerivative i (coordinateDerivative j f) x -
      ∑ a, christoffel g x a i j * coordinateDerivative a f x)

/-- The positive Yamabe solutions normalized to conformal scalar curvature 4n(n−1). -/
def YamabeSolution {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) (u : M → ℝ) : Prop :=
  ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ ∀ p,
    let x := chartAt (Model n) p p
    let G := chartMetric g p
    let f := u ∘ (chartAt (Model n) p).symm
    0 < u p ∧
      -laplacian G f x + ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) * scalar G x * u p =
        (n : ℝ) * ((n : ℝ) - 2) * (u p) ^ (((n : ℝ) + 2) / ((n : ℝ) - 2))

/-- Riemannian volume is the Hausdorff measure normalized to Euclidean volume.
The conformal factor u contributes the density u to the power 2n/(n−2). -/
noncomputable def conformalVolume {n : ℕ} {M : Type} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) (u : M → ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace (𝓡 n) (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model n) (TangentSpace (𝓡 n) (M := M)) :=
    ⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩
  letI := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  volume (Metric.closedBall (0 : Model n) (1 / 2)) *
    ∫⁻ p, ENNReal.ofReal ((u p) ^ (2 * (n : ℝ) / ((n : ℝ) - 2)))
      ∂Measure.hausdorffMeasure (n : ℝ)

/-- The round n-sphere of radius one half has scalar curvature 4n(n−1). -/
noncomputable def roundVolume (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) / (2 : ℝ)^n)

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
      25 ≤ n →
      (∃ g : SmoothMetric n M, ∀ p, 0 < scalar (chartMetric g p) (chartAt (Model n) p p)) →
      ∀ (p : M) (l : ℕ), (if n ≤ 29 then 6 else if n ≤ 51 then 4 else 2) ≤ l →
        ∃ (g : SmoothMetric n M) (u : ℕ → M → ℝ),
          (∀ j < l, VanishesAt g j p) ∧
          (∀ q : M, ¬ VanishesAt g l q) ∧
          (∀ k, YamabeSolution g (u k)) ∧
          (∃ q : ℕ → M, Tendsto q atTop (𝓝 p) ∧ Tendsto (fun k => u k (q k)) atTop atTop) ∧
          (∀ k, conformalVolume g (u k) < roundVolume n) ∧
          Tendsto (fun k => conformalVolume g (u k)) atTop (𝓝 (roundVolume n)) := by
  sorry

end OMA.S_arxiv_2611_33646
