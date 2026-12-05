import Mathlib

/-!
# Sampling confidence for the persistent homology of a point cloud

Source: https://mathoverflow.net/questions/453879/description-of-a-point-cloud-being-undersampled-wrt-persistent-homology-confi
Credit: @romechenko

The coverage argument is the one used in Fasy, Lecci, Rinaldo, Wasserman,
Balakrishnan and Singh, arXiv:1303.7117. We work with persistent ranks of
closed offsets, which measure the classes surviving across an interval.
-/

namespace OMA.S_mo_453879

open CategoryTheory MeasureTheory

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def offset {d : ℕ} (K : Set (Euclidean d)) (r : ℝ) : Set (Euclidean d) :=
  {x | Metric.infDist x K ≤ r}

noncomputable def rationalHomology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)

noncomputable def persistentRank {d : ℕ} (k : ℕ) (K : Set (Euclidean d))
    (a b : ℝ) : Cardinal :=
  if h : a ≤ b then
    let inclusion : TopCat.of (offset K a) ⟶ TopCat.of (offset K b) :=
      TopCat.ofHom ⟨fun x => ⟨x.val, le_trans x.property h⟩,
        continuous_subtype_val.subtype_mk _⟩
    Module.rank ℚ (LinearMap.range ((rationalHomology k).map inclusion).hom)
  else 0

noncomputable def sampleLaw {d : ℕ} (μ : Measure (Euclidean d)) (n : ℕ) :
    Measure (Fin n → Euclidean d) :=
  Measure.pi fun _ => μ

noncomputable def failureProbability {d : ℕ} (μ : Measure (Euclidean d)) (n : ℕ)
    (K : Set (Euclidean d)) (ε : ℝ) : ℝ :=
  (sampleLaw μ n).real {x | ε < Metric.hausdorffDist K (Set.range x)}

theorem main :
    (∀ (d n m : ℕ) (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
      (K : Set (Euclidean d)) (ε p : ℝ) (center : Fin m → Euclidean d),
      0 < n → K.Nonempty → IsCompact K → μ K = 1 → 0 < ε → 0 < p → p ≤ 1 →
      (∀ x ∈ K, ∃ i, dist x (center i) < ε / 2) →
      (∀ i, p ≤ μ.real (Metric.ball (center i) (ε / 2))) →
      failureProbability μ n K ε ≤ m * (1 - p) ^ n) ∧
    (∀ (d n q : ℕ) (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
      (K : Set (Euclidean d)) (ε c : ℝ),
      0 < n → K.Nonempty → IsCompact K → μ K = 1 → 0 < ε → 0 < c →
      (∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ ε / 2 → c * r ^ q ≤ μ.real (Metric.ball x r)) →
      failureProbability μ n K ε ≤
        Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) / (c * (ε / 4) ^ q)) ∧
    (∀ (d k : ℕ) (K S : Set (Euclidean d)) (ε a b : ℝ),
      K.Nonempty → S.Nonempty → IsCompact K → IsCompact S → 0 ≤ ε →
      Metric.hausdorffDist K S ≤ ε → a + 2 * ε ≤ b →
      persistentRank k K (a - ε) (b + ε) ≤ persistentRank k S a b ∧
      persistentRank k S a b ≤ persistentRank k K (a + ε) (b - ε)) ∧
    (let K := Metric.sphere (0 : Euclidean 2) 1
     persistentRank 1 K (1 / 4) (1 / 2) = 1 ∧
       ∀ (n : ℕ) (α : ℝ), 0 < n → 0 < α → α < 1 →
         ∃ μ : Measure (Euclidean 2), IsProbabilityMeasure μ ∧ μ.support = K ∧
           (∀ y : Euclidean 2, μ {y} = 0) ∧
           1 - α < (sampleLaw μ n).real
             {x | persistentRank 1 (Set.range x) (1 / 4) (1 / 2) = 0}) := by
  sorry

end OMA.S_mo_453879
