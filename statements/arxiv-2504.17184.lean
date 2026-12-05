import Mathlib

/-!
# Non-existence of spherical m-stiff configurations for d ≥ 3, m ≥ 6

Source: https://arxiv.org/abs/2504.17184
Credit: @max-otc

Conjecture: for d ≥ 3 and m ≥ 6 there is no m-stiff configuration in S^{d-1}.
An m-stiff configuration is a finite nonempty X on the unit sphere of ℝ^d that is a spherical
(2m-1)-design and lies on m parallel hyperplanes. Formalized as: some unit vector v takes at most m
distinct values ⟨v,x⟩ on X (a (2m-1)-design takes at least m, so this means exactly m).
Design: the average of every polynomial of degree ≤ 2m-1 over X equals its average over the sphere
(normalized surface measure `Measure.toSphere`).
-/

namespace OMA.S_arxiv_2504_17184

/-- X is a spherical t-design in ℝ^d: for every real polynomial of total degree ≤ t, the average
over X equals the average over the unit sphere. -/
def IsSphDesign (d t : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ t →
    (∑ x ∈ X, MvPolynomial.eval (fun i => x i) p) / (X.card : ℝ) =
      (∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.eval (fun i => (y : EuclideanSpace ℝ (Fin d)) i) p
          ∂((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).toSphere)) /
        (((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).toSphere
          Set.univ).toReal)

/-- X is an m-stiff configuration in S^{d-1}: a nonempty finite subset of the unit sphere, a
(2m-1)-design, lying on at most m (hence exactly m) parallel hyperplanes. -/
def IsStiff (d m : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  X.Nonempty ∧ (∀ x ∈ X, ‖x‖ = 1) ∧ IsSphDesign d (2 * m - 1) X ∧
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      (X.image (fun x => @inner ℝ _ _ v x)).card ≤ m

theorem main : ∀ d m : ℕ, 3 ≤ d → 6 ≤ m →
    ¬ ∃ X : Finset (EuclideanSpace ℝ (Fin d)), IsStiff d m X := by
  sorry

end OMA.S_arxiv_2504_17184
