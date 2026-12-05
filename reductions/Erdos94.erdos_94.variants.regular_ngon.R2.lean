import FormalConjectures.ErdosProblems.«94»

open Filter EuclideanGeometry

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2

/-- Odd case of the regular value. For odd n, every distance class of the
regular n-gon inscribed in the unit circle occurs exactly n times, so the
sum of squared multiplicities is n ^ 2 * (n - 1) / 2. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n →
    ∑ u ∈ distanceSet (Erdos94.regularNGon n),
      (distanceMultiplicity (Erdos94.regularNGon n) u : ℝ) ^ 2 =
      (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2

/-- Even case of the regular value. For even n there are n / 2 - 1 classes
of multiplicity n plus one diameter class of multiplicity n / 2, giving
n ^ 3 / 2 - 3 * n ^ 2 / 4. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n →
    ∑ u ∈ distanceSet (Erdos94.regularNGon n),
      (distanceMultiplicity (Erdos94.regularNGon n) u : ℝ) ^ 2 =
      (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4

/-- Odd case of the universal upper bound in closed form: no convex
position attains more than the odd regular value. -/
def H3 : Prop :=
  ∀ P : Finset ℝ², Odd P.card → ConvexIndep (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 2 * ((P.card : ℝ) - 1) / 2

/-- Even case of the universal upper bound in closed form: no convex
position attains more than the even regular value. -/
def H4 : Prop :=
  ∀ P : Finset ℝ², Even P.card → ConvexIndep (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 3 / 2 - 3 * (P.card : ℝ) ^ 2 / 4

theorem main :
    H1 → H2 → H3 → H4 → type_of% @Erdos94.erdos_94.variants.regular_ngon := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  apply Eventually.of_forall
  intro n P hPn hC
  subst hPn
  rcases Nat.even_or_odd P.card with he | ho
  · rw [h2 P.card he]
    exact h4 P he hC
  · rw [h1 P.card ho]
    exact h3 P ho hC

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2
