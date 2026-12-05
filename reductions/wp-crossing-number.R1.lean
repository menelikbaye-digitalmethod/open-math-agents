import OMAStatements.S_wp_crossing_number

/-! # Rectilinear crossing minima via signed-side counts -/

namespace OMA.R_wp_crossing_number_R1

open OMA.S_wp_crossing_number
open scoped Classical

-- For an ordered pair of base points, count the choices of one point on
-- each side. Each convex four-set contributes four, and each nonconvex
-- four-set contributes six, to the sum over ordered base pairs.
def H1 : Prop :=
  ∀ A : Finset P, GeneralPosition A →
    2 * rectCross A +
      (∑ p ∈ A, ∑ q ∈ A,
        (A.filter (fun r => 0 < side p q r)).card *
          (A.filter (fun r => side p q r < 0)).card) = 6 * A.card.choose 4

-- Aichholzer, Orden, Ramos and Salazar: every crossing minimizer has a
-- triangular convex hull. For cardinality at most three take T = A.
def H2 : Prop :=
  ∀ A : Finset P, GeneralPosition A →
    (∀ B : Finset P, GeneralPosition B → B.card = A.card → rectCross A ≤ rectCross B) →
    ∃ T ⊆ A, T.card ≤ 3 ∧ (A : Set P) ⊆ convexHull ℝ (T : Set P)

-- The remaining signed-side optimization can start with a triangular
-- hull. A halving deficit should allow a strict increase in opposite-side
-- pair counts, regardless of the other incidence statistics.
def H3 : Prop :=
  let score := fun A : Finset P =>
    ∑ p ∈ A, ∑ q ∈ A,
      (A.filter (fun r => 0 < side p q r)).card *
        (A.filter (fun r => side p q r < 0)).card
  ∀ A B : Finset P, GeneralPosition A → GeneralPosition B → B.card = A.card →
    (∃ T ⊆ A, T.card ≤ 3 ∧ (A : Set P) ⊆ convexHull ℝ (T : Set P)) →
    halvingLines A < halvingLines B →
    ∃ C : Finset P, GeneralPosition C ∧ C.card = A.card ∧ score A < score C

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_crossing_number.main := by
  intro identity hull improve A hA minimum B hB hcard
  by_contra! h
  obtain ⟨C, hC, hCA, hscore⟩ := improve A B hA hB hcard (hull A hA minimum) h
  dsimp only at hscore
  have hAeq := identity A hA
  have hCeq := identity C hC
  rw [hCA] at hCeq
  have hle := minimum C hC hCA
  omega

end OMA.R_wp_crossing_number_R1
