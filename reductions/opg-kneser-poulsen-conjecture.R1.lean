import OMAStatements.S_opg_kneser_poulsen_conjecture

-- Reduction opg-kneser-poulsen-conjecture.R1 of Kneser–Poulsen conjecture
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Kneser–Poulsen: at most one ball proved here, the plane, the open rest

The cases with at most one ball are proved in this file for every dimension.

* No ball: both unions are empty.
* One ball: Lebesgue measure is translation invariant, so the two balls have the same volume.

What is left is at least two balls, split by the dimension.

* `H1`: dimension at most two. Published: Bezdek and Connelly 2002, "Pushing disks apart — the
  Kneser–Poulsen conjecture in the plane" (dimension one is elementary, dimension zero is
  trivial).
* `H2`: dimension at least three, the open part of the conjecture.
-/

namespace OMA.R_opg_kneser_poulsen_conjecture_R1

open OMA.S_opg_kneser_poulsen_conjecture

open MeasureTheory Metric

/-- At least two balls in dimension at most two. -/
def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 2 → 2 ≤ m → ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

/-- At least two balls in dimension at least three. -/
def H2 : Prop :=
  ∀ (n m : ℕ), 3 ≤ n → 2 ≤ m → ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
    (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

/-- Two unit balls have the same volume. -/
lemma volume_unit_ball_eq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    volume (closedBall x 1) = volume (closedBall y 1) := by
  rw [Measure.addHaar_closedBall_center volume x 1, Measure.addHaar_closedBall_center volume y 1]

/-- The conjecture for at most one ball. -/
lemma small_case (n m : ℕ) (hm : m < 2) (p q : Fin m → EuclideanSpace ℝ (Fin n)) :
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1) := by
  have h01 : m = 0 ∨ m = 1 := by omega
  rcases h01 with rfl | rfl
  · simp
  · have e : ∀ f : Fin 1 → EuclideanSpace ℝ (Fin n),
        (⋃ i, closedBall (f i) 1) = closedBall (f 0) 1 := by
      intro f
      ext x
      simp [Fin.exists_fin_one]
    rw [e p, e q]
    exact (volume_unit_ball_eq _ _).le

theorem main : H1 → H2 → type_of% @OMA.S_opg_kneser_poulsen_conjecture.main := by
  intro h1 h2 n m p q hpq
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact small_case n m hm p q
  · rcases Nat.lt_or_ge n 3 with hn | hn
    · exact h1 n m (by omega) hm p q hpq
    · exact h2 n m hn hm p q hpq

end OMA.R_opg_kneser_poulsen_conjecture_R1
