import OMAReductions.R_Erdos99_erdos_99_R1

-- Reduction Erdos99.erdos_99.R1.H2.R1 of step H2 of Erdős Problem 99
-- Credit: @psykoescapes
-- H1 separates out the unique-diameter-pair case, admitting a second-order perturbation.
-- H2 is the remaining geometric improvement when at least two diameter pairs are active.

open Filter Metric
open scoped InnerProductSpace

namespace OMA.R_Erdos99_erdos_99_R1_H2_R1

/-- Second-order improvement when the unordered diameter pair is unique. -/
def H1 : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)),
    3 ≤ A.card → p ∈ A → q ∈ A →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) →
    dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
      (x = p ∧ y = q) ∨ (x = q ∧ y = p)) →
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = A.card ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y) ∧
      diam (B : Set (EuclideanSpace ℝ (Fin 2))) <
        diam (A : Set (EuclideanSpace ℝ (Fin 2)))

/-- Triangle-free improvement on the remaining case of two distinct unordered diameters. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    diam (A : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * Real.sqrt n →
    (∀ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ x ∈ A, ∃ y ∈ A,
      dist p q = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist x y = diam (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))) →
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set (EuclideanSpace ℝ (Fin 2))) <
        diam (A : Set (EuclideanSpace ℝ (Fin 2)))

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R1.H2 := by
  intro improveUnique improveMultiple
  filter_upwards [eventually_ge_atTop 3, improveMultiple] with n hn many
  intro A hcard hsep hunit hcap hjam htri
  obtain ⟨p, hp, q, hq, hd, _⟩ := hjam (fun _ => 0) (by intros; simp)
  by_cases unique : ∀ x ∈ A, ∀ y ∈ A,
      dist x y = diam (A : Set (EuclideanSpace ℝ (Fin 2))) →
        (x = p ∧ y = q) ∨ (x = q ∧ y = p)
  · obtain ⟨B, hB, hBsep, hBdiam⟩ :=
      improveUnique A p q (by simpa [hcard] using hn) hp hq hsep hd unique
    exact ⟨B, hB.trans hcard, hBsep, hBdiam⟩
  · push Not at unique
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := unique
    exact many A hcard hsep hunit hcap hjam htri
      ⟨p, hp, q, hq, x, hx, y, hy, hd, hxy, by tauto⟩

end OMA.R_Erdos99_erdos_99_R1_H2_R1
