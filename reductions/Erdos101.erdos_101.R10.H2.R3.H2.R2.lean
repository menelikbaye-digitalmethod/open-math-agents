import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3

-- Reduction Erdos101.erdos_101.R10.H2.R3.H2.R2 of step Erdos101.erdos_101.R10.H2.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2

open scoped Classical

-- In stereographic coordinates, sort by a generic linear functional and divide
-- the order into equal-sized blocks. Each repeated-block pair costs at most
-- one circle. Pigeonholing the remaining circles fixes four distinct blocks.
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ U C : Finset (Fin 3 → ℝ), M ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
      η * (U.card : ℝ) ^ 2 ≤ C.card →
      ∃ (D : Finset (Fin 3 → ℝ)) (t : ℝ) (cut : Fin 3 → ℝ),
        D ⊆ C ∧ δ * (U.card : ℝ) ^ 2 ≤ D.card ∧ StrictMono cut ∧
        let height := fun u : Fin 3 → ℝ => (u 0 + t * u 1) / (1 - u 2)
        ∀ n ∈ D, ∀ i : Fin 3,
          (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
            height u < cut i)).card = i.val + 1

-- The geometric core has one incident point in each of four parallel strips.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ U D : Finset (Fin 3 → ℝ), N ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
      (∀ n ∈ D, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
      ∀ (t : ℝ) (cut : Fin 3 → ℝ), StrictMono cut →
      (let height := fun u : Fin 3 → ℝ => (u 0 + t * u 1) / (1 - u 2)
      ∀ n ∈ D, ∀ i : Fin 3,
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
          height u < cut i)).card = i.val + 1) →
      (D.card : ℝ) < δ * (U.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R3.H2 := by
  intro extract sparse η hη _
  obtain ⟨δ, hδ, M, hM⟩ := extract η hη
  obtain ⟨N, hN⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro U C hsize hsphere _ _ _ hfiv hfour _ _
  by_contra! hdense
  obtain ⟨D, t, cut, hsub, hlarge, hcut, hstrip⟩ :=
    hM U C ((le_max_left M N).trans hsize) hsphere hfour hdense
  exact (not_lt_of_ge hlarge) (hN U D ((le_max_right M N).trans hsize)
    hsphere hfiv (fun n hn => hfour n (hsub hn)) t cut hcut hstrip)

end OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2
