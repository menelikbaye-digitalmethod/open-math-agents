import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2

open scoped Classical

-- Each four-point line has a unique pair of outer-strip endpoints,
-- and two distinct projected points determine at most one normalized line.
def H1 : Prop :=
  ∀ U D : Finset (Fin 3 → ℝ),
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
      ∃ E : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)), E ⊆ U ×ˢ U ∧ D.card ≤ E.card ∧
        (∀ e ∈ E, ∃ n ∈ D,
          let h := fun u : Fin 3 → ℝ => (u 0 + t * u 1) / (1 - u 2)
          h e.1 < cut 0 ∧ cut 2 ≤ h e.2 ∧
          n 0 * e.1 0 + n 1 * e.1 1 + n 2 * (1 - e.1 2) = 0 ∧
          n 0 * e.2 0 + n 1 * e.2 1 + n 2 * (1 - e.2 2) = 0)

-- Bipartite four-cycle supersaturation, with repeated vertices allowed.
-- Applying Cauchy-Schwarz twice permits a coefficient of δ to the fourth power.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ (U : Finset (Fin 3 → ℝ)) (E : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ))), E ⊆ U ×ˢ U →
      δ * (U.card : ℝ) ^ 2 ≤ E.card →
      c * (U.card : ℝ) ^ 4 ≤ (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
        (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
        (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)).card

-- Geometric core: count ordered quadrangles whose four cross edges
-- each extend through the two inner strips on four-point lines.
def H3 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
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
      ∀ E : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)), E ⊆ U ×ˢ U →
      (∀ e ∈ E, ∃ n ∈ D,
          let h := fun u : Fin 3 → ℝ => (u 0 + t * u 1) / (1 - u 2)
          h e.1 < cut 0 ∧ cut 2 ≤ h e.2 ∧
          n 0 * e.1 0 + n 1 * e.1 1 + n 2 * (1 - e.1 2) = 0 ∧
          n 0 * e.2 0 + n 1 * e.2 1 + n 2 * (1 - e.2 2) = 0) →
      ((((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
        (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
        (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)).card : ℝ) < c * (U.card : ℝ) ^ 4

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2.H2 := by
  intro endpoints cycles sparse δ hδ
  obtain ⟨c, hc, lower⟩ := cycles δ hδ
  obtain ⟨N, upper⟩ := sparse c hc
  refine ⟨N, ?_⟩
  intro U D hn hs hf hd t cut hm ht
  obtain ⟨E, hsub, hcard, hedge⟩ := endpoints U D hs hf hd t cut hm ht
  by_contra! hlarge
  have he : (D.card : ℝ) ≤ E.card := by exact_mod_cast hcard
  exact (not_lt_of_ge (lower U E hsub (hlarge.trans he)))
    (upper U D hn hs hf hd t cut hm ht E hsub hedge)

end OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2
