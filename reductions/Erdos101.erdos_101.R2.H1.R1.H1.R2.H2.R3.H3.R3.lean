import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3

open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T' : Finset (S × S × S),
      (∀ e ∈ T', line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ e ∈ T', (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4

def H2 : Prop :=
  ∀ h1 h2 h3 s1 t : ℝ,
    h3 = (1 - s1) * h1 + s1 * h2 →
    t * h3 = s1 * h2 →
    (1 - t) * h3 = (1 - s1) * h1

def H3 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ S S1 S2 S3 : Finset ℝ², 1 ≤ S.card →
    ∀ T' : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T'.card →
      (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3) →
      1 ≤ S1.card ∧ 1 ≤ S2.card ∧ 1 ≤ S3.card

def H4 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      1 ≤ S1.card ∧ 1 ≤ S2.card ∧ 1 ≤ S3.card →
      (∀ e ∈ T, (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4) →
      ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
          ∀ e ∈ U, ∀ t : ℝ,
            (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
            (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
            t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
            (1 - t) * (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H3 := by
  intro h1 h2 h3 h4 ρ hρ
  obtain ⟨η, hη, N, hN⟩ := h4 ρ hρ
  refine ⟨η, hη, max N 1, fun S hSN h5 S1 S2 S3 hparts T hcard hinj hT _ _ _ => ?_⟩
  have hne := h3 ρ hρ S S1 S2 S3 (le_trans (le_max_right N 1) hSN) T hcard (fun e he => ⟨(hT e he).1, (hT e he).2.1, (hT e he).2.2.1⟩)
  have h4p := h1 S h5 T (fun e he => (hT e he).2.2.2.1)
  obtain ⟨U, hUT, hUcard, h, s, hs1, hU⟩ := hN S (le_trans (le_max_left N 1) hSN) h5 S1 S2 S3 hparts T hcard hinj hT hne h4p
  refine ⟨U, hUT, hUcard, h, s, hs1, fun e he t ht => ?_⟩
  obtain ⟨ha, hb, _⟩ := hU e he t ht
  have _ := h2 (h e.1 : ℝ) (h e.2.1 : ℝ) (h e.2.2 : ℝ) (s e.1 : ℝ) t ha hb
  exact ⟨ha, hb⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3
