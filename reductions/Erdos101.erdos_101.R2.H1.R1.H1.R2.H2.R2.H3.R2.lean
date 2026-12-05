import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2

open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  ∀ S S1 S2 S3 : Finset ℝ²,
    Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T' : Finset (S × S × S),
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      T'.card ≤ S1.card * S2.card ∧ T'.card ≤ S1.card * S3.card ∧ T'.card ≤ S2.card * S3.card

def H2 : Prop :=
  ∀ S S1 S2 S3 : Finset ℝ², ∀ T' : Finset (S × S × S),
    (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T', (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3) →
    ∀ p : S, (T'.filter (fun e => e.1 = p)).card ≤ S2.card ∧
      (T'.filter (fun e => e.2.1 = p)).card ≤ S1.card

def H3 : Prop :=
  ∀ S : Finset ℝ², ∀ T' : Finset (S × S × S),
    (∀ e ∈ T', (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    ∀ e ∈ T', ((e.2.2 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) =
      ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0)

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
      T.card ≤ S1.card * S2.card ∧ T.card ≤ S1.card * S3.card ∧ T.card ≤ S2.card * S3.card →
      (∀ p : S, (T.filter (fun e => e.1 = p)).card ≤ S2.card ∧
        (T.filter (fun e => e.2.1 = p)).card ≤ S1.card) →
      (∀ e ∈ T, ((e.2.2 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.1 : ℝ²) 0 - (e.1 : ℝ²) 0) =
        ((e.2.1 : ℝ²) 1 - (e.1 : ℝ²) 1) * ((e.2.2 : ℝ²) 0 - (e.1 : ℝ²) 0)) →
      ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
      ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
        ∀ e ∈ U, ∀ t : ℝ,
          (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
          t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4 ρ hρ
  obtain ⟨η, hη, N, hN⟩ := h4 ρ hρ
  refine ⟨η, hη, N, fun S hSN h5 S1 S2 S3 hparts T hcard hinj hT _ _ _ => ?_⟩
  have hcap := h1 S S1 S2 S3 hparts.2.2.2 T hinj (fun e he => ⟨(hT e he).1, (hT e he).2.1, (hT e he).2.2.1, (hT e he).2.2.2.2⟩)
  have hst := h2 S S1 S2 S3 T hinj (fun e he => ⟨(hT e he).1, (hT e he).2.1, (hT e he).2.2.1⟩)
  have hsl := h3 S T (fun e he => (hT e he).2.2.2.2)
  exact hN S hSN h5 S1 S2 S3 hparts T hcard hinj hT hcap hst hsl

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R2
