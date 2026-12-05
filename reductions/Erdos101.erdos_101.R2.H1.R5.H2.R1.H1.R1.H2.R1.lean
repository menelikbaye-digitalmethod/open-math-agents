import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1

-- Reduction Erdos101.erdos_101.R2.H1.R5.H2.R1.H1.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
    ∀ E : Finset (S × S × S), δ * (S.card : ℝ) ^ 2 ≤ E.card →
      (E : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ E, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ ({Prod.fst, fun e => e.2.1, fun e => e.2.2} : Finset ((S × S × S) → S)),
        ∀ e ∈ E, (δ / 3) * S.card ≤ ((E.filter fun f => p f = p e).card : ℝ)) →
      ∃ U ⊆ E, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
        let ratio := fun f : Fin 6 → S =>
          (1 - t (f 0) (f 4) (f 2)) *
          (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
        ∃ C : Finset ℝ, C.card ≤ k ∧ ∃ B : Finset S, B.card ≤ k ∧
          ∀ f : Fin 6 → S, (f 0, f 1, f 3) ∈ U → (f 0, f 4, f 2) ∈ U →
            (f 5, f 1, f 2) ∈ U → ratio f ∈ C ∨ ∃ i, f i ∈ B

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1
