import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1

/-!
# Reduction of first-coefficient balancing into rainbow barycentric extraction and cocycle balancing

We split `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H1` into two clean stages:
1. `H1`: Extract from any dense four-point line configuration a dense, 3-colored,
   `ExplicitDisjoint` family of collinear triples with nonzero barycentric coordinates
   `e.2.2 = a e • e.1 + b e • e.2.1` (`a e + b e = 1`).
2. `H2`: Given any dense 3-colored `ExplicitDisjoint` barycentric triple family `(T₀, a, b)`,
   pass to a dense subfamily `T ⊆ T₀` whose first barycentric gain `a` has trivial
   monodromy along all closed walks between endpoints `e.2.2` and `e.1`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Extract a dense 3-colored `ExplicitDisjoint` family of collinear triples on distinct
four-point lines equipped with nonzero barycentric coefficients `a e + b e = 1`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T₀ : Finset (S × S × S), ∃ a b : (S × S × S) → ℝˣ,
      (ExplicitDisjoint T₀ ∧
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) ∧
      ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card

/-- Balance the first barycentric coefficient `a` on a dense subfamily `T ⊆ T₀` of any
dense 3-colored `ExplicitDisjoint` barycentric triple family. -/
def H2 : Prop :=
  ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₀ ∧
        (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₀, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₀, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      ∃ T ⊆ T₀, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        (∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
          ∃ e ∈ T, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
          (x, i) (x, j) → i = j)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 δ hδ
  obtain ⟨ρ₀, hρ₀, N₁, hExt⟩ := h1 δ hδ
  obtain ⟨ρ, hρ, N₂, hBal⟩ := h2 ρ₀ hρ₀
  refine ⟨ρ, hρ, max N₁ N₂, ?_⟩
  intro S hS hcap hdense
  obtain ⟨T₀, a, b, hmark, hsize₀⟩ := hExt S ((le_max_left ..).trans hS) hcap hdense
  obtain ⟨T, hsub, hsize, hbal⟩ := hBal S ((le_max_right ..).trans hS) hcap T₀ a b hmark hsize₀
  obtain ⟨hED, hInj, hPts, ⟨c, hc⟩, hBary⟩ := hmark
  refine ⟨T, a, b, ⟨?_, hInj.mono (Finset.coe_subset.mpr hsub),
    fun e he => hPts e (hsub he), ⟨c, fun e he => hc e (hsub he)⟩,
    fun e he => hBary e (hsub he)⟩, hsize, hbal⟩
  exact ⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hsub h₁) (hsub h₂),
    fun _ _ _ _ h₁ h₂ => hED.inj₁ (hsub h₁) (hsub h₂),
    fun _ _ _ _ h₁ h₂ => hED.inj₂ (hsub h₁) (hsub h₂)⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2
