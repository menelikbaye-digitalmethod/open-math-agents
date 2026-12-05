import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3

open EuclideanGeometry
open scoped Classical

-- Select a dense family whose weighted incidence relations are consistent.
-- A vertical unit in their span would certify a linear dependence of the
-- incidence vectors with nonzero total logarithmic weight.
def H1 : Prop :=
  ∀ ρ' δ : ℝ, 0 < ρ' → 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T' : Finset (V × V × V), ρ' * (V.card : ℝ) ^ 2 ≤ (T'.card : ℝ) →
        (T' : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T', (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T',
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.1 = e.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
        ∃ U ⊆ T', η * (V.card : ℝ) ^ 2 ≤ (U.card : ℝ) ∧
          ∃ W : Submodule ℝ ((V → ℝ) × ℝ), ((0, 1) : (V → ℝ) × ℝ) ∉ W ∧
            ∀ e ∈ U, ∀ t : ℝ, (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
              (Pi.single e.2.2 (1 : ℝ) - Pi.single e.1 1, Real.log |1 - t|) ∈ W ∧
              (Pi.single e.2.2 (1 : ℝ) - Pi.single e.2.1 1, Real.log |t|) ∈ W

-- The last coordinate on such a subspace descends through the first
-- projection, then extends linearly from its image to the ambient space.
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (W : Submodule ℝ ((ι → ℝ) × ℝ)),
    ((0, 1) : (ι → ℝ) × ℝ) ∉ W →
      ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ (v : ι → ℝ) (r : ℝ), (v, r) ∈ W → L v = r

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1.H2 := by
  intro extract extend ρ δ hρ hδ
  obtain ⟨η, hη, N, h⟩ := extract ρ δ hρ hδ
  refine ⟨1, η, hη, N, ?_⟩
  intro V hn hV X Y Z hx hy hz hxy hxz hyz T hc hi hp hd
  obtain ⟨U, hU, hu, W, hw, hrel⟩ := h V hn hV X Y Z hx hy hz hxy hxz hyz T hc hi hp hd
  obtain ⟨L, hL⟩ := extend V W hw
  let p : V → ℝ := fun x => L (Pi.single x 1)
  refine ⟨U, hU, hu, p, p, p, {0}, by simp, ?_⟩
  intro e he t ht
  obtain ⟨ha, hb⟩ := hrel e he t ht
  have h₁ := hL _ _ ha
  have h₂ := hL _ _ hb
  rw [map_sub] at h₁ h₂
  simp only [Finset.mem_singleton, p]
  constructor <;> linarith

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3
