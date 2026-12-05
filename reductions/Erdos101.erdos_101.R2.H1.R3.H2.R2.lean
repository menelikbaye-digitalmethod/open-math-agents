import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3

/-!
# Reduction of bounded-ratio barycentric core extraction via 3-coloring and minimum-degree peeling

We split `OMA.R_Erdos101_erdos_101_R2_H1_R3.H2` into:
1. `H1`: Passing from any dense triple family `T₀ ⊆ S³` of pairwise distinct entries to a
   3-colored, high-minimum-degree core `T₁ ⊆ T₀` retaining at least `1/54` of the density with
   every active vertex in each coordinate having degree at least `(η₀ / 162) * |S|`.
2. `H2`: Extracting the bounded-ratio subfamily `T ⊆ T₁` with `|K| ≤ k` from such a 3-colored
   high-minimum-degree core `T₁`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Every dense family `T₀` of pairwise-distinct triples on `S` contains a 3-colored
high-minimum-degree core `T₁ ⊆ T₀` with `(η₀ / 54) * |S|² ≤ |T₁|`. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∀ S : Finset ℝ², ∀ T₀ : Finset (S × S × S),
    η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
    (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
    ∃ T₁ ⊆ T₀, (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ T₁,
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card)

/-- Bounded-ratio core extraction from a 3-colored high-minimum-degree barycentric triple system. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T₁,
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3.H2 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨k, η, hη, N, hCore⟩ := h2 η₀ hη₀
  refine ⟨k, η, hη, N, ?_⟩
  intro S hS hcap T₀ hED hcard hInj hPts a b d hBary
  obtain ⟨T₁, hsub₁, hcard₁, hcol₁, hdeg₁⟩ :=
    h1 η₀ hη₀ S T₀ hcard (fun e he => ⟨(hPts e he).1, (hPts e he).2.1, (hPts e he).2.2.1⟩)
  have hED₁ : ExplicitDisjoint T₁ :=
    ⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hsub₁ h₁) (hsub₁ h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₁ (hsub₁ h₁) (hsub₁ h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₂ (hsub₁ h₁) (hsub₁ h₂)⟩
  obtain ⟨T, hsubT, hcardT, K, hKcard, hKmem⟩ :=
    hCore S hS hcap T₁ hED₁ hcard₁ (hInj.mono (Finset.coe_subset.mpr hsub₁))
      (fun e he => hPts e (hsub₁ he)) hcol₁ hdeg₁ a b d (fun e he => hBary e (hsub₁ he))
  exact ⟨T, hsubT.trans hsub₁, hcardT, K, hKcard, hKmem⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2
