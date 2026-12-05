import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4

/-!
# Three-way degree core and x-coordinate separation for barycentric triples

Reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4.H2` by peeling low-degree
vertices in all three triple coordinates simultaneously and deriving distinctness
of all three first coordinates on every surviving triple.

1. `H1`: iteratively prune vertices whose degree in any coordinate of `T₁` falls
   below `(η₀ / 6) * S.card`, yielding a core `T' ⊆ T₁` of size at least
   `(η₀ / 2) * S.card ^ 2` supported on `A₀ × A₁ × A₂` where every active
   vertex has minimum degree at least `(η₀ / 6) * S.card` in its coordinate,
   and every triple in `T'` has all three first coordinates distinct.
2. `H2`: extract the bounded triangle-ratio subsystem `T ⊆ T'` from this
   regularized high-degree barycentric triple core.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

/-- Three-way vertex-degree pruning and first-coordinate separation for a
non-vertical barycentric triple system. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    ExplicitDisjoint T₁ → η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
    (∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T' ⊆ T₁, ∃ A₀ A₁ A₂ : Finset S,
      (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ T'.card ∧
      (∀ e ∈ T', e.1 ∈ A₀ ∧ e.2.1 ∈ A₁ ∧ e.2.2 ∈ A₂) ∧
      (∀ x ∈ A₀, (η₀ / 6) * S.card ≤ (T'.filter (fun e => e.1 = x)).card) ∧
      (∀ y ∈ A₁, (η₀ / 6) * S.card ≤ (T'.filter (fun e => e.2.1 = y)).card) ∧
      (∀ z ∈ A₂, (η₀ / 6) * S.card ≤ (T'.filter (fun e => e.2.2 = z)).card) ∧
      (∀ e ∈ T', (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧ (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0)

/-- Bounded triangle-ratio subsystem extraction from a three-way high-degree
barycentric triple core with pairwise distinct first coordinates. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T' : Finset (S × S × S), ∀ A₀ A₁ A₂ : Finset S,
      ExplicitDisjoint T' → δ * (S.card : ℝ) ^ 2 ≤ T'.card →
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', e.1 ∈ A₀ ∧ e.2.1 ∈ A₁ ∧ e.2.2 ∈ A₂) →
      (∀ x ∈ A₀, (δ / 3) * S.card ≤ (T'.filter (fun e => e.1 = x)).card) →
      (∀ y ∈ A₁, (δ / 3) * S.card ≤ (T'.filter (fun e => e.2.1 = y)).card) →
      (∀ z ∈ A₂, (δ / 3) * S.card ≤ (T'.filter (fun e => e.2.2 = z)).card) →
      (∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
        (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T', (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T' ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

/-- Reduce `R4.H2` to the three-way high-degree barycentric core extraction. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4.H2 := by
  intro hprune hcore η₀ hη₀
  obtain ⟨k, η, hη, N, hN⟩ := hcore (η₀ / 2) (half_pos hη₀)
  refine ⟨k, η, hη, N, ?_⟩
  intro S hSN hnc hmel T₁ hED hT₁card hinj hT₁el a b d habd
  obtain ⟨T', hT'sub, A₀, A₁, A₂, hT'card, hT'mem, hdeg0, hdeg1, hdeg2, hxsep⟩ :=
    hprune η₀ hη₀ S T₁ hED hT₁card (fun e he => (hT₁el e he).2.2.2.2) a b d habd
  have hED' : ExplicitDisjoint T' :=
    ⟨fun _ _ _ _ ha hb => hED.inj₀ (hT'sub ha) (hT'sub hb),
     fun _ _ _ _ ha hb => hED.inj₁ (hT'sub ha) (hT'sub hb),
     fun _ _ _ _ ha hb => hED.inj₂ (hT'sub ha) (hT'sub hb)⟩
  have hT'el : ∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
      (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro e he
    obtain ⟨h12, h13, h23, hl4, hx12⟩ := hT₁el e (hT'sub he)
    obtain ⟨hx13, hx23⟩ := hxsep e he
    exact ⟨h12, h13, h23, hl4, hx12, hx13, hx23⟩
  have hdiv : η₀ / 2 / 3 = η₀ / 6 := by ring
  obtain ⟨T, hTsub, hTcard, K, hKcard, hKprop⟩ :=
    hN S hSN hnc hmel T' A₀ A₁ A₂ hED' hT'card
      (hinj.mono (Finset.coe_subset.mpr hT'sub)) hT'mem
      (by simpa only [hdiv] using hdeg0)
      (by simpa only [hdiv] using hdeg1)
      (by simpa only [hdiv] using hdeg2)
      hT'el a b d (fun e he => habd e (hT'sub he))
  exact ⟨T, hTsub.trans hT'sub, hTcard, K, hKcard, hKprop⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R3
