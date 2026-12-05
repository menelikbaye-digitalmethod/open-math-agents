import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3

/-!
# Non-vertical triple extraction for bounded triangle-ratio subsystems

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3.H2` by eliminating vertical triples:

1. `H1` (vertical-triple elimination): since distinct vertical lines are pairwise disjoint on `S`
   and each triple in `T₀` supplies three distinct collinear points of `S` on its unique line,
   at most `|S| / 3` triples of `T₀` have `(e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0`, leaving a dense
   subfamily `T₁ ⊆ T₀` of size `≥ (η₀ / 2) |S|^2` with `(e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0`.
2. `H2` (bounded triangle-ratio core on non-vertical barycentric triples): extract `T ⊆ T₁`
   of density `η` whose triangle ratios `a x z * d x y / b y z` lie in a set of size `≤ k`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Vertical-triple elimination for a dense barycentric collinear-triple system. -/
def H1 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T₁ ⊆ T₀, (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      ∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0

/-- Bounded triangle-ratio subsystem extraction from a non-vertical barycentric triple system. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → η₀ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₁, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

/-- Reducing bounded triangle-ratio extraction to non-vertical barycentric triple systems. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3.H2 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨N₁, hN₁⟩ := h1 η₀ hη₀
  obtain ⟨k, η, hη, N₂, hN₂⟩ := h2 (η₀ / 2) (by linarith)
  refine ⟨k, η, hη, max N₁ N₂, ?_⟩
  intro S hN hcap T₀ hED hcard hinj hel a b d habd
  obtain ⟨T₁, hT₁sub, hT₁card, hnonv⟩ :=
    hN₁ S ((le_max_left N₁ N₂).trans hN) hcap T₀ hED hcard hinj hel a b d habd
  have hED₁ : ExplicitDisjoint T₁ :=
    ⟨fun _ _ _ _ ha hb => hED.inj₀ (hT₁sub ha) (hT₁sub hb),
     fun _ _ _ _ ha hb => hED.inj₁ (hT₁sub ha) (hT₁sub hb),
     fun _ _ _ _ ha hb => hED.inj₂ (hT₁sub ha) (hT₁sub hb)⟩
  obtain ⟨T, hTsub, hTcard, K, hKcard, hKprop⟩ :=
    hN₂ S ((le_max_right N₁ N₂).trans hN) hcap T₁ hED₁ hT₁card
      (hinj.mono (Finset.coe_subset.mpr hT₁sub))
      (fun e he => let ⟨h1', h2', h3', h4'⟩ := hel e (hT₁sub he)
        ⟨h1', h2', h3', h4', hnonv e he⟩)
      a b d (fun e he => habd e (hT₁sub he))
  exact ⟨T, hTsub.trans hT₁sub, hTcard, K, hKcard, hKprop⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1
