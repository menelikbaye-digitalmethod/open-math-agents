import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1
import Mathlib

/-!
# Horizontal and Unit-Slope Triple Elimination for Non-Vertical Barycentric Triples

We split `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1.H2` into three steps:
1. `H1`: a line-injective family of non-vertical triples contains at most `|S|` horizontal triples.
2. `H2`: a line-injective family of non-vertical triples contains at most `|S|` unit-slope triples.
3. `H3`: bounded triangle-ratio subsystem extraction restricted to triples avoiding vertical,
   horizontal, and unit-slope directions.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- A line-injective family of non-vertical triples in `S × S × S` contains at most `|S|`
horizontal triples. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)),
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    (T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)).card ≤ S.card

/-- A line-injective family of non-vertical triples in `S × S × S` contains at most `|S|`
unit-slope diagonal triples. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (T₁ : Finset (S × S × S)),
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
    (T₁.filter (fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)).card ≤ S.card

/-- Bounded triangle-ratio subsystem extraction for barycentric triples avoiding vertical,
horizontal, and unit-slope directions. -/
def H3 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₂ : Finset (S × S × S), ExplicitDisjoint T₂ → η₀ * (S.card : ℝ) ^ 2 ≤ T₂.card →
      (T₂ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧
        (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T₂ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 η₀ hη₀
  obtain ⟨k, η, hη, N₀, hN₀⟩ := h3 (η₀ / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (4 / η₀) + 1)
  refine ⟨k, η, hη, max N₀ N₁, ?_⟩
  intro S hN hcap T₁ hED hcard hinj hel a b d habd
  let Th := T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
  let Td := T₁.filter (fun e => (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)
  let T₂ := T₁.filter (fun e => (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
    (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1)
  have hsub : T₁ ⊆ Th ∪ Td ∪ T₂ := by
    intro e he
    by_cases hh : (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hh⟩))
    by_cases hd : (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hd⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hh, hd⟩)
  have hcard_le : T₁.card ≤ Th.card + Td.card + T₂.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Th Td) T₂.card))
  have hcardR : (T₁.card : ℝ) ≤ (Th.card : ℝ) + (Td.card : ℝ) + (T₂.card : ℝ) := by
    exact_mod_cast hcard_le
  have hnv : ∀ e ∈ T₁, (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 := fun e he => (hel e he).2.2.2.2
  have hhR : (Th.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1 S T₁ hinj hnv
  have hdR : (Td.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2 S T₁ hinj hnv
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < S.card by omega)
  have hSge : 4 / η₀ ≤ (S.card : ℝ) := by
    have hc' : 4 / η₀ ≤ (Nat.ceil (4 / η₀) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (4 / η₀) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h4le : (4 : ℝ) ≤ η₀ * (S.card : ℝ) := by
    have := (div_le_iff₀ hη₀).mp hSge
    linarith
  have hlin : 2 * (S.card : ℝ) ≤ (η₀ / 2) * (S.card : ℝ) ^ 2 := by nlinarith
  have hT₂card : (η₀ / 2) * (S.card : ℝ) ^ 2 ≤ (T₂.card : ℝ) := by linarith
  have hT₂sub : T₂ ⊆ T₁ := Finset.filter_subset _ T₁
  have hED₂ : ExplicitDisjoint T₂ :=
    ⟨fun _ _ _ _ ha hb => hED.inj₀ (hT₂sub ha) (hT₂sub hb),
     fun _ _ _ _ ha hb => hED.inj₁ (hT₂sub ha) (hT₂sub hb),
     fun _ _ _ _ ha hb => hED.inj₂ (hT₂sub ha) (hT₂sub hb)⟩
  obtain ⟨T, hTsub, hTcard, K, hKcard, hKprop⟩ :=
    hN₀ S ((le_max_left N₀ N₁).trans hN) hcap T₂ hED₂ hT₂card
      (hinj.mono (Finset.coe_subset.mpr hT₂sub))
      (fun e he => by
        obtain ⟨he1, hh, hd⟩ := Finset.mem_filter.mp he
        obtain ⟨h1', h2', h3', h4', h5'⟩ := hel e he1
        exact ⟨h1', h2', h3', h4', h5', hh, hd⟩)
      a b d (fun e he => habd e (hT₂sub he))
  exact ⟨T, hTsub.trans hT₂sub, hTcard, K, hKcard, hKprop⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1
