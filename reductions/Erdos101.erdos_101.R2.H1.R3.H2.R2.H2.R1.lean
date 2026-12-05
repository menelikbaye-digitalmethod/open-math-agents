import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1
open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (T₁.filter (fun e => (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0)).card ≤ S.card

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ T₁ : Finset (S × S × S),
    (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)).card ≤ S.card

def H3 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T' : Finset (S × S × S), ExplicitDisjoint T' → (η₀ / 108) * (S.card : ℝ) ^ 2 ≤ T'.card →
      (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T', c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T', (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
    ∃ T : Finset (S × S × S), T ⊆ T' ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
        (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2 h3 η₀ hη₀
  obtain ⟨k, η, hη, N₀, hN₀⟩ := h3 η₀ hη₀
  let N₁ : ℕ := max 1 (Nat.ceil (54 / η₀) + 1)
  refine ⟨k, η, hη, max N₀ N₁, ?_⟩
  intro S hN hcap T₁ hED hcard hInj hPts hcol _ a b d hBary
  let Tv := T₁.filter (fun e => (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0)
  let Th := T₁.filter (fun e => (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1)
  let T' := T₁.filter (fun e => (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1)
  have hsub : T₁ ⊆ Tv ∪ Th ∪ T' := by
    intro e he
    by_cases hv : (e.1 : ℝ²) 0 = (e.2.1 : ℝ²) 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hv⟩))
    by_cases hh : (e.1 : ℝ²) 1 = (e.2.1 : ℝ²) 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hh⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hv, hh⟩)
  have hcard_le : T₁.card ≤ Tv.card + Th.card + T'.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Tv Th) T'.card))
  have hcardR : (T₁.card : ℝ) ≤ (Tv.card : ℝ) + (Th.card : ℝ) + (T'.card : ℝ) := by exact_mod_cast hcard_le
  have hvR : (4 : ℝ) * (Tv.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast h1 S T₁ hInj (fun e he => ⟨(hPts e he).1, (hPts e he).2.2.2⟩)
  have hhR : (4 : ℝ) * (Th.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast h2 S T₁ hInj (fun e he => ⟨(hPts e he).1, (hPts e he).2.2.2⟩)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < S.card by omega)
  have hSge : 54 / η₀ ≤ (S.card : ℝ) := by
    have hc' : 54 / η₀ ≤ (Nat.ceil (54 / η₀) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (54 / η₀) ≤ S.card := le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h54le : (54 : ℝ) ≤ η₀ * (S.card : ℝ) := by have := (div_le_iff₀ hη₀).mp hSge; linarith
  have hlin : (S.card : ℝ) / 2 ≤ (η₀ / 108) * (S.card : ℝ) ^ 2 := by nlinarith
  have hT'card : (η₀ / 108) * (S.card : ℝ) ^ 2 ≤ (T'.card : ℝ) := by linarith
  have hT'sub : T' ⊆ T₁ := Finset.filter_subset _ T₁
  have hED' : ExplicitDisjoint T' :=
    ⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hT'sub h₁) (hT'sub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₁ (hT'sub h₁) (hT'sub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₂ (hT'sub h₁) (hT'sub h₂)⟩
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨T, hTT', hTcard, K, hKcard, hKmem⟩ := hN₀ S ((le_max_left N₀ N₁).trans hN) hcap T' hED'
    hT'card (hInj.mono (Finset.coe_subset.mpr hT'sub))
    (fun e he => let p := hPts e (hT'sub he); let f := (Finset.mem_filter.mp he).2;
      ⟨p.1, p.2.1, p.2.2.1, f.1, f.2, p.2.2.2⟩)
    ⟨c, fun e he => hc e (hT'sub he)⟩ a b d (fun e he => hBary e (hT'sub he))
  exact ⟨T, hTT'.trans hT'sub, hTcard, K, hKcard, hKmem⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1
