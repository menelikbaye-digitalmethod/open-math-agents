import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R1

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
First delete the rows meeting the exceptional set and discard rows incident to
points of low degree in the cleaned family. This preprocessing is proved here.
The remaining requirements are a four-partite subfamily in a linear
four-uniform family and a center-selection argument with high-degree support.
-/

namespace Erdos101EightCenters

open scoped Classical BigOperators

private theorem incident_rows_le {α β : Type} [DecidableEq α]
    (P : Finset α) (E : Finset β) (v : β → Finset α)
    (hrows : ∀ e ∈ E, v e ⊆ P ∧ (v e).card = 4)
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1) (p : α) :
    (E.filter (fun e => p ∈ v e)).card ≤ P.card := by
  classical
  letI : Nonempty α := ⟨p⟩
  let I := E.filter (fun e => p ∈ v e)
  have hW : ∀ e ∈ I, ∃ x ∈ v e, x ≠ p := by
    intro e he
    have hcard := (hrows e (Finset.mem_filter.mp he).1).2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (v e).card by omega)
    by_cases h : a = p
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  choose! w hw using hW
  refine Finset.card_le_card_of_injOn w ?_ ?_
  · intro e he
    exact (hrows e (Finset.mem_filter.mp he).1).1 (hw e he).1
  · intro e he f hf hEq
    by_contra hne
    obtain ⟨heE, heP⟩ := Finset.mem_filter.mp he
    obtain ⟨hfE, hfP⟩ := Finset.mem_filter.mp hf
    have htwo : 1 < (v e ∩ v f).card := Finset.one_lt_card.mpr
      ⟨p, Finset.mem_inter.mpr ⟨heP, hfP⟩, w e,
        Finset.mem_inter.mpr ⟨(hw e he).1, hEq.symm ▸ (hw f hf).1⟩, (hw e he).2.symm⟩
    exact htwo.not_ge (hlinear e heE f hfE hne)

private theorem rows_meeting_le {α β : Type} [DecidableEq α]
    (E : Finset β) (v : β → Finset α) (B : Finset α) :
    (E.filter (fun e => ¬ Disjoint (v e) B)).card ≤
      ∑ p ∈ B, (E.filter (fun e => p ∈ v e)).card := by
  classical
  have hsub : (E.filter (fun e => ¬ Disjoint (v e) B)) ⊆
      B.biUnion (fun p => E.filter (fun e => p ∈ v e)) := by
    intro e he
    obtain ⟨heE, heB⟩ := Finset.mem_filter.mp he
    obtain ⟨p, hpV, hpB⟩ := Finset.not_disjoint_iff.mp heB
    exact Finset.mem_biUnion.mpr ⟨p, hpB, Finset.mem_filter.mpr ⟨heE, hpV⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Retain a dense family of rows whose endpoints have high degree among the
rows avoiding B. Those supporting rows need not be retained in the family. -/
theorem trim_to_high_degree {α β : Type} [DecidableEq α] (d C : ℕ) (hd : 0 < d)
    (P B : Finset α) (E : Finset β) (v : β → Finset α)
    (hN : (8 * d) ^ 2 * C + 1 ≤ P.card) (hB : B.card ^ 2 ≤ C * P.card)
    (hrows : ∀ e ∈ E, v e ⊆ P ∧ (v e).card = 4)
    (hlinear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (v e ∩ v f).card ≤ 1)
    (hDense : P.card ^ 2 ≤ d * E.card) :
    let A := E.filter (fun e => Disjoint (v e) B)
    ∃ G ⊆ A, P.card ^ 2 ≤ 2 * d * G.card ∧
      ∀ e ∈ G, ∀ p ∈ v e, P.card ≤ 8 * d * (A.filter (fun f => p ∈ v f)).card := by
  classical
  dsimp only
  let A := E.filter (fun e => Disjoint (v e) B)
  let Bad := E.filter (fun e => ¬ Disjoint (v e) B)
  let w (p : α) := (A.filter (fun f => p ∈ v f)).card
  let Low := P.filter (fun p => 8 * d * w p < P.card)
  let G := A.filter (fun e => Disjoint (v e) Low)
  let Loss := A.filter (fun e => ¬ Disjoint (v e) Low)
  have hNB : 8 * d * B.card ≤ P.card := by
    have hmul := Nat.mul_le_mul_left ((8 * d) ^ 2) hB
    have hn : (8 * d) ^ 2 * C ≤ P.card := by omega
    have hm := Nat.mul_le_mul_right P.card hn
    have hs : (8 * d * B.card) ^ 2 ≤ P.card ^ 2 := by
      rw [mul_pow]
      calc
        (8 * d) ^ 2 * B.card ^ 2 ≤ (8 * d) ^ 2 * (C * P.card) := hmul
        _ = ((8 * d) ^ 2 * C) * P.card := by rw [mul_assoc]
        _ ≤ P.card ^ 2 := by simpa [pow_two] using hm
    exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hs
  have hBad : Bad.card ≤ B.card * P.card := by
    refine (rows_meeting_le E v B).trans ?_
    calc
      ∑ p ∈ B, (E.filter (fun e => p ∈ v e)).card ≤ ∑ _p ∈ B, P.card :=
        Finset.sum_le_sum (fun p _ => incident_rows_le P E v hrows hlinear p)
      _ = B.card * P.card := by simp
  have hBadN : (8 * d) * Bad.card ≤ P.card ^ 2 := by
    calc
      (8 * d) * Bad.card ≤ (8 * d) * (B.card * P.card) := Nat.mul_le_mul_left _ hBad
      _ = (8 * d * B.card) * P.card := by simp only [Nat.mul_assoc]
      _ ≤ P.card ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right P.card hNB
  have hLoss : Loss.card ≤ ∑ p ∈ Low, w p := rows_meeting_le A v Low
  have hLow : Low.card ≤ P.card := Finset.card_filter_le _ _
  have hLossN : (8 * d) * Loss.card ≤ P.card ^ 2 := by
    calc
      (8 * d) * Loss.card ≤ (8 * d) * ∑ p ∈ Low, w p := Nat.mul_le_mul_left _ hLoss
      _ = ∑ p ∈ Low, (8 * d) * w p := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ Low, P.card := Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2.le)
      _ = Low.card * P.card := by simp
      _ ≤ P.card ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right P.card hLow
  have hE : A.card + Bad.card = E.card := Finset.card_filter_add_card_filter_not _
  have hA : G.card + Loss.card = A.card := Finset.card_filter_add_card_filter_not _
  refine ⟨G, Finset.filter_subset _ _, ?_, ?_⟩
  · rw [← hE, ← hA, Nat.mul_add, Nat.mul_add] at hDense
    simp only [Nat.mul_assoc] at hBadN hLossN ⊢
    omega
  · intro e he p hp
    obtain ⟨heA, heLow⟩ := Finset.mem_filter.mp he
    have heE := (Finset.mem_filter.mp heA).1
    have hpP := (hrows e heE).1 hp
    by_contra! hpLow
    exact Finset.disjoint_left.mp heLow hp (Finset.mem_filter.mpr ⟨hpP, hpLow⟩)

end Erdos101EightCenters

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H1_R1

open scoped Classical

/-- A dense family of linear four-element rows contains a dense four-partite
subfamily. This step uses no geometry or degree assumptions. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ,
    ∀ (α β : Type) [DecidableEq α] (P : Finset α) (G : Finset β) (v : β → Finset α),
      N ≤ P.card → (∀ e ∈ G, v e ⊆ P ∧ (v e).card = 4) →
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (v e ∩ v f).card ≤ 1) →
      P.card ^ 2 ≤ 2 * d * G.card →
      ∃ U : Fin 4 → Finset α, (∀ i, U i ⊆ P) ∧
        Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        ∃ F ⊆ G, P.card ^ 2 ≤ k * F.card ∧
          ∀ e ∈ F, ∀ i, ∃ p ∈ U i, p ∈ v e

/-- Choose two distinct centers per part after partitioning, with each
retained vertex already known to have high degree in the supporting family. -/
def H2 : Prop :=
  ∀ d k : ℕ, 0 < d → 0 < k → ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ,
    ∀ (α β : Type) [DecidableEq α] (P Q : Finset α) (A F : Finset β)
      (v : β → Finset α) (V : Fin 4 → Finset α),
      N ≤ P.card → Q ⊆ P → F ⊆ A →
      (∀ e ∈ A, v e ⊆ Q ∧ (v e).card = 4) →
      (∀ e ∈ A, ∀ f ∈ A, e ≠ f → (v e ∩ v f).card ≤ 1) →
      P.card ^ 2 ≤ k * F.card →
      (∀ e ∈ F, ∀ p ∈ v e, P.card ≤ 8 * d * (A.filter (fun f => p ∈ v f)).card) →
      (∀ i, V i ⊆ Q) → Pairwise (fun i j => Disjoint (V i) (V j)) →
      (∀ e ∈ F, ∀ i, ∃ p ∈ V i, p ∈ v e) →
      ∃ u : (Fin 4 × Bool) ↪ α, ∃ U : Fin 4 → Finset α,
        (∀ t, u t ∈ Q) ∧ (∀ i, U i ⊆ V i) ∧
        (∀ i, ∀ p ∈ U i, ∃ m : Bool → β, m false ≠ m true ∧
          ∀ j, m j ∈ A ∧ u (i, j) ≠ p ∧ u (i, j) ∈ v (m j) ∧ p ∈ v (m j)) ∧
        ∃ G ⊆ F, P.card ^ 2 ≤ K * G.card ∧
          ∀ e ∈ G, ∀ i, ∃ p ∈ U i, p ∈ v e

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1.H1 := by
  intro parts centers d C hd
  obtain ⟨k, hk, N₁, hParts⟩ := parts d hd
  obtain ⟨K, hK, N₂, hCenters⟩ := centers d k hd hk
  let N₀ := (8 * d) ^ 2 * C + 1
  refine ⟨K, hK, max N₀ (max N₁ N₂), ?_⟩
  intro α β _ P B E v hN _ hB hrows hlinear hDense
  let A := E.filter (fun e => Disjoint (v e) B)
  have hN₀ : N₀ ≤ P.card := (le_max_left _ _).trans hN
  have hN₁₂ : max N₁ N₂ ≤ P.card := (le_max_right _ _).trans hN
  obtain ⟨G, hGA, hGdense, hDegree⟩ :=
    Erdos101EightCenters.trim_to_high_degree d C hd P B E v hN₀ hB hrows hlinear hDense
  have hArows : ∀ e ∈ A, v e ⊆ P \ B ∧ (v e).card = 4 := by
    intro e he
    obtain ⟨heE, heB⟩ := Finset.mem_filter.mp he
    exact ⟨fun p hp => Finset.mem_sdiff.mpr ⟨(hrows e heE).1 hp,
      fun h => Finset.disjoint_left.mp heB hp h⟩, (hrows e heE).2⟩
  have hAlinear : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → (v e ∩ v f).card ≤ 1 :=
    fun e he f hf h => hlinear e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 h
  have hGrows : ∀ e ∈ G, v e ⊆ P ∧ (v e).card = 4 := fun e he =>
    ⟨(hArows e (hGA he)).1.trans Finset.sdiff_subset, (hArows e (hGA he)).2⟩
  obtain ⟨V₀, hv₀, hp₀, F, hFG, hFDense, hFParts⟩ :=
    hParts α β P G v ((le_max_left _ _).trans hN₁₂) hGrows
      (fun e he f hf => hAlinear e (hGA he) f (hGA hf)) hGdense
  let V (i : Fin 4) := V₀ i ∩ (P \ B)
  have hV (i : Fin 4) : V i ⊆ P \ B := Finset.inter_subset_right
  have hPair : Pairwise (fun i j => Disjoint (V i) (V j)) := fun i j hij =>
    (hp₀ hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hFA : F ⊆ A := hFG.trans hGA
  have hPart (e : β) (he : e ∈ F) (i : Fin 4) : ∃ p ∈ V i, p ∈ v e := by
    obtain ⟨p, hp, hpv⟩ := hFParts e he i
    exact ⟨p, Finset.mem_inter.mpr ⟨hp, (hArows e (hFA he)).1 hpv⟩, hpv⟩
  obtain ⟨u, U, hu, hU, hsupp, D, hDF, hDDense, hD⟩ :=
    hCenters α β P (P \ B) A F v V ((le_max_right _ _).trans hN₁₂) Finset.sdiff_subset hFA
      hArows hAlinear hFDense (fun e he p hp => hDegree e (hFG he) p hp) hV hPair hPart
  refine ⟨u, U, hu, fun i => (hU i).trans (hV i), ?_, ?_, D,
    hDF.trans (hFA.trans (Finset.filter_subset _ _)), hDDense, hD⟩
  · intro i j hij
    exact (hPair hij).mono (hU i) (hU j)
  · intro i p hp
    obtain ⟨m, hdiff, hm⟩ := hsupp i p hp
    refine ⟨m, hdiff, fun j => ?_⟩
    obtain ⟨hj, hne, hju, hjp⟩ := hm j
    obtain ⟨he, hB⟩ := Finset.mem_filter.mp hj
    exact ⟨he, hB, hne, hju, hjp⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R1_H1_R1

