import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1
import Mathlib

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ F : SimpleGraph (Fin 27) → ℕ, F = (fun G => (∑ v, ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),         2 ^ (5 * (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card)) + 7) *       ((∑ u ∈ univ.filter (fun u => G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),           2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 2) + 3) *       ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),           2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 3 *         ((univ.filter fun w => G.Adj v w ∧ G.Adj u w).card + 1)) + 1))) →
    ∀ G J : SimpleGraph (Fin 27), Nonempty (G ≃g J) → F G = F J

def H2 : Prop :=
  ∃ L : List (SimpleGraph (Fin 27) × ℕ), L.length = 7400 ∧ (L.map Prod.snd).IsChain (· < ·) ∧
    ∀ G k, (G, k) ∈ L → 612980466059765598507232049283861049399 ≤ k ∧ k < 170611882502129967814626849626558233702839 ∧
    (∑ v, ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),
        2 ^ (5 * (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card)) + 7) *
      ((∑ u ∈ univ.filter (fun u => G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 2) + 3) *
      ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => G.Adj v w ∧ G.Adj u w).card + 1)) + 1)) = k ∧
    G.CliqueFree 3 ∧ Gᶜ.CliqueFree 8 ∧ (∀ J : SimpleGraph (Fin 27), G ≤ J → J.CliqueFree 3 → J ≤ G) ∧
    ∀ B : Finset (Fin 27), B.card ≤ 7 → (∀ S : Finset (Fin 27), Gᶜ.IsNClique 7 S → ¬Disjoint S B) →
      (∀ x ∈ B, ∃ S : Finset (Fin 27), Gᶜ.IsNClique 7 S ∧ Disjoint S (B.erase x)) →
      ∃ W : Finset (Fin 27), W.card = 8 ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.Adj x y → x ∈ B ∧ y ∈ B

def H3 : Prop :=
  ∃ L : List (SimpleGraph (Fin 27) × ℕ), L.length = 7200 ∧ (L.map Prod.snd).IsChain (· < ·) ∧
    ∀ G k, (G, k) ∈ L → 170611882502129967814626849626558233702839 ≤ k ∧ k < 505357416476835620706855775200096301143735 ∧
    (∑ v, ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),
        2 ^ (5 * (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card)) + 7) *
      ((∑ u ∈ univ.filter (fun u => G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 2) + 3) *
      ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => G.Adj v w ∧ G.Adj u w).card + 1)) + 1)) = k ∧
    G.CliqueFree 3 ∧ Gᶜ.CliqueFree 8 ∧ (∀ J : SimpleGraph (Fin 27), G ≤ J → J.CliqueFree 3 → J ≤ G) ∧
    ∀ B : Finset (Fin 27), B.card ≤ 7 → (∀ S : Finset (Fin 27), Gᶜ.IsNClique 7 S → ¬Disjoint S B) →
      (∀ x ∈ B, ∃ S : Finset (Fin 27), Gᶜ.IsNClique 7 S ∧ Disjoint S (B.erase x)) →
      ∃ W : Finset (Fin 27), W.card = 8 ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.Adj x y → x ∈ B ∧ y ∈ B

def H4 : Prop :=
  ∃ L : List (SimpleGraph (Fin 27) × ℕ), L.length = 7198 ∧ (L.map Prod.snd).IsChain (· < ·) ∧
    ∀ G k, (G, k) ∈ L → 505357416476835620706855775200096301143735 ≤ k ∧ k < 810933551073326955973014993486195163307602877368 ∧
    (∑ v, ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),
        2 ^ (5 * (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card)) + 7) *
      ((∑ u ∈ univ.filter (fun u => G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 2) + 3) *
      ((∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => G.Adj v w ∧ G.Adj u w).card + 1)) + 1)) = k ∧
    G.CliqueFree 3 ∧ Gᶜ.CliqueFree 8 ∧ (∀ J : SimpleGraph (Fin 27), G ≤ J → J.CliqueFree 3 → J ≤ G) ∧
    ∀ B : Finset (Fin 27), B.card ≤ 7 → (∀ S : Finset (Fin 27), Gᶜ.IsNClique 7 S → ¬Disjoint S B) →
      (∀ x ∈ B, ∃ S : Finset (Fin 27), Gᶜ.IsNClique 7 S ∧ Disjoint S (B.erase x)) →
      ∃ W : Finset (Fin 27), W.card = 8 ∧ ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.Adj x y → x ∈ B ∧ y ∈ B

theorem cat2 {α : Type*} {P : α → ℕ → Prop} {n₁ n₂ a m b : ℕ}
    (h₁ : ∃ L : List (α × ℕ), L.length = n₁ ∧ (L.map Prod.snd).IsChain (· < ·) ∧
      ∀ G k, (G, k) ∈ L → a ≤ k ∧ k < m ∧ P G k)
    (h₂ : ∃ L : List (α × ℕ), L.length = n₂ ∧ (L.map Prod.snd).IsChain (· < ·) ∧
      ∀ G k, (G, k) ∈ L → m ≤ k ∧ k < b ∧ P G k) (am : a ≤ m) (mb : m ≤ b) :
    ∃ L : List (α × ℕ), L.length = n₁ + n₂ ∧ (L.map Prod.snd).IsChain (· < ·) ∧
      ∀ G k, (G, k) ∈ L → a ≤ k ∧ k < b ∧ P G k := by
  obtain ⟨L₁, l₁, c₁, p₁⟩ := h₁
  obtain ⟨L₂, l₂, c₂, p₂⟩ := h₂
  refine ⟨L₁ ++ L₂, by simp [l₁, l₂], ?_, ?_⟩
  · rw [List.map_append, List.isChain_append]
    refine ⟨c₁, c₂, ?_⟩
    intro x hx y hy
    obtain ⟨⟨G, k⟩, hk, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hx)
    obtain ⟨⟨J, j⟩, hj, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hy)
    exact lt_of_lt_of_le (p₁ G k hk).2.1 (p₂ J j hj).1
  · intro G k hk
    rcases List.mem_append.mp hk with h | h
    · obtain ⟨x, y, z⟩ := p₁ G k h; exact ⟨x, by omega, z⟩
    · obtain ⟨x, y, z⟩ := p₂ G k h; exact ⟨by omega, y, z⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold H2 at h2; unfold H3 at h3; unfold H4 at h4
  have g1 := cat2 h2 h3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 := cat2 g1 h4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  obtain ⟨L, hl, hc, hp⟩ := g2
  refine ⟨L.map Prod.fst, by simp [hl], ?_, ?_, ?_⟩
  · have hne : L.Pairwise (fun p q => p.2 ≠ q.2) := by
      have := List.IsChain.pairwise hc
      rw [List.pairwise_map] at this
      exact this.imp fun h => h.ne
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hne
    rintro ⟨G, k⟩ ⟨J, j⟩ hG hJ hkj ⟨φ⟩
    apply hkj
    have e1 := (hp G k hG).2.2.1
    have e2 := (hp J j hJ).2.2.1
    rw [← e1, ← e2]
    exact h1 _ rfl G J ⟨φ⟩
  · intro G hG
    obtain ⟨⟨G', k⟩, hk, rfl⟩ := List.mem_map.mp hG
    obtain ⟨_, _, _, t, f, m, _⟩ := hp G' k hk
    exact ⟨t, f, m⟩
  · intro G hG
    obtain ⟨⟨G', k⟩, hk, rfl⟩ := List.mem_map.mp hG
    exact (hp G' k hk).2.2.2.2.2.2

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1
