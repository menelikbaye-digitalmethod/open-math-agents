import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2

-- Reduction Erdos101.erdos_101.R9.H2.R1.H2.R2.H2.R2 of step Erdos101.erdos_101.R9.H2.R1.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2

open scoped Classical

def H1 : Prop :=
  ∀ (V S L : Finset (Fin 3 → ℝ)),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    let bad := fun w => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∃ l, l ≠ 0 ∧ inc l a ∧ inc l b ∧ ∃ p ∈ V, inc l p ∧ inc w p
    S ⊆ V → S.card = 5 → (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    (∀ w ∈ L, ∀ z ∈ L, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    (∀ w ∈ L, w ≠ 0 ∧ (V.filter (inc w)).card = 4 ∧ bad w) →
    L.card ≤ 40 * V.card

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V : Finset (Fin 3 → ℝ),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    let four := fun w => w ≠ 0 ∧ (V.filter (inc w)).card = 4
    N ≤ V.card → (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    ∀ S ⊆ V, S.card = 5 → ∀ L : Finset (Fin 3 → ℝ),
      (∀ w ∈ L, ∀ z ∈ L, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
      (∀ w ∈ L, four w ∧ ∃ b ∈ V, ∃ c ∈ V, b ≠ c ∧ inc w b ∧ inc w c ∧
        ∀ a ∈ S, ∀ v ∈ ({b, c} : Finset (Fin 3 → ℝ)), a ≠ v ∧
          ∃ l, four l ∧ inc l a ∧ inc l v) →
      let bad := fun w => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        ∃ l, l ≠ 0 ∧ inc l a ∧ inc l b ∧ ∃ p ∈ V, inc l p ∧ inc w p
      (∀ w ∈ L, ¬ bad w) →
      (L.card : ℝ) < η * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H2 := by
  classical
  intro pencil generic η hη
  obtain ⟨M, hM⟩ := generic (η / 2) (half_pos hη)
  obtain ⟨K, hK⟩ := exists_nat_gt (80 / η)
  refine ⟨max M K, ?_⟩
  intro V _ _ hN hn hi hc S hs h5 L hu hw
  let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let bad := fun w => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
        ∃ l, l ≠ 0 ∧ inc l a ∧ inc l b ∧ ∃ p ∈ V, inc l p ∧ inc w p
  have he := pencil V S (L.filter bad) hs h5 hn hi hc
    (fun w h z k => hu w (Finset.mem_filter.mp h).1 z (Finset.mem_filter.mp k).1)
    (by
      intro w h
      obtain ⟨hm, hb⟩ := Finset.mem_filter.mp h
      exact ⟨(hw w hm).1.1, (hw w hm).1.2, hb⟩)
  have hg := hM V ((le_max_left M K).trans hN) hn hi hc S hs h5
    (L.filter fun w => ¬ bad w)
    (fun w h z k => hu w (Finset.mem_filter.mp h).1 z (Finset.mem_filter.mp k).1)
    (fun w h => hw w (Finset.mem_filter.mp h).1)
    (fun w h => (Finset.mem_filter.mp h).2)
  have hk : (K : ℝ) ≤ V.card := by exact_mod_cast (le_max_right M K).trans hN
  have hlarge := (div_lt_iff₀ hη).mp (hK.trans_le hk)
  have scale := mul_le_mul_of_nonneg_right hlarge.le (Nat.cast_nonneg V.card : (0 : ℝ) ≤ V.card)
  have he' : ((L.filter bad).card : ℝ) ≤ 40 * V.card := by exact_mod_cast he
  have total := Finset.card_filter_add_card_filter_not (s := L) bad
  have total' := congrArg (fun n : ℕ => (n : ℝ)) total
  push_cast at total'
  nlinarith only [total', he', hg, scale]

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2
