import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1

open Filter

/-- Cyclic progression counting at the padded scale, including constant progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 5 ≤ 1 → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4 * 4 ^ j) → 4 ^ j ≤ j ^ 3 * A.card →
      A.card < ((A ×ˢ Finset.range (4 * 4 ^ j)).filter (fun p =>
        ∀ i < k, (p.1 + i * p.2) % (4 * 4 ^ j) ∈ A)).card

/-- A nonzero modular step confined to a quarter interval lifts in one of two orientations. -/
def H2 : Prop :=
  ∀ N k x d : ℕ, 0 < d → d < 4 * N →
    (∀ i < k, (x + i * d) % (4 * N) ∈ Finset.Icc 1 N) →
    ∃ a e : ℕ, 0 < e ∧ ∀ i < k, ∃ t < k, a + i * e = (x + t * d) % (4 * N)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1.H1 := by
  classical
  intro hcount hlift k hk hm
  filter_upwards [hcount k hk hm] with j hj
  intro S hS hsize
  let M := 4 * 4 ^ j
  have hr : S ⊆ Finset.range M := by
    intro x hx
    have hu := (Finset.mem_Icc.mp (hS hx)).2
    have hp : 0 < (4 : ℕ) ^ j := by positivity
    apply Finset.mem_range.mpr
    dsimp [M]
    omega
  let P := (S ×ˢ Finset.range M).filter (fun p =>
    ∀ i < k, (p.1 + i * p.2) % M ∈ S)
  have hc : S.card < P.card := hj S hr hsize
  have hex : ∃ p ∈ P, p.2 ≠ 0 := by
    by_contra! hz
    have sub : P ⊆ S ×ˢ ({0} : Finset ℕ) := by
      intro p hp
      have h := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_product.mpr ⟨h.1, Finset.mem_singleton.mpr (hz p hp)⟩
    have hle := Finset.card_le_card sub
    simp at hle
    omega
  obtain ⟨⟨x,d⟩, hp, hd⟩ := hex
  obtain ⟨hpair, hall⟩ := Finset.mem_filter.mp hp
  have hdlt := Finset.mem_range.mp (Finset.mem_product.mp hpair).2
  obtain ⟨a,e,he,h⟩ := hlift (4 ^ j) k x d (Nat.pos_of_ne_zero hd) hdlt
    (fun i hi => hS (hall i hi))
  exact ⟨a,e,he,fun i hi => by
    obtain ⟨t,ht,eq⟩ := h i hi
    rw [eq]
    exact hall t ht⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1
