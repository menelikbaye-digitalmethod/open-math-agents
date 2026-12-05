import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  intro c C _hc hc6
  refine ⟨0, 5, ?_⟩
  intro T B hT _hnc _hlines hBT _hBcard _hK W _hW hTB Δ
  set S : Finset ℝ² := T \ B
  have hS_lt : S.card < T.card := by
    have hadd : S.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
    by_cases hB0 : B.card = 0
    · rw [hB0] at hTB
      omega
    · omega
  have hdeg : ∀ v ∈ S, 2 * (Δ.filter (fun s => v ∈ s)).card ≤ (S.card - 1) * (S.card - 2) := by
    intro v hv
    have hinj : Set.InjOn (fun s : Finset ℝ² => s.erase v)
        (Δ.filter (fun s => v ∈ s) : Set (Finset ℝ²)) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hv₁ : v ∈ s₁ := (Finset.mem_filter.mp hs₁).2
      have hv₂ : v ∈ s₂ := (Finset.mem_filter.mp hs₂).2
      dsimp only at hEq
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, hEq]
    have hmaps : Set.MapsTo (fun s : Finset ℝ² => s.erase v)
        (Δ.filter (fun s => v ∈ s) : Set (Finset ℝ²))
        ((S.erase v).powersetCard 2 : Set (Finset ℝ²)) := by
      intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hs ⊢
      rcases hs with ⟨hsΔ, hvs⟩
      have hsP : s ∈ S.powersetCard 3 := (Finset.mem_filter.mp hsΔ).1
      rcases Finset.mem_powersetCard.mp hsP with ⟨hsS, hs3⟩
      refine ⟨Finset.erase_subset_erase v hsS, ?_⟩
      rw [Finset.card_erase_of_mem hvs, hs3]
    have hcard : (Δ.filter (fun s => v ∈ s)).card ≤ ((S.erase v).powersetCard 2).card :=
      Finset.card_le_card_of_injOn (fun s => s.erase v) hmaps hinj
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv, Nat.choose_two_right] at hcard
    calc 2 * (Δ.filter (fun s => v ∈ s)).card
        ≤ 2 * ((S.card - 1) * (S.card - 1 - 1) / 2) := Nat.mul_le_mul_left 2 hcard
      _ ≤ (S.card - 1) * (S.card - 1 - 1) := Nat.mul_div_le _ 2
      _ = (S.card - 1) * (S.card - 2) := by rfl
  have hsum4 : 4 * ∑ v ∈ S, (Δ.filter (fun s => v ∈ s)).card ^ 2 ≤
      S.card * ((S.card - 1) * (S.card - 2)) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ S, 4 * (Δ.filter (fun s => v ∈ s)).card ^ 2
        ≤ ∑ _v ∈ S, ((S.card - 1) * (S.card - 2)) ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          have h2 := hdeg v hv
          have hsq : (2 * (Δ.filter (fun s => v ∈ s)).card) ^ 2 ≤
              ((S.card - 1) * (S.card - 2)) ^ 2 := Nat.pow_le_pow_left h2 2
          linarith
      _ = S.card * ((S.card - 1) * (S.card - 2)) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]
  have hc2 : c ^ 2 ≤ 36 := by nlinarith
  have hstep1 : c ^ 2 * ∑ v ∈ S, (Δ.filter (fun s => v ∈ s)).card ^ 2 ≤
      9 * (S.card * ((S.card - 1) * (S.card - 2)) ^ 2) := by
    calc c ^ 2 * ∑ v ∈ S, (Δ.filter (fun s => v ∈ s)).card ^ 2
        ≤ 36 * ∑ v ∈ S, (Δ.filter (fun s => v ∈ s)).card ^ 2 := Nat.mul_le_mul_right _ hc2
      _ = 9 * (4 * ∑ v ∈ S, (Δ.filter (fun s => v ∈ s)).card ^ 2) := by ring
      _ ≤ 9 * (S.card * ((S.card - 1) * (S.card - 2)) ^ 2) := Nat.mul_le_mul_left 9 hsum4
  have hprod : S.card * ((S.card - 1) * (S.card - 2)) ^ 2 < T.card ^ 5 := by
    have h1 : S.card - 1 ≤ T.card := by omega
    have h2 : S.card - 2 ≤ T.card := by omega
    have hmul : (S.card - 1) * (S.card - 2) ≤ T.card * T.card := Nat.mul_le_mul h1 h2
    have hsq : ((S.card - 1) * (S.card - 2)) ^ 2 ≤ (T.card * T.card) ^ 2 :=
      Nat.pow_le_pow_left hmul 2
    have hTpos : 0 < (T.card * T.card) ^ 2 := by positivity
    calc S.card * ((S.card - 1) * (S.card - 2)) ^ 2
        ≤ S.card * (T.card * T.card) ^ 2 := Nat.mul_le_mul_left _ hsq
      _ < T.card * (T.card * T.card) ^ 2 := Nat.mul_lt_mul_of_pos_right hS_lt hTpos
      _ = T.card ^ 5 := by ring
  omega
