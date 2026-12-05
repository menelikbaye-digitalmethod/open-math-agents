import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2
open Finset

open EuclideanGeometry
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2.H1 := by
  intro S Q hQ
  let good (q : ℝ² × ℝ² × ℝ² × ℝ²) (U : Finset ℝ²) : Prop :=
    q.1 ∈ U ∧ q.2.2.2 ∈ U ∧ q.2.1 ∉ U ∧ q.2.2.1 ∉ U
  have hcnt : ∀ q ∈ Q, 2 ^ S.card ≤ 16 * (S.powerset.filter (good q)).card := fun q hq => by
    obtain ⟨ha, hb, hc, hd, nab, nac, nad, nbc, nbd, ncd⟩ := hQ q hq
    let F : Finset ℝ² := {q.1, q.2.1, q.2.2.1, q.2.2.2}
    have hFS : F ⊆ S := by
      intro x hx; simp only [F, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hF4 : F.card = 4 :=
      OMA.R_Erdos101_erdos_101_R12_H2_R2.quad_support_card nab nac nad nbc nbd ncd
    have hle : ((S \ F).powerset).card ≤ (S.powerset.filter (good q)).card := by
      refine card_le_card_of_injOn (fun W => W ∪ {q.1, q.2.2.2}) (fun W hW => ?_) (fun W1 h1 W2 h2 he => ?_)
      · have hWS := mem_powerset.mp hW
        have hdis : ∀ x ∈ W, x ∉ F := fun x hx => (mem_sdiff.mp (hWS hx)).2
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
          (hWS.trans sdiff_subset) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)),
          by simp, by simp, ?_, ?_⟩
        · simp only [mem_union, mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hdis _ h (by simp [F]), nab.symm, nbd⟩
        · simp only [mem_union, mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hdis _ h (by simp [F]), nac.symm, ncd⟩
      · have hW1 := mem_powerset.mp h1
        have hW2 := mem_powerset.mp h2
        have key : ∀ W, W ⊆ S \ F → (W ∪ {q.1, q.2.2.2}) \ F = W := fun W hW => by
          ext x; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
          exact ⟨fun ⟨hx, hnot⟩ => hx.elim id (fun h => absurd (by rcases h with rfl | rfl <;> simp [F]) hnot),
            fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hW hx)).2⟩⟩
        dsimp only at he; rw [← key W1 hW1, ← key W2 hW2, he]
    rw [card_powerset, card_sdiff_of_subset hFS, hF4] at hle
    have h4S : 4 ≤ S.card := hF4 ▸ card_le_card hFS
    calc 2 ^ S.card = 16 * 2 ^ (S.card - 4) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left 16 hle
  have hcmp : ∑ _U ∈ S.powerset, Q.card ≤ ∑ U ∈ S.powerset, 16 * (Q.filter (good · U)).card := by
    rw [sum_const, card_powerset, smul_eq_mul, ← mul_sum]
    have hsw : ∑ U ∈ S.powerset, (Q.filter (good · U)).card =
        ∑ q ∈ Q, (S.powerset.filter (good q)).card := by
      simp only [card_filter]; exact sum_comm
    rw [hsw, mul_sum, mul_comm (2 ^ S.card), ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hcnt
  obtain ⟨U, hU, hUc⟩ := exists_le_of_sum_le (powerset_nonempty S) hcmp
  have hUS := mem_powerset.mp hU
  refine ⟨U, S \ U, Q.filter (good · U), hUS, sdiff_subset, filter_subset _ _,
    disjoint_sdiff, union_sdiff_of_subset hUS, hUc, fun q hq => ?_⟩
  obtain ⟨hqQ, h1, h2, h3, h4⟩ := mem_filter.mp hq
  obtain ⟨_, hb, hc, -⟩ := hQ q hqQ
  exact ⟨h1, h2, mem_sdiff.mpr ⟨hb, h3⟩, mem_sdiff.mpr ⟨hc, h4⟩⟩
