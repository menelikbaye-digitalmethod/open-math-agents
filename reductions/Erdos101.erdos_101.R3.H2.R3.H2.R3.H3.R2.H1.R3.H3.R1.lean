import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3

/-!
# Heavy outside-anchor extraction and three-pencil apex structure

We reduce the small-neighborhood heavy-edge branch into three steps:
1. `H1`: Double counting anchor incidences between the linear apex set `A` and the
   disjoint anchor pool `B \ (W v ∪ W w)` extracts a heavy outside anchor `a` appearing
   in the 4-anchor witness of at least a square-root-size subset `S` of `A`.
2. `H2`: For any subset `S` of `T \ B` sharing an anchor `a ∈ B` with clean-edge witness
   disjointness on lines through `v` and `w`, the line pencils at `v` and `w` act
   injectively on `S`, while the anchor-line pencil at `a` is at most 2-to-1 on `S`
   under the no-five-collinear hypothesis.
3. `H3`: The narrowed open core carrying an outside anchor `a ∈ B \ (W v ∪ W w)` whose
   shared-anchor apex slice `S` satisfies the quadratic size bound and the three pencil
   bounds at `v`, `w`, and `a`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Double-counting anchor incidences extracts a heavy outside anchor `a ∈ B'` with
quadratic lower bound on its shared-anchor slice of `A`. -/
def H1 : Prop :=
  ∀ (A B' : Finset ℝ²) (W : ℝ² → Finset ℝ²) (c C n : ℕ),
    0 < n →
    (∀ u ∈ A, W u ⊆ B' ∧ (W u).card = 4) →
    B'.card ^ 2 ≤ C * n →
    12 * n ≤ c * A.card →
    ∃ a ∈ B', 2304 * n ≤ c ^ 2 * C * (A.filter (fun u => a ∈ W u)).card ^ 2

/-- Shared-anchor apex slice `S` maps injectively into the line pencils at `v` and `w` and
at most 2-to-1 into the anchor-line pencil at `a`. -/
def H2 : Prop :=
  ∀ (T B S : Finset ℝ²) (W : ℝ² → Finset ℝ²) (v w a : ℝ²),
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → S ⊆ T \ B → a ∈ B →
    (∀ u ∈ S, a ∈ W u ∧
      (∃ b ∈ B, b ≠ a ∧ u ∈ line[ℝ, a, b]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ line[ℝ, v, u] → q ∈ line[ℝ, v, u] →
        Disjoint (W p) (W q)) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ line[ℝ, w, u] → q ∈ line[ℝ, w, u] →
        Disjoint (W p) (W q))) →
    (S.image (fun u => line[ℝ, v, u])).card = S.card ∧
    (S.image (fun u => line[ℝ, w, u])).card = S.card ∧
    S.card ≤ 2 * (S.image (fun u => line[ℝ, a, u])).card

/-- Narrowed open core with a heavy outside anchor `a ∈ B \ (W v ∪ W w)` and three-pencil
size bounds on its shared-anchor apex slice `S`. -/
def H3 : Prop :=
  ∀ c C : ℕ, 25 ≤ c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        ∀ v ∈ T \ B, 3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card →
        2 * ((T \ B).filter (fun p => p ≠ v ∧
          line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ T.card →
        ∀ w ∈ T \ B, w ≠ v →
        line[ℝ, v, w] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
        (∀ a ∈ B, a ∉ line[ℝ, v, w]) →
        Disjoint (W v) (W w) →
        (W v ∪ W w).card = 8 →
        let A := (T \ B).filter (fun u => u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)
        12 * T.card ≤ c * A.card →
        ∀ a ∈ B \ (W v ∪ W w),
        let S := A.filter (fun u => a ∈ W u)
        2304 * T.card ≤ c ^ 2 * C * S.card ^ 2 →
        (S.image (fun u => line[ℝ, v, u])).card = S.card →
        (S.image (fun u => line[ℝ, w, u])).card = S.card →
        S.card ≤ 2 * (S.image (fun u => line[ℝ, a, u])).card →
        c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H3 := by
  intro h1 h2 h3 c C hc25
  obtain ⟨K, N, hN⟩ := h3 c C hc25
  refine ⟨K, max 1 N, ?_⟩
  intro T B hNT hcol hBT hB2 hord W hW Δ v hvU hvdeg hnb w hwU hwv hvw4 hvwB hvwDisj hW8 hA
  have hTpos : 0 < T.card := by omega
  have hNT' : N ≤ T.card := le_trans (le_max_right 1 N) hNT
  let A := (T \ B).filter (fun u => u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)
  let B' := B \ (W v ∪ W w)
  have hWsub : ∀ u ∈ A, W u ⊆ B' ∧ (W u).card = 4 := by
    intro u huA
    obtain ⟨huU, huv, huw, hsΔ⟩ := Finset.mem_filter.mp huA
    obtain ⟨hWcard, a₁, ha₁, b₁, hb₁, c₁, hc₁, d₁, hd₁, hWeq, _⟩ := hW u huU
    have hW_B : W u ⊆ B := by
      intro x hx
      rw [hWeq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hs_edges := (Finset.mem_filter.mp hsΔ).2.2
    have hv_disj : Disjoint (W v) (W u) :=
      (hs_edges v (by simp) u (by simp) huv.symm).2.2 v hvU u huU huv.symm
        (left_mem_affineSpan_pair ℝ v u) (right_mem_affineSpan_pair ℝ v u)
    have hw_disj : Disjoint (W w) (W u) :=
      (hs_edges w (by simp) u (by simp) huw.symm).2.2 w hwU u huU huw.symm
        (left_mem_affineSpan_pair ℝ w u) (right_mem_affineSpan_pair ℝ w u)
    refine ⟨?_, hWcard⟩
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hW_B hx, ?_⟩
    intro hxu
    rcases Finset.mem_union.mp hxu with hxv | hxw
    · exact Finset.disjoint_left.mp hv_disj hxv hx
    · exact Finset.disjoint_left.mp hw_disj hxw hx
  have hB'2 : B'.card ^ 2 ≤ C * T.card :=
    le_trans (Nat.pow_le_pow_left (Finset.card_le_card Finset.sdiff_subset) 2) hB2
  obtain ⟨a, haB', ha_lb⟩ := h1 A B' W c C T.card hTpos hWsub hB'2 hA
  let S := A.filter (fun u => a ∈ W u)
  have haB : a ∈ B := (Finset.mem_sdiff.mp haB').1
  have hSU : S ⊆ T \ B := (Finset.filter_subset _ A).trans (Finset.filter_subset _ (T \ B))
  have hSprop : ∀ u ∈ S, a ∈ W u ∧
      (∃ b ∈ B, b ≠ a ∧ u ∈ line[ℝ, a, b]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ line[ℝ, v, u] → q ∈ line[ℝ, v, u] →
        Disjoint (W p) (W q)) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ line[ℝ, w, u] → q ∈ line[ℝ, w, u] →
        Disjoint (W p) (W q)) := by
    intro u huS
    obtain ⟨huA, haWu⟩ := Finset.mem_filter.mp huS
    obtain ⟨huU, huv, huw, hsΔ⟩ := Finset.mem_filter.mp huA
    have hs_edges := (Finset.mem_filter.mp hsΔ).2.2
    refine ⟨haWu, ?_,
      (hs_edges v (by simp) u (by simp) huv.symm).2.2,
      (hs_edges w (by simp) u (by simp) huw.symm).2.2⟩
    obtain ⟨_, a₁, ha₁, b₁, hb₁, c₁, hc₁, d₁, hd₁, hWeq, hab, hcd, _, huab, hucd⟩ := hW u huU
    rw [hWeq] at haWu
    simp only [Finset.mem_insert, Finset.mem_singleton] at haWu
    rcases haWu with rfl | rfl | rfl | rfl
    · exact ⟨b₁, hb₁, hab.symm, huab⟩
    · exact ⟨a₁, ha₁, hab, by simpa [Set.pair_comm] using huab⟩
    · exact ⟨d₁, hd₁, hcd.symm, hucd⟩
    · exact ⟨c₁, hc₁, hcd, by simpa [Set.pair_comm] using hucd⟩
  obtain ⟨hSv, hSw, hSa⟩ := h2 T B S W v w a hcol hBT hSU haB hSprop
  exact hN T B hNT' hcol hBT hB2 hord W hW v hvU hvdeg hnb w hwU hwv hvw4 hvwB hvwDisj hW8 hA
    a haB' ha_lb hSv hSw hSa

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1
