import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3

/-!
# Heavy-pivot extraction, `c < 6` unconditional closure, and pivot-neighborhood split

We reduce `Erdos101.erdos_101.R3.H2.R3.H2.R3.H3` by proving unconditionally that:
1. For any `v ∈ T \ B`, the map `s ↦ s.erase v` embeds `Δ.filter (fun s => v ∈ s)` injectively
   into `(T \ B).powersetCard 2`, yielding `2 * (Δ.filter (fun s => v ∈ s)).card ≤ T.card ^ 2`.
2. Whenever `9 * T.card ^ 5 ≤ c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2` and
   `0 < T.card`, averaging produces a heavy pivot `v ∈ T \ B` with
   `3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card` (crediting note #253995).
3. Combining (1) and (2) gives `6 * T.card ^ 2 ≤ c * T.card ^ 2`, closing every `0 < c < 6`
   unconditionally (with `K = 0`, `N = 1`).
4. For `6 ≤ c`, we split by whether the heavy pivot `v` has at most `T.card / 2` four-rich
   neighbors in `T \ B` (`H1`) or strictly more than `T.card / 2` (`H2`).
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Every vertex `v ∈ U` lies in at most `U.card * (U.card - 1) / 2` triples of `Δ ⊆ U.powersetCard 3`,
hence `2 * (Δ.filter (fun s => v ∈ s)).card ≤ U.card ^ 2`. -/
lemma two_mul_deg_le_sq {U : Finset ℝ²} {Δ : Finset (Finset ℝ²)}
    (hΔ : Δ ⊆ U.powersetCard 3) (v : ℝ²) :
    2 * (Δ.filter (fun s => v ∈ s)).card ≤ U.card ^ 2 := by
  let F := Δ.filter (fun s => v ∈ s)
  have hinj : Set.InjOn (fun s : Finset ℝ² => s.erase v) (F : Set (Finset ℝ²)) := by
    intro s hs t ht heq
    have hvs : v ∈ s := (Finset.mem_filter.mp hs).2
    have hvt : v ∈ t := (Finset.mem_filter.mp ht).2
    dsimp only at heq
    rw [← Finset.insert_erase hvs, ← Finset.insert_erase hvt, heq]
  have hsub : F.image (fun s => s.erase v) ⊆ U.powersetCard 2 := by
    intro e he
    obtain ⟨s, hsF, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hsΔ, hvs⟩ := Finset.mem_filter.mp hsF
    obtain ⟨hsU, hscard⟩ := Finset.mem_powersetCard.mp (hΔ hsΔ)
    refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset v s).trans hsU, ?_⟩
    rw [Finset.card_erase_of_mem hvs, hscard]
  have hcard : F.card ≤ U.card.choose 2 := by
    calc
      F.card = (F.image (fun s => s.erase v)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U.powersetCard 2).card := Finset.card_le_card hsub
      _ = U.card.choose 2 := Finset.card_powersetCard 2 U
  have h2choose : 2 * U.card.choose 2 ≤ U.card ^ 2 := by
    rw [Nat.choose_two_right]
    have hle : 2 * (U.card * (U.card - 1) / 2) ≤ U.card * (U.card - 1) :=
      Nat.mul_div_le (U.card * (U.card - 1)) 2
    have hsub_le : U.card * (U.card - 1) ≤ U.card * U.card :=
      Nat.mul_le_mul_left U.card (Nat.sub_le U.card 1)
    have hsq : U.card * U.card = U.card ^ 2 := (sq U.card).symm
    omega
  dsimp only [F] at hcard
  omega

/-- Averaging extracts a heavy pivot `v ∈ V` with `3 * n ^ 2 ≤ c * d v` (crediting note #253995). -/
lemma heavy_pivot {α : Type*} (V : Finset α) (d : α → ℕ) (c n : ℕ)
    (hn : 0 < n) (hV : V.card ≤ n) (h : 9 * n ^ 5 ≤ c ^ 2 * ∑ v ∈ V, d v ^ 2) :
    ∃ v ∈ V, 3 * n ^ 2 ≤ c * d v := by
  by_contra hno
  push Not at hno
  have hsum : c ^ 2 * ∑ v ∈ V, d v ^ 2 ≤ V.card * (3 * n ^ 2 - 1) ^ 2 := by
    rw [Finset.mul_sum]
    calc
      ∑ v ∈ V, c ^ 2 * d v ^ 2 = ∑ v ∈ V, (c * d v) ^ 2 :=
        Finset.sum_congr rfl (fun v _ => by ring)
      _ ≤ ∑ _v ∈ V, (3 * n ^ 2 - 1) ^ 2 := Finset.sum_le_sum (fun v hv =>
          Nat.pow_le_pow_left (by have := hno v hv; omega) 2)
      _ = V.card * (3 * n ^ 2 - 1) ^ 2 := by simp
  have hlt : (3 * n ^ 2 - 1) ^ 2 < (3 * n ^ 2) ^ 2 := by
    have hpos : 1 ≤ 3 * n ^ 2 := by nlinarith
    exact Nat.pow_lt_pow_left (by omega) (by decide : 2 ≠ 0)
  have hle1 : V.card * (3 * n ^ 2 - 1) ^ 2 ≤ n * (3 * n ^ 2 - 1) ^ 2 :=
    Nat.mul_le_mul_right _ hV
  have hlt2 : n * (3 * n ^ 2 - 1) ^ 2 < n * (3 * n ^ 2) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left hlt hn
  have heq : n * (3 * n ^ 2) ^ 2 = 9 * n ^ 5 := by ring
  omega

/-- Branch 1: `6 ≤ c`, heavy pivot `v ∈ T \ B` with at most `T.card / 2` four-rich neighbors. -/
def H1 : Prop :=
  ∀ c C : ℕ, 6 ≤ c →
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
        c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5

/-- Branch 2: `6 ≤ c`, heavy pivot `v ∈ T \ B` with strictly more than `T.card / 2` four-rich
neighbors. -/
def H2 : Prop :=
  ∀ c C : ℕ, 6 ≤ c →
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
        T.card < 2 * ((T \ B).filter (fun p => p ≠ v ∧
          line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card →
        c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H3 := by
  intro h1 h2 c C hc
  by_cases hc6 : 6 ≤ c
  · obtain ⟨K1, N1, hN1⟩ := h1 c C hc6
    obtain ⟨K2, N2, hN2⟩ := h2 c C hc6
    refine ⟨max K1 K2, max 1 (max N1 N2), ?_⟩
    intro T B hNT hcol hBT hB2 hord W hW Δ
    by_contra! hge
    have hTpos : 0 < T.card := by omega
    have hUle : (T \ B).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
    obtain ⟨v, hvU, hvdeg⟩ :=
      heavy_pivot (T \ B) (fun u => (Δ.filter (fun s => u ∈ s)).card) c T.card hTpos hUle hge
    have hord1 : K1 * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
      lt_of_le_of_lt (Nat.mul_le_mul_right T.card (le_max_left K1 K2)) hord
    have hord2 : K2 * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
      lt_of_le_of_lt (Nat.mul_le_mul_right T.card (le_max_right K1 K2)) hord
    by_cases hnb : 2 * ((T \ B).filter (fun p => p ≠ v ∧
        line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ T.card
    · exact not_lt_of_ge hge
        (hN1 T B ((le_max_left N1 N2).trans ((le_max_right 1 _).trans hNT))
          hcol hBT hB2 hord1 W hW v hvU hvdeg hnb)
    · have hnb' : T.card < 2 * ((T \ B).filter (fun p => p ≠ v ∧
          line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card := by omega
      exact not_lt_of_ge hge
        (hN2 T B ((le_max_right N1 N2).trans ((le_max_right 1 _).trans hNT))
          hcol hBT hB2 hord2 W hW v hvU hvdeg hnb')
  · refine ⟨0, 1, ?_⟩
    intro T B hNT _ _ _ _ W _ Δ
    by_contra! hge
    have hTpos : 0 < T.card := by omega
    have hUle : (T \ B).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
    obtain ⟨v, _, hvdeg⟩ :=
      heavy_pivot (T \ B) (fun u => (Δ.filter (fun s => u ∈ s)).card) c T.card hTpos hUle hge
    have hdeg_cap : 2 * (Δ.filter (fun s => v ∈ s)).card ≤ T.card ^ 2 :=
      (two_mul_deg_le_sq (Finset.filter_subset _ _) v).trans (Nat.pow_le_pow_left hUle 2)
    have hT2pos : 0 < T.card ^ 2 := pow_pos hTpos 2
    have h6 : 6 * T.card ^ 2 ≤ c * T.card ^ 2 := by
      calc
        6 * T.card ^ 2 = 2 * (3 * T.card ^ 2) := by ring
        _ ≤ 2 * (c * (Δ.filter (fun s => v ∈ s)).card) := Nat.mul_le_mul_left 2 hvdeg
        _ = c * (2 * (Δ.filter (fun s => v ∈ s)).card) := by ring
        _ ≤ c * T.card ^ 2 := Nat.mul_le_mul_left c hdeg_cap
    have hc_ge6 : 6 ≤ c := Nat.le_of_mul_le_mul_right h6 hT2pos
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2
