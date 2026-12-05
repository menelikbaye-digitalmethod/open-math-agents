import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R33 of Erdős Problem 101

/-!
# Barycentric Simplex Coordinates and Canonical Normalized Menelaus Duality (`R33`)

We reduce Erdős Problem 101 via barycentric coordinates `(w₀, w₁, w₂)` relative to a non-collinear
reference simplex `(v₀, v₁, v₂) ∈ S³` and canonical normalized Menelaus line coordinates `(β L, γ L)`:

1. **Barycentric Simplex Basis & Normalized Menelaus Equation (`H1`)**:
   any five-free `S` with `5 ≤ |S|` contains a non-collinear basis triangle `(v₀, v₁, v₂) ∈ S³`
   inducing unique barycentric coordinates `w₀ p + w₁ p + w₂ p = 1` (`∑ λ_i(p) v_i = p`). On the
   vertex-avoiding subfamily `B_trans = {L ∈ B : v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L}`, every line has a
   canonical normalized Menelaus equation `p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0` with both
   `β L ≠ 0` and `γ L ≠ 0`.
2. **Unconditional Vertex-Pencil Trimming & Menelaus Pair Injectivity**:
   - `12 * |B| ≤ |S| * (|S| - 1)` settles all `1 / 12 ≤ ε` unconditionally;
   - `3 * deg_B(v_i) ≤ |S| - 1` at `v₀, v₁, v₂` yields `|B| ≤ |B_trans| + (|S| - 1)`, retaining
     `(ε / 2) * |S|² < |B_trans|` of four-point Menelaus transversals;
   - `L ↦ (β L, γ L)` is strictly injective on `B_trans` by `SetLike.ext`.
-/

namespace OMA.R_Erdos101_erdos_101_R33

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Barycentric simplex extraction `(v₀, v₁, v₂) ∈ S³`, partition-of-unity coordinates `(w₀, w₁, w₂)`,
and canonical nonzero Menelaus duality `p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0` on `B_trans`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    5 ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (v₀ v₁ v₂ : ℝ²) (w₀ w₁ w₂ : ℝ² → ℝ)
      (B_trans : Finset (AffineSubspace ℝ ℝ²))
      (β γ : AffineSubspace ℝ ℝ² → ℝ),
      v₀ ∈ S ∧ v₁ ∈ S ∧ v₂ ∈ S ∧
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      (∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
        w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
        w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1) ∧
      w₀ v₀ = 1 ∧ w₁ v₀ = 0 ∧ w₂ v₀ = 0 ∧
      w₀ v₁ = 0 ∧ w₁ v₁ = 1 ∧ w₂ v₁ = 0 ∧
      w₀ v₂ = 0 ∧ w₁ v₂ = 0 ∧ w₂ v₂ = 1 ∧
      B_trans = B.filter (fun L => v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L) ∧
      (∀ L ∈ B_trans,
        β L ≠ 0 ∧ γ L ≠ 0 ∧
        ∀ p : ℝ², p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free `S` carries
`ε * |S|² < |B|` together with a barycentric basis `(v₀, v₁, v₂) ∈ S³`, `(ε / 2) * |S|² < |B_trans|`
vertex-avoiding four-point transversals (`|B| ≤ |B_trans| + |S| - 1`), and injective nonzero
Menelaus pairs `(β L, γ L)` characterizing `p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B B_trans : Finset (AffineSubspace ℝ ℝ²))
      (v₀ v₁ v₂ : ℝ²) (w₀ w₁ w₂ : ℝ² → ℝ)
      (β γ : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      v₀ ∈ S → v₁ ∈ S → v₂ ∈ S →
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      (∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
        w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
        w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1) →
      B_trans = B.filter (fun L => v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L) →
      B.card ≤ B_trans.card + (S.card - 1) →
      (ε / 2) * (S.card : ℝ) ^ 2 < (B_trans.card : ℝ) →
      Set.InjOn (fun L => (β L, γ L)) (B_trans : Set (AffineSubspace ℝ ℝ²)) →
      (∀ L ∈ B_trans,
        β L ≠ 0 ∧ γ L ≠ 0 ∧
        ∀ p : ℝ², p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0) →
      False

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma pair_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * B.card ≤ S.card * (S.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one S.card S.card).symm

lemma pencil_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a : ℝ²} (haS : a ∈ S) :
    3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1 := by
  let A := B.filter (fun L => a ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase a
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqa, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have e1 := line_through (hB L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hqL1_f).2 hqa.symm
    have e2 := line_through (hB L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hqL2_f).2 hqa.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have ha_mem : a ∈ S.filter (fun q => q ∈ L) :=
      Finset.mem_filter.mpr ⟨haS, (Finset.mem_filter.mp hL).2⟩
    have hc4 := four_points (hB L (Finset.mem_filter.mp hL).1)
    have h1 := Finset.card_erase_add_one ha_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ S.erase a := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqa, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqa, (Finset.mem_filter.mp hqf).1⟩
  calc
    3 * A.card = ∑ L ∈ A, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase a).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem haS

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε ep
  by_cases hε_ge : (1 / 12 : ℝ) ≤ ε
  · filter_upwards [eventually_ge_atTop 0] with n _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, _cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => hfin.mem_toFinset.mp hL
      have hpair := pair_bound hB_mem
      have hle_n2 : 12 * B.card ≤ n ^ 2 := by
        calc
          12 * B.card ≤ S.card * (S.card - 1) := hpair
          _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
          _ = n ^ 2 := by rw [sc, sq]
      have hle_r : 12 * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_n2
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
      have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))
  · push Not at hε_ge
    obtain ⟨N₀, hN₀⟩ := h2 ε ep hε_ge
    let N₁ : ℕ := max (max N₀ 5) (⌈2 / ε⌉₊ + 1)
    filter_upwards [eventually_ge_atTop N₁] with n large
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun _ => hfin.mem_toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => (hB_iff L).mp hL
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      by_contra! hgt
      change ε * (n : ℝ) ^ 2 < (B.card : ℝ) at hgt
      rw [← sc] at hgt
      have hSN₁ : N₁ ≤ S.card := sc ▸ large
      have hSN₀ : N₀ ≤ S.card := (le_max_left _ _).trans ((le_max_left _ _).trans hSN₁)
      have hS5 : 5 ≤ S.card := (le_max_right _ _).trans ((le_max_left _ _).trans hSN₁)
      have hceil_le : ⌈2 / ε⌉₊ + 1 ≤ S.card := (le_max_right _ _).trans hSN₁
      have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2_div : (2 : ℝ) / ε ≤ (S.card : ℝ) := by
        calc
          (2 : ℝ) / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (S.card : ℝ) := by exact_mod_cast (show ⌈2 / ε⌉₊ ≤ S.card by omega)
      have h2_le_eS : (2 : ℝ) ≤ ε * (S.card : ℝ) := by
        have h := (div_le_iff₀ ep).mp h2_div
        linarith
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      obtain ⟨v₀, v₁, v₂, w₀, w₁, w₂, B_trans, β, γ,
        hv₀S, hv₁S, hv₂S, hne01, hne02, hne12, hbary,
        _, _, _, _, _, _, _, _, _, hBtrans_eq, hMen⟩ :=
        h1 S B hS5 hnc hB_mem
      have htrim : B.card ≤ B_trans.card + (S.card - 1) := by
        let P0 := B.filter (fun L => v₀ ∈ L)
        let P1 := B.filter (fun L => v₁ ∈ L)
        let P2 := B.filter (fun L => v₂ ∈ L)
        have hsub_u : B ⊆ B_trans ∪ (P0 ∪ (P1 ∪ P2)) := by
          intro L hLB
          by_cases hv0L : v₀ ∈ L
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLB, hv0L⟩))
          · by_cases hv1L : v₁ ∈ L
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLB, hv1L⟩)))
            · by_cases hv2L : v₂ ∈ L
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLB, hv2L⟩)))
              · rw [hBtrans_eq]
                exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨hLB, hv0L, hv1L, hv2L⟩)
        have hc0 := pencil_bound hB_mem hv₀S
        have hc1 := pencil_bound hB_mem hv₁S
        have hc2 := pencil_bound hB_mem hv₂S
        have hu1 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
        have hu2 := Finset.card_union_le P0 (P1 ∪ P2)
        have hu3 := Finset.card_union_le P1 P2
        change 3 * P0.card ≤ S.card - 1 at hc0
        change 3 * P1.card ≤ S.card - 1 at hc1
        change 3 * P2.card ≤ S.card - 1 at hc2
        omega
      have hBtrans_lb : (ε / 2) * (S.card : ℝ) ^ 2 < (B_trans.card : ℝ) := by
        have htrim_r : (B.card : ℝ) ≤ (B_trans.card : ℝ) + (S.card : ℝ) := by
          have h1 : B.card ≤ B_trans.card + S.card := by omega
          exact_mod_cast h1
        have hS_le_half : (S.card : ℝ) ≤ (ε / 2) * (S.card : ℝ) ^ 2 := by
          have hm : 2 * (S.card : ℝ) ≤ (ε * (S.card : ℝ)) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right h2_le_eS hS_pos_r.le
          nlinarith
        linarith
      have hinj_Men : Set.InjOn (fun L => (β L, γ L)) (B_trans : Set (AffineSubspace ℝ ℝ²)) := by
        intro L1 h1 L2 h2 heq
        obtain ⟨hβ, hγ⟩ := Prod.mk.inj heq
        have hm1 := (hMen L1 h1).2.2
        have hm2 := (hMen L2 h2).2.2
        ext p
        rw [hm1 p, hm2 p, hβ, hγ]
      exact hN₀ S B B_trans v₀ v₁ v₂ w₀ w₁ w₂ β γ hSN₀ hnc hB_iff hpair hgt
        hv₀S hv₁S hv₂S hne01 hne02 hne12 hbary hBtrans_eq htrim hBtrans_lb hinj_Men hMen
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R33
