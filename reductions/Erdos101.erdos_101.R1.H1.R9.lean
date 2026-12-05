import OMAReductions.R_Erdos101_erdos_101_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H1.R9 of step Erdos101.erdos_101.R1.H1

/-!
# Sharp `1/3 ≤ τ` Steiner Star Cutoff and Marked `(2, 2)` Core Bipartition (`R1.H1.R9`)

Target `OMA.R_Erdos101_erdos_101_R1.H1` asks to prove that for every `τ > 0`, there exist `d, c > 0, N`
such that in any five-free `S ⊆ ℝ²` (`N ≤ |S|`) and `T ⊆ S` (`τ |S| ≤ |T|`) where each `p ∈ T` lies on
at least `τ |S|` four-point lines of `S`, some nonzero curve `F = 0` of degree `≤ d` captures at least
`c |S|` points of `T`.

We prove unconditionally:
1. **Sharp `1 / 3 ≤ τ` Steiner Star Cutoff (`d = 0, c = 1, N = 1`)**:
   by pencil disjointness `3 * deg_4(p) ≤ |S| - 1 < |S|`, no point of `S` can lie on `(1 / 3) |S|`
   four-point lines, settling all `1 / 3 ≤ τ` vacuously with `N = 1`.
2. **Marked-Line Incidence Bound & `(2, 2)` Core Bipartition (`H1`)**:
   for `0 < τ < 1 / 3`, double-counting `T`-incidences forces `(τ² / 4) |S|² ≤ |BT|` on the family `BT`
   of four-point lines meeting `T`. Applying `H1` extracts a `(2, 2)` chord-matched core `(SL, SR, B')`
   (`B' ⊆ BT`) at density `3 * τ² / 64` whose parts exhaust `S ∩ L` on every `L ∈ B'`.
3. **Heavy Marked Subcore `Tcore ⊆ T ∩ (SL ∪ SR)`**:
   since every `L ∈ B'` meets `T`, incidence pigeonhole extracts `Tcore ⊆ T ∩ (SL ∪ SR)` of size
   `≥ (3 * τ² / 128) |S|` with minimum `B'`-degree `≥ (3 * τ² / 128) |S|`, plus Bézout cubic bound `≤ 3`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R9

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators

/-- Quantitative `(2, 2)` bipartition and minimum-degree pruning (`3 * η / 16`) on any dense
four-uniform line hypergraph `(S, B)`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)) (η : ℝ),
    0 < η →
    (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4) →
    η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
    ∃ (SL SR : Finset ℝ²) (B' : Finset (AffineSubspace ℝ ℝ²)),
      SL ⊆ S ∧ SR ⊆ S ∧ Disjoint SL SR ∧ B' ⊆ B ∧
      (3 * η / 16) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2) ∧
      (∀ p ∈ SL ∪ SR,
        (3 * η / 16) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))

/-- Core: in the sub-Steiner regime `0 < τ < 1 / 3`, bounded-degree curve capture holds on the heavy
marked subcore `Tcore ⊆ SL ∪ SR` inside a minimum-degree `(2, 2)` chord-matched four-point-line core
`(SL, SR, B')` at density `3 * τ² / 64`. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S Tcore SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B →
      Tcore ⊆ SL ∪ SR →
      (3 * τ ^ 2 / 128) * (S.card : ℝ) ≤ (Tcore.card : ℝ) →
      (∀ p ∈ Tcore,
        (3 * τ ^ 2 / 128) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B'.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
      (3 * τ ^ 2 / 64) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      2 * B'.card ≤ SL.card * (SL.card - 1) →
      2 * B'.card ≤ SR.card * (SR.card - 1) →
      4 * B'.card ≤ SL.card * SR.card →
      (∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2 ∧
        (Tcore.filter (fun p => p ∈ L)).card ≤ 4) →
      (∀ p ∈ SL ∪ SR,
        (3 * τ ^ 2 / 64) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B'.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) P = 0)).card ≤ 3) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (S.card : ℝ) ≤ (Tcore.filter (fun p => eval (fun i => p i) F = 0)).card

lemma part_chord_packing {S X : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hX2 : ∀ L ∈ B', (X.filter (fun p => p ∈ L)).card = 2) :
    2 * B'.card ≤ X.card * (X.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (X.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L1 hL1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L2 hL2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard2 : ∀ L ∈ B', (pairsOf L).card = 2 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, hX2 L hL]
  have hsub : B'.biUnion pairsOf ⊆ X.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    2 * B'.card = ∑ L ∈ B', (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card hsub
    _ = X.card * X.card - X.card := X.offDiag_card
    _ = X.card * (X.card - 1) := (Nat.mul_sub_one X.card X.card).symm

lemma cross_pair_packing {S SL SR : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hLR : Disjoint SL SR)
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h22 : ∀ L ∈ B',
      (SL.filter (fun p => p ∈ L)).card = 2 ∧
      (SR.filter (fun p => p ∈ L)).card = 2) :
    4 * B'.card ≤ SL.card * SR.card := by
  let crossOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (SL.filter (fun p => p ∈ L)) ×ˢ (SR.filter (fun q => q ∈ L))
  have hdisj : (B' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint crossOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hLR (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L1 hL1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := OMA.R_Erdos101_erdos_101_R1.line_through (hB' L2 hL2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard4 : ∀ L ∈ B', (crossOf L).card = 4 := by
    intro L hL; dsimp [crossOf]; rw [Finset.card_product, (h22 L hL).1, (h22 L hL).2]
  have hsub : B'.biUnion crossOf ⊆ SL ×ˢ SR := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  calc
    4 * B'.card = ∑ L ∈ B', (crossOf L).card := by
      rw [Finset.sum_congr rfl hcard4, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B'.biUnion crossOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (SL ×ˢ SR).card := Finset.card_le_card hsub
    _ = SL.card * SR.card := Finset.card_product SL SR

lemma cubic_line_bound_on_sub {S : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hB' : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 3) :
    (B'.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) P = 0)).card ≤ 3 := by
  let S0 := S.filter (fun p => eval (fun i => p i) P = 0)
  have hS0_sub : S0 ⊆ S := Finset.filter_subset _ S
  have hfin0 := OMA.R_Erdos101_erdos_101_R1.four_lines_finite S0
  have hsub : B'.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) P = 0) ⊆ hfin0.toFinset := by
    intro L hL
    obtain ⟨hLB', hvan⟩ := Finset.mem_filter.mp hL
    refine hfin0.mem_toFinset.mpr ?_
    exact OMA.R_Erdos101_erdos_101_R1.mem_after_restriction hS0_sub (hB' L hLB')
      (fun p hpS hpL => Finset.mem_filter.mpr ⟨hpS, hvan p hpS hpL⟩)
  have hcubic := OMA.R_Erdos101_erdos_101_R1.four_lines_on_cubic S0 P hP hd
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  rw [Set.ncard_eq_toFinset_card _ hfin0] at hcubic
  exact (Finset.card_le_card hsub).trans (hcubic.trans hd)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro h1 h2 τ hτ_pos
  by_cases hτ_ge : (1 / 3 : ℝ) ≤ τ
  · refine ⟨0, 1, zero_lt_one, 1, fun S T hS1 hTS _hnc hTcard hstars => ?_⟩
    exfalso
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := (mul_pos hτ_pos hS_pos).trans_le hTcard
    obtain ⟨p, hpT⟩ := Finset.card_pos.mp (by exact_mod_cast hT_pos : 0 < T.card)
    obtain ⟨A, hAcard, hA⟩ := hstars p hpT
    have hp_all : A.filter (fun L => p ∈ L) = A :=
      Finset.filter_eq_self.mpr fun L hL => (hA L hL).1
    have hpenc := OMA.R_Erdos101_erdos_101_R1.pencil_bound (fun L hL => (hA L hL).2) (hTS hpT)
    rw [hp_all] at hpenc
    have h3lt : 3 * A.card < S.card :=
      hpenc.trans_lt (Nat.sub_lt hS1 (by decide))
    have h3lt_r : 3 * (A.card : ℝ) < (S.card : ℝ) := by exact_mod_cast h3lt
    nlinarith
  · push Not at hτ_ge
    obtain ⟨d, c, hc_pos, N₀, hN₀⟩ := h2 τ hτ_pos hτ_ge
    refine ⟨d, c, hc_pos, max 1 N₀, fun S T hSN hTS hnc hTcard hstars => ?_⟩
    have hS1 : 1 ≤ S.card := (le_max_left 1 N₀).trans hSN
    have hSN₀ : N₀ ≤ S.card := (le_max_right 1 N₀).trans hSN
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS1
    let hfin := OMA.R_Erdos101_erdos_101_R1.four_lines_finite S
    let B := hfin.toFinset
    have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun _ => hfin.mem_toFinset
    have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => (hB_iff L).mp hL
    have hpair : 12 * B.card ≤ S.card * (S.card - 1) :=
      OMA.R_Erdos101_erdos_101_R1.pair_bound hB_mem
    let BT := B.filter (fun L => (T.filter (fun p => p ∈ L)).Nonempty)
    have hBT_sub : BT ⊆ B := Finset.filter_subset _ B
    have hBT_mem : ∀ L ∈ BT, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hB_mem L (hBT_sub hL)
    have hBT_4 : ∀ L ∈ BT, (S.filter (fun p => p ∈ L)).card = 4 :=
      fun L hL => OMA.R_Erdos101_erdos_101_R1.four_points (hBT_mem L hL)
    have hT_deg_BT : ∀ p ∈ T, τ * (S.card : ℝ) ≤ ((BT.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hpT
      obtain ⟨A, hAcard, hA⟩ := hstars p hpT
      have hsub : A ⊆ BT.filter (fun L => p ∈ L) := by
        intro L hL
        obtain ⟨hpL, hL4⟩ := hA L hL
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hB_iff L).mpr hL4, ?_⟩, hpL⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hpT, hpL⟩⟩
      exact hAcard.trans (by exact_mod_cast Finset.card_le_card hsub)
    have hBT_dense : (τ ^ 2 / 4) * (S.card : ℝ) ^ 2 ≤ (BT.card : ℝ) := by
      have hbip : (∑ L ∈ BT, (T.filter (fun p => p ∈ L)).card) =
          ∑ p ∈ T, (BT.filter (fun L => p ∈ L)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
      have h_ub : (∑ L ∈ BT, (T.filter (fun p => p ∈ L)).card) ≤ 4 * BT.card := by
        calc
          ∑ L ∈ BT, (T.filter (fun p => p ∈ L)).card
              ≤ ∑ L ∈ BT, (S.filter (fun p => p ∈ L)).card :=
                Finset.sum_le_sum fun L _ =>
                  Finset.card_le_card (Finset.filter_subset_filter _ hTS)
          _ = ∑ _L ∈ BT, 4 := Finset.sum_congr rfl hBT_4
          _ = 4 * BT.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h_ub_r : (∑ p ∈ T, ((BT.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * (BT.card : ℝ) := by
        have : ((∑ p ∈ T, (BT.filter (fun L => p ∈ L)).card : ℕ) : ℝ) ≤ 4 * (BT.card : ℝ) := by
          rw [← hbip]; exact_mod_cast h_ub
        simpa using this
      have h_lb_r : τ ^ 2 * (S.card : ℝ) ^ 2 ≤
          ∑ p ∈ T, ((BT.filter (fun L => p ∈ L)).card : ℝ) := by
        calc
          τ ^ 2 * (S.card : ℝ) ^ 2
              = (τ * (S.card : ℝ)) * (τ * (S.card : ℝ)) := by ring
          _ ≤ (T.card : ℝ) * (τ * (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hTcard (by positivity)
          _ = ∑ _p ∈ T, (τ * (S.card : ℝ)) := by simp
          _ ≤ ∑ p ∈ T, ((BT.filter (fun L => p ∈ L)).card : ℝ) :=
              Finset.sum_le_sum hT_deg_BT
      linarith
    have hη_pos : 0 < τ ^ 2 / 4 := by positivity
    obtain ⟨SL, SR, B', hSLS, hSRS, hLR, hB'BT, hB'card0, hB'22, hB'deg0⟩ :=
      h1 S BT (τ ^ 2 / 4) hη_pos hBT_4 hBT_dense
    have h64_eq : 3 * (τ ^ 2 / 4) / 16 = 3 * τ ^ 2 / 64 := by ring
    have hB'card : (3 * τ ^ 2 / 64) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by
      rwa [h64_eq] at hB'card0
    have hB'deg : ∀ p ∈ SL ∪ SR,
        (3 * τ ^ 2 / 64) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp; have h := hB'deg0 p hp; rwa [h64_eq] at h
    have hB'B : B' ⊆ B := hB'BT.trans hBT_sub
    have hB'_mem : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hB_mem L (hB'B hL)
    have hB'_exhaust : ∀ L ∈ B', S.filter (fun p => p ∈ L) ⊆ SL ∪ SR := by
      intro L hL
      have hsub_u : (SL ∪ SR).filter (fun p => p ∈ L) ⊆ S.filter (fun p => p ∈ L) :=
        Finset.filter_subset_filter _ (Finset.union_subset hSLS hSRS)
      have hdisj_f : Disjoint (SL.filter (fun p => p ∈ L)) (SR.filter (fun p => p ∈ L)) :=
        Disjoint.mono (Finset.filter_subset _ SL) (Finset.filter_subset _ SR) hLR
      have hu_eq : (SL ∪ SR).filter (fun p => p ∈ L) =
          SL.filter (fun p => p ∈ L) ∪ SR.filter (fun p => p ∈ L) := Finset.filter_union _ _ _
      have hcard_u : ((SL ∪ SR).filter (fun p => p ∈ L)).card = 4 := by
        rw [hu_eq, Finset.card_union_of_disjoint hdisj_f, (hB'22 L hL).1, (hB'22 L hL).2]
      have hcard_S : (S.filter (fun p => p ∈ L)).card = 4 :=
        OMA.R_Erdos101_erdos_101_R1.four_points (hB'_mem L hL)
      have heq_f : (SL ∪ SR).filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) :=
        Finset.eq_of_subset_of_card_le hsub_u (by omega)
      intro p hp
      rw [← heq_f] at hp
      exact (Finset.mem_filter.mp hp).1
    let Tcore := T.filter (fun p =>
      (3 * τ ^ 2 / 128) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ))
    have hTcore_T : Tcore ⊆ T := Finset.filter_subset _ T
    have hTcore_LR : Tcore ⊆ SL ∪ SR := by
      intro p hp
      obtain ⟨hpT, hdeg_p⟩ := Finset.mem_filter.mp hp
      have hpos_p : (0 : ℝ) < ((B'.filter (fun L => p ∈ L)).card : ℝ) :=
        (mul_pos (by positivity) hS_pos).trans_le hdeg_p
      obtain ⟨L, hLf⟩ := Finset.card_pos.mp (by exact_mod_cast hpos_p : 0 < (B'.filter _).card)
      obtain ⟨hLB', hpL⟩ := Finset.mem_filter.mp hLf
      exact hB'_exhaust L hLB' (Finset.mem_filter.mpr ⟨hTS hpT, hpL⟩)
    have hTcore_card : (3 * τ ^ 2 / 128) * (S.card : ℝ) ≤ (Tcore.card : ℝ) := by
      have hbip' : (∑ L ∈ B', (T.filter (fun p => p ∈ L)).card) =
          ∑ p ∈ T, (B'.filter (fun L => p ∈ L)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
      have hB'_le_sum : B'.card ≤ ∑ p ∈ T, (B'.filter (fun L => p ∈ L)).card := by
        rw [← hbip']
        calc
          B'.card = ∑ _L ∈ B', 1 := by simp
          _ ≤ ∑ L ∈ B', (T.filter (fun p => p ∈ L)).card := by
            refine Finset.sum_le_sum fun L hL => ?_
            exact Finset.card_pos.mpr (Finset.mem_filter.mp (hB'BT hL)).2
      let w : ℝ² → ℝ := fun p => ((B'.filter (fun L => p ∈ L)).card : ℝ)
      let Tlight := T.filter (fun p => ¬ ((3 * τ ^ 2 / 128) * (S.card : ℝ) ≤ w p))
      have hsplit_T : (∑ p ∈ T, w p) = (∑ p ∈ Tcore, w p) + (∑ p ∈ Tlight, w p) :=
        (Finset.sum_filter_add_sum_filter_not T
          (fun p => (3 * τ ^ 2 / 128) * (S.card : ℝ) ≤ w p) w).symm
      have h_core_ub : (∑ p ∈ Tcore, w p) ≤ (Tcore.card : ℝ) * (S.card : ℝ) := by
        have hterm : ∀ p ∈ Tcore, w p ≤ (S.card : ℝ) := by
          intro p hp
          have hpS : p ∈ S := hTS (hTcore_T hp)
          have hpenc := OMA.R_Erdos101_erdos_101_R1.pencil_bound hB'_mem hpS
          have hle : (B'.filter (fun L => p ∈ L)).card ≤ S.card := by omega
          dsimp [w]
          exact_mod_cast hle
        calc
          ∑ p ∈ Tcore, w p ≤ ∑ _p ∈ Tcore, (S.card : ℝ) := Finset.sum_le_sum hterm
          _ = (Tcore.card : ℝ) * (S.card : ℝ) := by simp
      have h_light_ub : (∑ p ∈ Tlight, w p) ≤ (3 * τ ^ 2 / 128) * (S.card : ℝ) ^ 2 := by
        have hterm : ∀ p ∈ Tlight, w p ≤ (3 * τ ^ 2 / 128) * (S.card : ℝ) := by
          intro p hp
          exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2)
        have hTl_le : (Tlight.card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ T).trans hTS)
        calc
          ∑ p ∈ Tlight, w p
              ≤ ∑ _p ∈ Tlight, ((3 * τ ^ 2 / 128) * (S.card : ℝ)) := Finset.sum_le_sum hterm
          _ = (Tlight.card : ℝ) * ((3 * τ ^ 2 / 128) * (S.card : ℝ)) := by simp
          _ ≤ (S.card : ℝ) * ((3 * τ ^ 2 / 128) * (S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hTl_le (by positivity)
          _ = (3 * τ ^ 2 / 128) * (S.card : ℝ) ^ 2 := by ring
      have hB'_le_r : (B'.card : ℝ) ≤ ∑ p ∈ T, w p := by
        have : (B'.card : ℝ) ≤ ((∑ p ∈ T, (B'.filter (fun L => p ∈ L)).card : ℕ) : ℝ) := by
          exact_mod_cast hB'_le_sum
        simpa [w] using this
      have hmul : ((3 * τ ^ 2 / 128) * (S.card : ℝ)) * (S.card : ℝ) ≤
          (Tcore.card : ℝ) * (S.card : ℝ) := by nlinarith
      exact le_of_mul_le_mul_right hmul hS_pos
    have hTcore_deg : ∀ p ∈ Tcore,
        (3 * τ ^ 2 / 128) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B'.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
      intro p hp
      obtain ⟨hpT, hdeg⟩ := Finset.mem_filter.mp hp
      exact ⟨hdeg, OMA.R_Erdos101_erdos_101_R1.pencil_bound hB'_mem (hTS hpT)⟩
    have hL_chord : 2 * B'.card ≤ SL.card * (SL.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).1)
    have hR_chord : 2 * B'.card ≤ SR.card * (SR.card - 1) :=
      part_chord_packing hB'_mem (fun L hL => (hB'22 L hL).2)
    have hcross : 4 * B'.card ≤ SL.card * SR.card :=
      cross_pair_packing hLR hB'_mem hB'22
    have hB'22_full : ∀ L ∈ B',
        (SL.filter (fun p => p ∈ L)).card = 2 ∧
        (SR.filter (fun p => p ∈ L)).card = 2 ∧
        (Tcore.filter (fun p => p ∈ L)).card ≤ 4 := by
      intro L hL
      refine ⟨(hB'22 L hL).1, (hB'22 L hL).2, ?_⟩
      calc
        (Tcore.filter (fun p => p ∈ L)).card
            ≤ (S.filter (fun p => p ∈ L)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (hTcore_T.trans hTS))
        _ = 4 := OMA.R_Erdos101_erdos_101_R1.four_points (hB'_mem L hL)
    have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B'.filter (fun L => ∀ p ∈ S, p ∈ L → eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP hdP => cubic_line_bound_on_sub hB'_mem hP hdP
    obtain ⟨F, hF, hFd, hFcap⟩ := hN₀ S Tcore SL SR B B' hSN₀ hnc hB_iff hpair
      hSLS hSRS hLR hB'B hTcore_LR hTcore_card hTcore_deg hB'card
      hL_chord hR_chord hcross hB'22_full hB'deg hbezout
    refine ⟨F, hF, hFd, hFcap.trans ?_⟩
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTcore_T)

end OMA.R_Erdos101_erdos_101_R1_H1_R9
