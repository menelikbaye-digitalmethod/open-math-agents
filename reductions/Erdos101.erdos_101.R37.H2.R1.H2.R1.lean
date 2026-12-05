import OMAReductions.R_Erdos101_erdos_101_R37_H2_R1
import Mathlib

/-!
# Bilateral `(2, 2)` Cross-Pair Codegree Double-Counting & Rich-Pair Extraction (`R37.H2.R1.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R37_H2_R1.H2` (hereditary/deletion-robust five-free configurations
equipped with a minimum-degree `(2, 2)` sub-hypergraph `(SL, SR, B')`) by proving unconditionally:

1. **Exact `(2, 2)` incidence sum (`sum_deg_SL_eq_two_mul`)**:
   because every line `L ∈ B'` meets `SL` in `2` points, `∑ p ∈ SL, deg_{B'}(p) = 2 * |B'|`.
2. **Exact cross-neighbor doubling (`card_SR_neighbors_eq_two_mul_deg`)**:
   each `L ∈ B'` through `p ∈ SL` hits `2` points of `SR`, and since `SL` and `SR` are disjoint and
   two distinct points determine a unique line (`line_through`), distinct lines `L1 ≠ L2 ∈ B'`
   through `p ∈ SL` hit disjoint pairs of `SR`. Hence `N_SR(p) := {q ∈ SR | ∃ L ∈ B', p ∈ L ∧ q ∈ L}`
   has exact cardinality `2 * deg_{B'}(p)`.
3. **Exact `SR`-codegree double-counting (`sum_codeg_SR_eq`)**:
   summing common `SL`-neighbor counts `codeg(q1, q2)` over `(q1, q2) ∈ SR.offDiag` equals
   `∑ p ∈ SL, (2 * deg_{B'}(p)) * (2 * deg_{B'}(p) - 1)`. Putting `c := 3 * (Θ - δ) / 16`, once
   `|S| ≥ 2 / c`, this total codegree sum is at least `4 * c ^ 2 * |S| ^ 3`.

This splits `R37.H2.R1.H2` cleanly into:
- `H1`: finite weighted averaging extraction of `(α / 2) * n ^ 2` pairs of weight `≥ (α / 2) * n`
  from total weight `≥ α * n ^ 3`;
- `H2`: absence of `2 * c ^ 2 * |S| ^ 2` rich ordered pairs `(q1, q2) ∈ SR.offDiag` each sharing
  `2 * c ^ 2 * |S|` common `SL`-neighbors via `B'`.
-/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R1_H2_R1

open EuclideanGeometry Finset
open OMA.R_Erdos101_erdos_101_R37_H2_R1 (line_through)
open scoped BigOperators Classical

/-- Finite weighted averaging extraction: if `|S| ≤ n^2`, every `x ∈ S` has weight `w x ≤ n`,
and `∑ x ∈ S, w x ≥ α * n^3`, then at least `(α / 2) * n^2` elements satisfy `w x ≥ (α / 2) * n`. -/
def H1 : Prop :=
  ∀ (α : ℝ) (n : ℕ) (S : Finset (ℝ² × ℝ²)) (w : ℝ² × ℝ² → ℕ),
    0 < α → 0 < n →
    (S.card : ℝ) ≤ (n : ℝ) ^ 2 →
    (∀ x ∈ S, w x ≤ n) →
    α * (n : ℝ) ^ 3 ≤ ∑ x ∈ S, (w x : ℝ) →
    (α / 2) * (n : ℝ) ^ 2 ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ)

/-- Rich-pair `(2, 2)` robust core in `0 < Θ ≤ 1 / 12`: no large robust five-free configuration
with `(2, 2)` sub-hypergraph `(SL, SR, B')` at density `c = 3 * (Θ - δ) / 16` can admit
`2 * c ^ 2 * |S| ^ 2` ordered pairs `(q1, q2) ∈ SR.offDiag` each sharing `2 * c ^ 2 * |S|` common
`SL`-neighbors via lines of `B'`. -/
def H2 : Prop :=
  ∀ Θ : ℝ, 0 < Θ → Θ ≤ 1 / 12 → ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ Θ ∧ ∀ M : ℕ, ∃ N : ℕ,
    ∀ (S SL SR : Finset ℝ²) (B B' : Finset (AffineSubspace ℝ ℝ²)),
      let c := 3 * (Θ - δ) / 16
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ C : Finset ℝ², C ⊆ S → M ≤ C.card →
        ((B.filter (fun L => ∀ p ∈ S, p ∈ L → p ∈ C)).card : ℝ) ≤ (Θ + δ) * (C.card : ℝ) ^ 2) →
      SL ⊆ S → SR ⊆ S → Disjoint SL SR → B' ⊆ B → M ≤ SL.card → M ≤ SR.card →
      c * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) →
      (∀ L ∈ B', (SL.filter (fun p => p ∈ L)).card = 2 ∧ (SR.filter (fun p => p ∈ L)).card = 2) →
      (∀ p ∈ SL ∪ SR, c * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ S, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      2 * c ^ 2 * (S.card : ℝ) ^ 2 ≤
        ((SR.offDiag.filter (fun qq => 2 * c ^ 2 * (S.card : ℝ) ≤
          ((SL.filter (fun p => (∃ L1 ∈ B', p ∈ L1 ∧ qq.1 ∈ L1) ∧
            (∃ L2 ∈ B', p ∈ L2 ∧ qq.2 ∈ L2))).card : ℝ))).card : ℝ) →
      False

lemma sum_deg_SL_eq_two_mul {SL : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hSL : ∀ L ∈ B', (SL.filter (fun p => p ∈ L)).card = 2) :
    ∑ p ∈ SL, (B'.filter (fun L => p ∈ L)).card = 2 * B'.card := by
  calc ∑ p ∈ SL, (B'.filter (fun L => p ∈ L)).card
      = ∑ p ∈ SL, ∑ L ∈ B', if p ∈ L then 1 else 0 :=
        Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
    _ = ∑ L ∈ B', ∑ p ∈ SL, if p ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ B', (SL.filter (fun p => p ∈ L)).card :=
        Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
    _ = ∑ _L ∈ B', 2 := Finset.sum_congr rfl hSL
    _ = 2 * B'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_SR_neighbors_eq_two_mul_deg {S SL SR : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint SL SR)
    (hB'4 : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hSR : ∀ L ∈ B', (SR.filter (fun q => q ∈ L)).card = 2)
    {p : ℝ²} (hp : p ∈ SL) :
    (SR.filter (fun q => ∃ L ∈ B', p ∈ L ∧ q ∈ L)).card =
      2 * (B'.filter (fun L => p ∈ L)).card := by
  let Bp := B'.filter (fun L => p ∈ L)
  let Rl : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => SR.filter (fun q => q ∈ L)
  have hdisj_L : (Bp : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint Rl := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    have hqSR : q ∈ SR := (Finset.mem_filter.mp hq1).1
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hqSR)
    have e1 := line_through (hB'4 L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hq1).2 hpq
    have e2 := line_through (hB'4 L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hq2).2 hpq
    exact hne (e1.symm.trans e2)
  have hunion : SR.filter (fun q => ∃ L ∈ B', p ∈ L ∧ q ∈ L) = Bp.biUnion Rl := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_biUnion, Bp, Rl]
    constructor
    · rintro ⟨hqSR, L, hLB', hpL, hqL⟩; exact ⟨L, ⟨hLB', hpL⟩, hqSR, hqL⟩
    · rintro ⟨L, ⟨hLB', hpL⟩, hqSR, hqL⟩; exact ⟨hqSR, L, hLB', hpL, hqL⟩
  rw [hunion, Finset.card_biUnion hdisj_L,
    Finset.sum_congr rfl fun L hL => hSR L (Finset.mem_filter.mp hL).1,
    Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_codeg_SR_eq {S SL SR : Finset ℝ²} {B' : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint SL SR)
    (hB'4 : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hSR : ∀ L ∈ B', (SR.filter (fun q => q ∈ L)).card = 2) :
    ∑ qq ∈ SR.offDiag,
        (SL.filter (fun p => (∃ L1 ∈ B', p ∈ L1 ∧ qq.1 ∈ L1) ∧
          (∃ L2 ∈ B', p ∈ L2 ∧ qq.2 ∈ L2))).card =
      ∑ p ∈ SL, (2 * (B'.filter (fun L => p ∈ L)).card) *
        (2 * (B'.filter (fun L => p ∈ L)).card - 1) := by
  calc
    ∑ qq ∈ SR.offDiag,
        (SL.filter (fun p => (∃ L1 ∈ B', p ∈ L1 ∧ qq.1 ∈ L1) ∧
          (∃ L2 ∈ B', p ∈ L2 ∧ qq.2 ∈ L2))).card
        = ∑ qq ∈ SR.offDiag, ∑ p ∈ SL,
            if (∃ L1 ∈ B', p ∈ L1 ∧ qq.1 ∈ L1) ∧ (∃ L2 ∈ B', p ∈ L2 ∧ qq.2 ∈ L2)
            then 1 else 0 := Finset.sum_congr rfl fun qq _ => by rw [Finset.card_filter]
    _ = ∑ p ∈ SL, ∑ qq ∈ SR.offDiag,
            if (∃ L1 ∈ B', p ∈ L1 ∧ qq.1 ∈ L1) ∧ (∃ L2 ∈ B', p ∈ L2 ∧ qq.2 ∈ L2)
            then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ SL, (SR.filter (fun q => ∃ L ∈ B', p ∈ L ∧ q ∈ L)).offDiag.card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.card_filter]; congr 1; ext ⟨q1, q2⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    _ = ∑ p ∈ SL, (2 * (B'.filter (fun L => p ∈ L)).card) *
          (2 * (B'.filter (fun L => p ∈ L)).card - 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.offDiag_card, card_SR_neighbors_eq_two_mul_deg hdisj hB'4 hSR hp]
          set d := 2 * (B'.filter (fun L => p ∈ L)).card
          cases d with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ, Nat.add_sub_cancel]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37_H2_R1.H2 := by
  intro havg hcore Θ hΘ hΘ12
  obtain ⟨δ, hδ, h2δ, hMcore⟩ := hcore Θ hΘ hΘ12
  refine ⟨δ, hδ, h2δ, fun M => ?_⟩
  obtain ⟨N0, hN0⟩ := hMcore M
  let c : ℝ := 3 * (Θ - δ) / 16
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨max N0 (Nat.ceil (2 / c) + 1), ?_⟩
  intro S SL SR B B' hS hNC hBiff _h12 _hBlo _hBhi _hdegS _hdel hhered
    hSL hSR hdisj hB'B hMSL hMSR hB'card _hL2 _hR2 _hLR h22 hdegB' hcub
  have hSge_ceil : (Nat.ceil (2 / c) + 1 : ℕ) ≤ S.card := (le_max_right _ _).trans hS
  have hSpos_nat : 0 < S.card := by omega
  have h2c_le : 2 / c ≤ (S.card : ℝ) := by
    have h1 := Nat.le_ceil (2 / c)
    have h2 : (Nat.ceil (2 / c) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 / c) ≤ S.card)
    exact h1.trans h2
  have hcS_ge2 : 2 ≤ c * (S.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2c_le hc.le
    rwa [mul_div_cancel₀ 2 hc.ne'] at this
  have hB'4 : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => (hBiff L).mp (hB'B hL)
  let w : ℝ² × ℝ² → ℕ := fun qq =>
    (SL.filter (fun p => (∃ L1 ∈ B', p ∈ L1 ∧ qq.1 ∈ L1) ∧
      (∃ L2 ∈ B', p ∈ L2 ∧ qq.2 ∈ L2))).card
  have hsum_nat := sum_codeg_SR_eq hdisj hB'4 (fun L hL => (h22 L hL).2)
  have hsum_real : 4 * c ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ qq ∈ SR.offDiag, (w qq : ℝ) := by
    have hcast : ∑ qq ∈ SR.offDiag, (w qq : ℝ) =
        ∑ p ∈ SL, (2 * ((B'.filter (fun L => p ∈ L)).card : ℝ)) *
          (2 * ((B'.filter (fun L => p ∈ L)).card : ℝ) - 1) := by
      rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hd_lo : c * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) :=
        hdegB' p (Finset.mem_union_left _ hp)
      have h2d_ge1 : 1 ≤ 2 * (B'.filter (fun L => p ∈ L)).card := by
        by_contra hlt1
        have hdz : (B'.filter (fun L => p ∈ L)).card = 0 := by omega
        rw [hdz] at hd_lo; norm_num at hd_lo; linarith
      rw [Nat.cast_mul, Nat.cast_sub h2d_ge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    have hterm : ∀ p ∈ SL,
        (c * (S.card : ℝ)) * (2 * ((B'.filter (fun L => p ∈ L)).card : ℝ)) ≤
          (2 * ((B'.filter (fun L => p ∈ L)).card : ℝ)) *
            (2 * ((B'.filter (fun L => p ∈ L)).card : ℝ) - 1) := by
      intro p hp
      have hd_lo : c * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) :=
        hdegB' p (Finset.mem_union_left _ hp)
      nlinarith
    have hsum_ge := Finset.sum_le_sum hterm
    have hsum_SL : ∑ p ∈ SL, (2 * ((B'.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (B'.card : ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, sum_deg_SL_eq_two_mul (fun L hL => (h22 L hL).1),
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [← Finset.mul_sum, hsum_SL] at hsum_ge
    have hB'card_c : c * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := hB'card
    have hcS_nn : (0 : ℝ) ≤ c * (S.card : ℝ) := by positivity
    nlinarith
  have hS_le : (SR.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h1 : SR.offDiag.card ≤ SR.card * SR.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : SR.card ≤ S.card := Finset.card_le_card hSR
    have h3 : SR.offDiag.card ≤ S.card * S.card := h1.trans (Nat.mul_le_mul h2 h2)
    have h4 : (SR.offDiag.card : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := Nat.cast_le.mpr h3
    simpa [sq] using h4
  have hw_le : ∀ qq ∈ SR.offDiag, w qq ≤ S.card := fun qq _ =>
    (Finset.card_filter_le _ _).trans (Finset.card_le_card hSL)
  have hrich := havg (4 * c ^ 2) S.card SR.offDiag w (by positivity) hSpos_nat hS_le hw_le hsum_real
  have hhalf : (4 * c ^ 2) / 2 = 2 * c ^ 2 := by ring
  rw [hhalf] at hrich
  exact hN0 S SL SR B B' ((le_max_left _ _).trans hS) hNC hBiff hhered hSL hSR hdisj hB'B
    hMSL hMSR hB'card h22 hdegB' hcub hrich

end OMA.R_Erdos101_erdos_101_R37_H2_R1_H2_R1
