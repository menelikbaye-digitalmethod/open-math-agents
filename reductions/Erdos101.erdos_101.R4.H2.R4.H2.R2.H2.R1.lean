import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R2
import Mathlib

/-!
# Bipartite Codegree Double-Counting & Rich-Pair Extraction (`R4.H2.R4.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.H2` by proving unconditionally the exact
bipartite incidence and cherry double-counting identities on the `(U0, U1)` projection of a
4-partite rainbow four-point-line core:

1. **Exact rainbow degree sum (`sum_deg_eq_card`)**: because every line `L ∈ A'` meets `U0` in a
   unique point, `∑ p ∈ U0, deg_{A'}(p) = |A'|`.
2. **Injective `U1`-neighborhood bijection (`card_u1_neighbors_eq_deg`)**: since `U0` and `U1` are
   disjoint and two distinct points determine a unique line (`OMA.R_Erdos101_erdos_101_R4.line_through`),
   each `p ∈ U0` has exactly `deg_{A'}(p)` distinct `A'`-neighbors in `U1`.
3. **Exact cherry / codegree double-counting (`sum_codeg_eq_sum_deg_mul_pred`)**: summing the common
   `U0`-neighborhood size `codeg(q1, q2)` over all ordered pairs `(q1, q2) ∈ U1.offDiag` equals
   `∑ p ∈ U0, deg_{A'}(p) * (deg_{A'}(p) - 1)`.
4. **Degree-threshold tightening**: minimum degree on `U0` forces `(c / 8) * |V| < D`, and when
   `|A'| ≥ (c / 4) * |V|^2` and `|V| ≥ 8 / c`, the total `U1`-codegree sum is at least
   `(c ^ 2 / 32) * |V|^3`.

This splits `R4.H2.R4.H2.R2.H2` into:
- `H1`: finite weighted averaging / pigeonhole extraction of `(α / 2) * n^2` pairs with weight
  at least `(α / 2) * n` from total weight `≥ α * n^3`;
- `H2`: absence of `(c ^ 2 / 64) * |V|^2` rich `U1`-pairs each sharing `(c ^ 2 / 64) * |V|` common
  `U0`-neighbors in a `NonCollinearFor 5` minimum-degree rainbow core.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1

open EuclideanGeometry Finset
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

/-- Rich-pair sparsity core: a large `NonCollinearFor 5` minimum-degree rainbow core with
`|A'| ≥ (c / 4) * |V|^2` and `(c / 8) * |V| < D` cannot contain `(c ^ 2 / 64) * |V|^2` ordered
pairs `(q1, q2) ∈ U1.offDiag` each sharing `(c ^ 2 / 64) * |V|` common `U0`-neighbors. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → η ≤ 1 / 16 → 0 < c → c ≤ 1 / 16 → ∃ N : ℕ,
    ∀ (V U0 U1 U2 U3 : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      U0 ⊆ V → U1 ⊆ V → U2 ⊆ V → U3 ⊆ V →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      (c / 4) * (V.card : ℝ) ≤ (U0.card : ℝ) → (c / 4) * (V.card : ℝ) ≤ (U1.card : ℝ) →
      (c / 4) * (V.card : ℝ) ≤ (U2.card : ℝ) → (c / 4) * (V.card : ℝ) ≤ (U3.card : ℝ) →
      η * (V.card : ℝ) ≤ (D : ℝ) → (c / 8) * (V.card : ℝ) < (D : ℝ) → D ≤ V.card →
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (U0.filter (fun p => p ∈ L)).card = 1 ∧ (U1.filter (fun p => p ∈ L)).card = 1 ∧
        (U2.filter (fun p => p ∈ L)).card = 1 ∧ (U3.filter (fun p => p ∈ L)).card = 1) →
      (∀ p ∈ U0, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) ∧
        (A'.filter (fun L => p ∈ L)).card < 2 * D) →
      (∀ p ∈ U1, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ p ∈ U2, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ p ∈ U3, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (c / 4) * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) →
      ((U1.offDiag.filter (fun pq => (c ^ 2 / 64) * (V.card : ℝ) ≤
        ((U0.filter (fun p => (∃ L1 ∈ A', p ∈ L1 ∧ pq.1 ∈ L1) ∧
          (∃ L2 ∈ A', p ∈ L2 ∧ pq.2 ∈ L2))).card : ℝ))).card : ℝ) <
        (c ^ 2 / 64) * (V.card : ℝ) ^ 2

lemma sum_deg_eq_card {X : Finset ℝ²} {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hX : ∀ L ∈ A', (X.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ X, (A'.filter (fun L => p ∈ L)).card = A'.card := by
  calc
    ∑ p ∈ X, (A'.filter (fun L => p ∈ L)).card
        = ∑ p ∈ X, ∑ L ∈ A', if p ∈ L then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
    _ = ∑ L ∈ A', ∑ p ∈ X, if p ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ A', (X.filter (fun p => p ∈ L)).card := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.card_filter]
    _ = ∑ _L ∈ A', 1 := Finset.sum_congr rfl fun L hL => hX L hL
    _ = A'.card := by simp

lemma card_u1_neighbors_eq_deg {V U0 U1 : Finset ℝ²} {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hd01 : Disjoint U0 U1)
    (hA : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (U1.filter (fun q => q ∈ L)).card = 1)
    {p : ℝ²} (hp : p ∈ U0) :
    (U1.filter (fun q => ∃ L ∈ A', p ∈ L ∧ q ∈ L)).card = (A'.filter (fun L => p ∈ L)).card := by
  have hex1 : ∀ L ∈ A', ∃ q ∈ U1, q ∈ L := fun L hL => by
    have hpos : 0 < (U1.filter (fun q => q ∈ L)).card := by rw [(hA L hL).2]; decide
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  let f : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ A' then (hex1 L h).choose else 0
  have himg : (A'.filter (fun L => p ∈ L)).image f =
      U1.filter (fun q => ∃ L ∈ A', p ∈ L ∧ q ∈ L) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨L, ⟨hLA, hpL⟩, rfl⟩
      simp only [f, dif_pos hLA]
      exact ⟨(hex1 L hLA).choose_spec.1, L, hLA, hpL, (hex1 L hLA).choose_spec.2⟩
    · rintro ⟨hqU1, L, hLA, hpL, hqL⟩
      refine ⟨L, ⟨hLA, hpL⟩, ?_⟩
      simp only [f, dif_pos hLA]
      have hcard1 : (U1.filter (fun r => r ∈ L)).card ≤ 1 := by rw [(hA L hLA).2]
      exact Finset.card_le_one.mp hcard1 _
        (Finset.mem_filter.mpr ⟨(hex1 L hLA).choose_spec.1, (hex1 L hLA).choose_spec.2⟩) _
        (Finset.mem_filter.mpr ⟨hqU1, hqL⟩)
  have hinj : Set.InjOn f ((A'.filter (fun L => p ∈ L)) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    obtain ⟨hL1A, hp1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
    obtain ⟨hL2A, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
    simp only [f, dif_pos hL1A, dif_pos hL2A] at heq
    set q := (hex1 L1 hL1A).choose
    have hqU1 : q ∈ U1 := (hex1 L1 hL1A).choose_spec.1
    have hq1 : q ∈ L1 := (hex1 L1 hL1A).choose_spec.2
    have hq2 : q ∈ L2 := by rw [heq]; exact (hex1 L2 hL2A).choose_spec.2
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hd01 hp (h ▸ hqU1)
    have e1 := OMA.R_Erdos101_erdos_101_R4.line_through (hA L1 hL1A).1 hp1 hq1 hpq
    have e2 := OMA.R_Erdos101_erdos_101_R4.line_through (hA L2 hL2A).1 hp2 hq2 hpq
    exact e1.symm.trans e2
  rw [← himg, Finset.card_image_of_injOn hinj]

lemma sum_codeg_eq_sum_deg_mul_pred {V U0 U1 : Finset ℝ²} {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hd01 : Disjoint U0 U1)
    (hA : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (U1.filter (fun q => q ∈ L)).card = 1) :
    ∑ pq ∈ U1.offDiag,
        (U0.filter (fun p => (∃ L1 ∈ A', p ∈ L1 ∧ pq.1 ∈ L1) ∧
          (∃ L2 ∈ A', p ∈ L2 ∧ pq.2 ∈ L2))).card =
      ∑ p ∈ U0, (A'.filter (fun L => p ∈ L)).card * ((A'.filter (fun L => p ∈ L)).card - 1) := by
  calc
    ∑ pq ∈ U1.offDiag,
        (U0.filter (fun p => (∃ L1 ∈ A', p ∈ L1 ∧ pq.1 ∈ L1) ∧
          (∃ L2 ∈ A', p ∈ L2 ∧ pq.2 ∈ L2))).card
        = ∑ pq ∈ U1.offDiag, ∑ p ∈ U0,
            if (∃ L1 ∈ A', p ∈ L1 ∧ pq.1 ∈ L1) ∧ (∃ L2 ∈ A', p ∈ L2 ∧ pq.2 ∈ L2) then 1 else 0 := by
          refine Finset.sum_congr rfl fun pq _ => ?_
          rw [Finset.card_filter]
    _ = ∑ p ∈ U0, ∑ pq ∈ U1.offDiag,
            if (∃ L1 ∈ A', p ∈ L1 ∧ pq.1 ∈ L1) ∧ (∃ L2 ∈ A', p ∈ L2 ∧ pq.2 ∈ L2) then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ U0, (U1.filter (fun q => ∃ L ∈ A', p ∈ L ∧ q ∈ L)).offDiag.card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext ⟨q1, q2⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag]
          tauto
    _ = ∑ p ∈ U0, (A'.filter (fun L => p ∈ L)).card * ((A'.filter (fun L => p ∈ L)).card - 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.offDiag_card, card_u1_neighbors_eq_deg hd01 hA hp]
          set d := (A'.filter (fun L => p ∈ L)).card
          cases d with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
              rw [Nat.mul_succ, Nat.add_sub_cancel]
            exact this

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.H2 := by
  intro havg hcore η c hη hη16 hc hc16
  obtain ⟨N0, hN0⟩ := hcore η c hη hη16 hc hc16
  refine ⟨max N0 (Nat.ceil (8 / c) + 1), ?_⟩
  intro V U0 U1 U2 U3 A' D hV hNC hU0 hU1 hU2 hU3 hd01 hd02 hd03 hd12 hd13 hd23
    hcU0 hcU1 hcU2 hcU3 hDlo hDhi hA hdeg0 hdeg1 hdeg2 hdeg3
  by_contra hnotlt
  have hAge : (c / 4) * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := le_of_not_gt hnotlt
  have hVge_ceil : (Nat.ceil (8 / c) + 1 : ℕ) ≤ V.card := (le_max_right _ _).trans hV
  have hVpos_nat : 0 < V.card := by omega
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos_nat
  have h8c_le_V : 8 / c ≤ (V.card : ℝ) := by
    have h1 : 8 / c ≤ (Nat.ceil (8 / c) : ℝ) := Nat.le_ceil (8 / c)
    have h2 : (Nat.ceil (8 / c) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (by omega : Nat.ceil (8 / c) ≤ V.card)
    exact h1.trans h2
  have hcV_ge8 : 8 ≤ c * (V.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left h8c_le_V (le_of_lt hc)
    rwa [mul_div_cancel₀ 8 (ne_of_gt hc)] at this
  have hU0_pos : 0 < U0.card := by
    by_contra h0
    have hU0z : U0.card = 0 := by omega
    rw [hU0z] at hcU0
    norm_num at hcU0
    nlinarith
  have hDgt : (c / 8) * (V.card : ℝ) < (D : ℝ) := by
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hU0_pos
    obtain ⟨hd_lo, hd_hi⟩ := hdeg0 p0 hp0
    have hd_hi' : ((A'.filter (fun L => p0 ∈ L)).card : ℝ) < 2 * (D : ℝ) := by exact_mod_cast hd_hi
    linarith
  have hrich_lt := hN0 V U0 U1 U2 U3 A' D ((le_max_left _ _).trans hV) hNC hU0 hU1 hU2 hU3
    hd01 hd02 hd03 hd12 hd13 hd23 hcU0 hcU1 hcU2 hcU3 hDlo hDgt hDhi hA hdeg0 hdeg1 hdeg2 hdeg3 hAge
  let w : ℝ² × ℝ² → ℕ := fun pq =>
    (U0.filter (fun p => (∃ L1 ∈ A', p ∈ L1 ∧ pq.1 ∈ L1) ∧ (∃ L2 ∈ A', p ∈ L2 ∧ pq.2 ∈ L2))).card
  have hsum_nat : ∑ pq ∈ U1.offDiag, w pq =
      ∑ p ∈ U0, (A'.filter (fun L => p ∈ L)).card * ((A'.filter (fun L => p ∈ L)).card - 1) :=
    sum_codeg_eq_sum_deg_mul_pred hd01 fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1⟩
  have hsum_real : (c ^ 2 / 32) * (V.card : ℝ) ^ 3 ≤ ∑ pq ∈ U1.offDiag, (w pq : ℝ) := by
    have hcast : ∑ pq ∈ U1.offDiag, (w pq : ℝ) =
        ∑ p ∈ U0, ((A'.filter (fun L => p ∈ L)).card : ℝ) *
          (((A'.filter (fun L => p ∈ L)).card : ℝ) - 1) := by
      rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hd_lo : (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) := (hdeg0 p hp).1
      have hd_ge1 : 1 ≤ (A'.filter (fun L => p ∈ L)).card := by
        by_contra hlt1
        have hdz : (A'.filter (fun L => p ∈ L)).card = 0 := by omega
        rw [hdz] at hd_lo
        norm_num at hd_lo
        nlinarith
      rw [Nat.cast_mul, Nat.cast_sub hd_ge1, Nat.cast_one]
    rw [hcast]
    have hterm : ∀ p ∈ U0,
        ((c / 8) * (V.card : ℝ)) * ((A'.filter (fun L => p ∈ L)).card : ℝ) ≤
          ((A'.filter (fun L => p ∈ L)).card : ℝ) * (((A'.filter (fun L => p ∈ L)).card : ℝ) - 1) := by
      intro p hp
      have hd_lo := (hdeg0 p hp).1
      nlinarith
    have hsum_ge := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, ← Nat.cast_sum,
      sum_deg_eq_card (fun L hL => (hA L hL).2.1)] at hsum_ge
    nlinarith
  have hS_le : (U1.offDiag.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
    have h1 : U1.offDiag.card ≤ U1.card * U1.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : U1.card ≤ V.card := Finset.card_le_card hU1
    have h3 : U1.offDiag.card ≤ V.card * V.card := h1.trans (Nat.mul_le_mul h2 h2)
    have h4 : (U1.offDiag.card : ℝ) ≤ ((V.card * V.card : ℕ) : ℝ) := Nat.cast_le.mpr h3
    simpa [sq] using h4
  have hw_le : ∀ pq ∈ U1.offDiag, w pq ≤ V.card := fun pq _ =>
    (Finset.card_filter_le _ _).trans (Finset.card_le_card hU0)
  have hrich_ge := havg (c ^ 2 / 32) V.card U1.offDiag w (by positivity) hVpos_nat hS_le hw_le hsum_real
  have hhalf : (c ^ 2 / 32) / 2 = c ^ 2 / 64 := by ring
  rw [hhalf] at hrich_ge
  exact not_le_of_gt hrich_lt hrich_ge

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1
