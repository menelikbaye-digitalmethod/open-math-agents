import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5
import Mathlib

/-!
# Bilateral `(2, 2)` Cross-Hinge Codegree Double-Counting & Rich-Pair Extraction (`R6.H2.R5.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R6_H2_R5.H2` (subquadratic sparsity of balanced `(2, 2)`
hinge-matched dual four-fold concurrency cores `(A, AL, AR, Q')`) by proving unconditionally the
exact cross-bipartite incidence and cherry double-counting identities on `(AL, AR)`:

1. **Exact `(2, 2)` degree sum (`sum_deg_AL_eq_two_mul`)**:
   because every concurrency vertex `q ∈ Q'` meets `AL` in exactly `2` dual lines,
   `∑ a ∈ AL, deg_{Q'}(a) = 2 * |Q'|`.
2. **Exact cross-neighbor doubling (`card_AR_neighbors_eq_two_mul_deg`)**:
   each `q ∈ Q'` on a fixed `a ∈ AL` meets `AR` in `2` distinct lines, and by unique dual-line
   intersection (`dual_pair_unique_inter`), distinct `q1 ≠ q2` on `a` have disjoint `AR`-pairs.
   Hence `N_AR(a) := {b ∈ AR | ∃ q ∈ Q', a, b pass through q}` has exact size `2 * deg_{Q'}(a)`.
3. **Exact `AR`-codegree double-counting (`sum_codeg_AR_eq`)**:
   summing the common `AL`-neighbor count `codeg(b1, b2)` over `(b1, b2) ∈ AR.offDiag` equals
   `∑ a ∈ AL, (2 * deg_{Q'}(a)) * (2 * deg_{Q'}(a) - 1)`. When `|Q'| ≥ δ * |A|^2` and `|A| ≥ 2 / δ`,
   this sum is at least `4 * δ ^ 2 * |A| ^ 3`.

This splits `R6.H2.R5.H2` cleanly into:
- `H1`: finite weighted averaging extraction of `(α / 2) * n ^ 2` pairs of weight `≥ (α / 2) * n`
  from total weight `≥ α * n ^ 3`;
- `H2`: absence of `2 * δ ^ 2 * |A| ^ 2` rich ordered pairs `(b1, b2) ∈ AR.offDiag` each sharing
  `2 * δ ^ 2 * |A|` common `AL`-neighbors through `Q'`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R1

open EuclideanGeometry Finset
open OMA.R_Erdos101_erdos_101_R6_H2_R5 (dual_pair_unique_inter)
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

/-- Rich-pair sparsity core for `(2, 2)` dual four-fold concurrency configurations: no large dense
core with `|Q'| ≥ δ * |A|^2` can admit `2 * δ ^ 2 * |A| ^ 2` ordered pairs `(b1, b2) ∈ AR.offDiag`
each sharing `2 * δ ^ 2 * |A|` common `AL`-neighbors through `Q'`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ N : ℕ,
    ∀ A AL AR Q' : Finset ℝ²,
      N ≤ A.card → AL ⊆ A → AR ⊆ A → Disjoint AL AR →
      2 * δ * (A.card : ℝ) ≤ (AL.card : ℝ) → 2 * δ * (A.card : ℝ) ≤ (AR.card : ℝ) →
      2 * Q'.card ≤ AL.card * (AL.card - 1) → 2 * Q'.card ≤ AR.card * (AR.card - 1) →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q', (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2 ∧
        (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2) →
      (∀ a ∈ AL ∪ AR, δ * (A.card : ℝ) ≤
        ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)) →
      (∀ (d : ℕ) (P : MvPolynomial (Fin 2) ℝ), P ≠ 0 → P.totalDegree ≤ d →
        2 * (Q'.filter (fun q => MvPolynomial.eval (fun i => q i) P = 0)).card ≤
          d * (AL ∪ AR).card) →
      δ * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) →
      ((AR.offDiag.filter (fun bb => 2 * δ ^ 2 * (A.card : ℝ) ≤
        ((AL.filter (fun a =>
          (∃ q1 ∈ Q', q1 1 = a 0 * q1 0 - a 1 ∧ q1 1 = bb.1 0 * q1 0 - bb.1 1) ∧
          (∃ q2 ∈ Q', q2 1 = a 0 * q2 0 - a 1 ∧ q2 1 = bb.2 0 * q2 0 - bb.2 1))).card : ℝ))).card : ℝ) <
        2 * δ ^ 2 * (A.card : ℝ) ^ 2

lemma sum_deg_AL_eq_two_mul {AL Q' : Finset ℝ²}
    (hAL : ∀ q ∈ Q', (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2) :
    ∑ a ∈ AL, (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card = 2 * Q'.card := by
  calc ∑ a ∈ AL, (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
      = ∑ a ∈ AL, ∑ q ∈ Q', if q 1 = a 0 * q 0 - a 1 then 1 else 0 :=
        Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
    _ = ∑ q ∈ Q', ∑ a ∈ AL, if q 1 = a 0 * q 0 - a 1 then 1 else 0 := Finset.sum_comm
    _ = ∑ q ∈ Q', (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card :=
        Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
    _ = ∑ _q ∈ Q', 2 := Finset.sum_congr rfl hAL
    _ = 2 * Q'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_AR_neighbors_eq_two_mul_deg {AL AR Q' : Finset ℝ²} (hdisj : Disjoint AL AR)
    (hAR : ∀ q ∈ Q', (AR.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = 2)
    {a : ℝ²} (ha : a ∈ AL) :
    (AR.filter (fun b => ∃ q ∈ Q', q 1 = a 0 * q 0 - a 1 ∧ q 1 = b 0 * q 0 - b 1)).card =
      2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by
  let Qa := Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)
  let Rq : ℝ² → Finset ℝ² := fun q => AR.filter (fun b => q 1 = b 0 * q 0 - b 1)
  have hdisj_q : (Qa : Set ℝ²).PairwiseDisjoint Rq := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    have hbAR : b ∈ AR := (Finset.mem_filter.mp hb1).1
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hbAR)
    exact hne (dual_pair_unique_inter hab
      (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hb1).2
      (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hb2).2)
  have hunion : AR.filter (fun b => ∃ q ∈ Q', q 1 = a 0 * q 0 - a 1 ∧ q 1 = b 0 * q 0 - b 1) =
      Qa.biUnion Rq := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_biUnion, Qa, Rq]
    constructor
    · rintro ⟨hbAR, q, hqQ, hqa, hqb⟩; exact ⟨q, ⟨hqQ, hqa⟩, hbAR, hqb⟩
    · rintro ⟨q, ⟨hqQ, hqa⟩, hbAR, hqb⟩; exact ⟨hbAR, q, hqQ, hqa, hqb⟩
  rw [hunion, Finset.card_biUnion hdisj_q,
    Finset.sum_congr rfl fun q hq => hAR q (Finset.mem_filter.mp hq).1,
    Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_codeg_AR_eq {AL AR Q' : Finset ℝ²} (hdisj : Disjoint AL AR)
    (hAR : ∀ q ∈ Q', (AR.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = 2) :
    ∑ bb ∈ AR.offDiag,
        (AL.filter (fun a =>
          (∃ q1 ∈ Q', q1 1 = a 0 * q1 0 - a 1 ∧ q1 1 = bb.1 0 * q1 0 - bb.1 1) ∧
          (∃ q2 ∈ Q', q2 1 = a 0 * q2 0 - a 1 ∧ q2 1 = bb.2 0 * q2 0 - bb.2 1))).card =
      ∑ a ∈ AL, (2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) *
        (2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card - 1) := by
  calc
    ∑ bb ∈ AR.offDiag,
        (AL.filter (fun a =>
          (∃ q1 ∈ Q', q1 1 = a 0 * q1 0 - a 1 ∧ q1 1 = bb.1 0 * q1 0 - bb.1 1) ∧
          (∃ q2 ∈ Q', q2 1 = a 0 * q2 0 - a 1 ∧ q2 1 = bb.2 0 * q2 0 - bb.2 1))).card
        = ∑ bb ∈ AR.offDiag, ∑ a ∈ AL,
            if (∃ q1 ∈ Q', q1 1 = a 0 * q1 0 - a 1 ∧ q1 1 = bb.1 0 * q1 0 - bb.1 1) ∧
               (∃ q2 ∈ Q', q2 1 = a 0 * q2 0 - a 1 ∧ q2 1 = bb.2 0 * q2 0 - bb.2 1)
            then 1 else 0 := Finset.sum_congr rfl fun bb _ => by rw [Finset.card_filter]
    _ = ∑ a ∈ AL, ∑ bb ∈ AR.offDiag,
            if (∃ q1 ∈ Q', q1 1 = a 0 * q1 0 - a 1 ∧ q1 1 = bb.1 0 * q1 0 - bb.1 1) ∧
               (∃ q2 ∈ Q', q2 1 = a 0 * q2 0 - a 1 ∧ q2 1 = bb.2 0 * q2 0 - bb.2 1)
            then 1 else 0 := Finset.sum_comm
    _ = ∑ a ∈ AL, (AR.filter (fun b =>
          ∃ q ∈ Q', q 1 = a 0 * q 0 - a 1 ∧ q 1 = b 0 * q 0 - b 1)).offDiag.card := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.card_filter]; congr 1; ext ⟨b1, b2⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    _ = ∑ a ∈ AL, (2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) *
          (2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card - 1) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.offDiag_card, card_AR_neighbors_eq_two_mul_deg hdisj hAR ha]
          set d := 2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
          cases d with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ, Nat.add_sub_cancel]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R5.H2 := by
  intro havg hcore δ hδ hδ4
  obtain ⟨N0, hN0⟩ := hcore δ hδ hδ4
  refine ⟨max N0 (Nat.ceil (2 / δ) + 1), ?_⟩
  intro A AL AR Q' hA hAL hAR hdisj hALc hARc hQL hQR hcap4 h22 hdeg hzar
  by_contra hnotlt
  have hQge : δ * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := le_of_not_gt hnotlt
  have hAge_ceil : (Nat.ceil (2 / δ) + 1 : ℕ) ≤ A.card := (le_max_right _ _).trans hA
  have hApos_nat : 0 < A.card := by omega
  have h2d_le_A : 2 / δ ≤ (A.card : ℝ) := by
    have h1 := Nat.le_ceil (2 / δ)
    have h2 : (Nat.ceil (2 / δ) : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ A.card)
    exact h1.trans h2
  have hδA_ge2 : 2 ≤ δ * (A.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2d_le_A hδ.le
    rwa [mul_div_cancel₀ 2 hδ.ne'] at this
  have hrich_lt := hN0 A AL AR Q' ((le_max_left _ _).trans hA) hAL hAR hdisj hALc hARc
    hQL hQR hcap4 h22 hdeg hzar hQge
  let w : ℝ² × ℝ² → ℕ := fun bb =>
    (AL.filter (fun a =>
      (∃ q1 ∈ Q', q1 1 = a 0 * q1 0 - a 1 ∧ q1 1 = bb.1 0 * q1 0 - bb.1 1) ∧
      (∃ q2 ∈ Q', q2 1 = a 0 * q2 0 - a 1 ∧ q2 1 = bb.2 0 * q2 0 - bb.2 1))).card
  have hsum_nat := sum_codeg_AR_eq hdisj (fun q hq => (h22 q hq).2)
  have hsum_real : 4 * δ ^ 2 * (A.card : ℝ) ^ 3 ≤ ∑ bb ∈ AR.offDiag, (w bb : ℝ) := by
    have hcast : ∑ bb ∈ AR.offDiag, (w bb : ℝ) =
        ∑ a ∈ AL, (2 * ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)) *
          (2 * ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) - 1) := by
      rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hd_lo : δ * (A.card : ℝ) ≤ ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) :=
        hdeg a (Finset.mem_union_left _ ha)
      have h2d_ge1 : 1 ≤ 2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by
        by_contra hlt1
        have hdz : (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card = 0 := by omega
        rw [hdz] at hd_lo; norm_num at hd_lo; linarith
      rw [Nat.cast_mul, Nat.cast_sub h2d_ge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    have hterm : ∀ a ∈ AL,
        (δ * (A.card : ℝ)) * (2 * ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)) ≤
          (2 * ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)) *
            (2 * ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) - 1) := by
      intro a ha
      have hd_lo := hdeg a (Finset.mem_union_left _ ha)
      nlinarith
    have hsum_ge := Finset.sum_le_sum hterm
    have hsum_AL : ∑ a ∈ AL, (2 * ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ)) =
        4 * (Q'.card : ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, sum_deg_AL_eq_two_mul (fun q hq => (h22 q hq).1),
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [← Finset.mul_sum, hsum_AL] at hsum_ge
    nlinarith
  have hS_le : (AR.offDiag.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    have h1 : AR.offDiag.card ≤ AR.card * AR.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : AR.card ≤ A.card := Finset.card_le_card hAR
    have h3 : AR.offDiag.card ≤ A.card * A.card := h1.trans (Nat.mul_le_mul h2 h2)
    have h4 : (AR.offDiag.card : ℝ) ≤ ((A.card * A.card : ℕ) : ℝ) := Nat.cast_le.mpr h3
    simpa [sq] using h4
  have hw_le : ∀ bb ∈ AR.offDiag, w bb ≤ A.card := fun bb _ =>
    (Finset.card_filter_le _ _).trans (Finset.card_le_card hAL)
  have hrich_ge := havg (4 * δ ^ 2) A.card AR.offDiag w (by positivity) hApos_nat hS_le hw_le hsum_real
  have hhalf : (4 * δ ^ 2) / 2 = 2 * δ ^ 2 := by ring
  rw [hhalf] at hrich_ge
  exact not_le_of_gt hrich_lt hrich_ge

end OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R1
