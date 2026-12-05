import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R13.H2.R3.H2.R1.H2.R1 of step Erdos101.erdos_101.R13.H2.R3.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Rainbow 4-Regular Polar V-Triple Double-Counting and Rich-Pair Extraction (`Erdos101.R13.H2.R3.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1.H2` by proving unconditionally:
1. Every rainbow polar `q ∈ Q` meets `U = P0 ∪ P1 ∪ P2 ∪ P3` in exactly `4` points (`rainbow_card_four`);
2. Polar pair uniqueness (`polar_unique_pair`) and exact polar V-triple double-counting give
   `∑ uv ∈ U.offDiag, w(uv) ≥ (9 / 2) * ((3 / 64) * η)^2 * |U|^3` once `128 / (3 * η) ≤ |U|`;
3. Markov rich-pair extraction (`H1` → `H2`) yields `(9 / 4) * ((3 / 64) * η)^2 * |U|^2` rich pairs
   in `U.offDiag`, each with `(9 / 4) * ((3 / 64) * η)^2 * |U|` polar V-hinges in `U`.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Quantitative Markov rich-pair averaging. -/
def H1 : Prop :=
  ∀ (α : ℝ) (M : ℕ) (I : Finset (ℝ² × ℝ²)) (w : ℝ² × ℝ² → ℕ),
    0 < α → 0 < M →
    (I.card : ℝ) ≤ (M : ℝ) ^ 2 →
    (∀ i ∈ I, w i ≤ M) →
    α * (M : ℝ) ^ 3 ≤ ∑ i ∈ I, (w i : ℝ) →
    (α / 2) * (M : ℝ) ^ 2 ≤ ((I.filter (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ))).card : ℝ)

/-- Core: regularized generic-position 4-partite rainbow polar web sparsity upgraded with
`(9 / 4) * ((3 / 64) * η)^2 * |U|^2` rich pairs `(u, v) ∈ U.offDiag` each having
`(9 / 4) * ((3 / 64) * η)^2 * |U|` nondegenerate polar V-hinges in `U`. -/
def H2 : Prop :=
  let inc (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (P0 P1 P2 P3 Q : Finset ℝ²),
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ p ∈ U, p 0 ≠ 0 ∧ p 1 ≠ 0) →
      (∀ p1 ∈ U, ∀ p2 ∈ U, p1 ≠ p2 → p1 0 ≠ p2 0 ∧ p1 1 ≠ p2 1) →
      (∀ q : ℝ², (U.filter (fun p => inc p q)).card ≤ 4) →
      (∀ q ∈ Q, (P0.filter (fun p => inc p q)).card = 1 ∧
        (P1.filter (fun p => inc p q)).card = 1 ∧
        (P2.filter (fun p => inc p q)).card = 1 ∧
        (P3.filter (fun p => inc p q)).card = 1) →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P0.card →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P1.card →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P2.card →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P3.card →
      Q.card ≤ P0.card * P1.card → Q.card ≤ P0.card * P2.card →
      Q.card ≤ P0.card * P3.card → Q.card ≤ P1.card * P2.card →
      Q.card ≤ P1.card * P3.card → Q.card ≤ P2.card * P3.card →
      (∀ p ∈ U, (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ ((Q.filter (fun q => inc p q)).card : ℝ)) →
      (9 / 4 : ℝ) * ((3 / 64 : ℝ) * η) ^ 2 * (U.card : ℝ) ^ 2 ≤
        ((U.offDiag.filter (fun uv => (9 / 4 : ℝ) * ((3 / 64 : ℝ) * η) ^ 2 * (U.card : ℝ) ≤
          ((U.filter (fun p => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
            inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card : ℝ))).card : ℝ) →
      (Q.card : ℝ) < (3 / 64 : ℝ) * η * (U.card : ℝ) ^ 2

lemma polar_unique_pair {p1 p2 q1 q2 : ℝ²} (hne : p1 ≠ p2)
    (h11 : p1 0 * q1 0 + p1 1 * q1 1 = 1) (h21 : p2 0 * q1 0 + p2 1 * q1 1 = 1)
    (h12 : p1 0 * q2 0 + p1 1 * q2 1 = 1) (h22 : p2 0 * q2 0 + p2 1 * q2 1 = 1) :
    q1 = q2 := by
  have hdet : p1 0 * p2 1 - p1 1 * p2 0 ≠ 0 := by
    intro hd
    apply hne
    ext i
    fin_cases i
    · change p1 0 = p2 0
      linear_combination p2 0 * h11 - p1 0 * h21 + q1 1 * hd
    · change p1 1 = p2 1
      linear_combination p2 1 * h11 - p1 1 * h21 - q1 0 * hd
  ext i
  fin_cases i
  · have h0 : (p1 0 * p2 1 - p1 1 * p2 0) * (q1 0 - q2 0) = 0 := by
      linear_combination p2 1 * (h11 - h12) - p1 1 * (h21 - h22)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet)
  · have h1 : (p1 0 * p2 1 - p1 1 * p2 0) * (q1 1 - q2 1) = 0 := by
      linear_combination p1 0 * (h21 - h22) - p2 0 * (h11 - h12)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet)

lemma rainbow_card_four {P0 P1 P2 P3 : Finset ℝ²} {q : ℝ²}
    (h01 : Disjoint P0 P1) (h02 : Disjoint P0 P2) (h03 : Disjoint P0 P3)
    (h12 : Disjoint P1 P2) (h13 : Disjoint P1 P3) (h23 : Disjoint P2 P3)
    (h0 : (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1)
    (h1 : (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1)
    (h2 : (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1)
    (h3 : (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) :
    ((P0 ∪ P1 ∪ P2 ∪ P3).filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 := by
  have hd012 : Disjoint (P0 ∪ P1) P2 := Finset.disjoint_union_left.mpr ⟨h02, h12⟩
  have hd0123 : Disjoint (P0 ∪ P1 ∪ P2) P3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hd0123.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union, Finset.card_union_of_disjoint
    (hd012.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union, Finset.card_union_of_disjoint
    (h01.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    h0, h1, h2, h3]

lemma polar_hinge_count_at_p {U Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {p : ℝ²} (hpU : p ∈ U) :
    let inc (a b : ℝ²) := a 0 * b 0 + a 1 * b 1 = 1
    let d := (Q.filter (fun q => inc p q)).card
    9 * (d * (d - 1)) ≤
      (U.offDiag.filter (fun uv => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
        inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card := by
  intro inc d
  let Qp := Q.filter (fun q => inc p q)
  have hQp_card : Qp.card = d := rfl
  let fib : ℝ² × ℝ² → Finset (ℝ² × ℝ²) := fun qq =>
    ((U.filter (fun u => inc u qq.1)).erase p) ×ˢ ((U.filter (fun v => inc v qq.2)).erase p)
  have hfib_card : ∀ qq ∈ Qp.offDiag, (fib qq).card = 9 := by
    intro qq hqq
    obtain ⟨hq1, hq2, _⟩ := Finset.mem_offDiag.mp hqq
    have h1 : (U.filter (fun u => inc u qq.1)).card = 4 := hQ4 qq.1 (Finset.mem_filter.mp hq1).1
    have h2 : (U.filter (fun v => inc v qq.2)).card = 4 := hQ4 qq.2 (Finset.mem_filter.mp hq2).1
    have hp1 : p ∈ U.filter (fun u => inc u qq.1) :=
      Finset.mem_filter.mpr ⟨hpU, (Finset.mem_filter.mp hq1).2⟩
    have hp2 : p ∈ U.filter (fun v => inc v qq.2) :=
      Finset.mem_filter.mpr ⟨hpU, (Finset.mem_filter.mp hq2).2⟩
    dsimp only [fib]
    rw [Finset.card_product, Finset.card_erase_of_mem hp1, Finset.card_erase_of_mem hp2, h1, h2]
  have hdisj : (Qp.offDiag : Set (ℝ² × ℝ²)).PairwiseDisjoint fib := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro uv huv_a huv_b
    obtain ⟨ha1, ha2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_coe.mp ha)
    obtain ⟨hb1, hb2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_coe.mp hb)
    obtain ⟨hu_a, hv_a⟩ := Finset.mem_product.mp huv_a
    obtain ⟨hu_b, hv_b⟩ := Finset.mem_product.mp huv_b
    have hup : uv.1 ≠ p := (Finset.mem_erase.mp hu_a).1
    have hvp : uv.2 ≠ p := (Finset.mem_erase.mp hv_a).1
    have hq1_eq : a.1 = b.1 := polar_unique_pair hup
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu_a)).2 (Finset.mem_filter.mp ha1).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu_b)).2 (Finset.mem_filter.mp hb1).2
    have hq2_eq : a.2 = b.2 := polar_unique_pair hvp
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv_a)).2 (Finset.mem_filter.mp ha2).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv_b)).2 (Finset.mem_filter.mp hb2).2
    exact hab (Prod.ext hq1_eq hq2_eq)
  have hsub : Qp.offDiag.biUnion fib ⊆
      U.offDiag.filter (fun uv => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
        inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2) := by
    intro uv huv
    obtain ⟨qq, hqq, huv_f⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hqq
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv_f
    have hup : uv.1 ≠ p := (Finset.mem_erase.mp hu).1
    have huU : uv.1 ∈ U := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
    have huinc : inc uv.1 qq.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
    have hvU : uv.2 ∈ U := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1
    have hvinc : inc uv.2 qq.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
    have hp1 : inc p qq.1 := (Finset.mem_filter.mp hq1).2
    have hp2 : inc p qq.2 := (Finset.mem_filter.mp hq2).2
    have huv_ne : uv.1 ≠ uv.2 := by
      intro heq
      rw [← heq] at hvinc
      exact hqne (polar_unique_pair hup huinc hp1 hvinc hp2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨huU, hvU, huv_ne⟩,
      qq.1, (Finset.mem_filter.mp hq1).1, qq.2, (Finset.mem_filter.mp hq2).1, hqne,
      hp1, huinc, hp2, hvinc⟩
  have hbi_card : (Qp.offDiag.biUnion fib).card = 9 * (d * (d - 1)) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
      Finset.offDiag_card, hQp_card]
    have : d * d - d = d * (d - 1) := by
      cases d with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    rw [this, mul_comm]
  rw [← hbi_card]
  exact Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1.H2 := by
  intro hmarkov hcore η hη hη12
  obtain ⟨N₀, hN₀⟩ := hcore η hη hη12
  let c : ℝ := (3 / 64 : ℝ) * η
  have hc : 0 < c := by positivity
  let N : ℕ := max N₀ (Nat.ceil (2 / c) + 2)
  refine ⟨N, fun P0 P1 P2 P3 Q hNU h01 h02 h03 h12 h13 h23 hnz hgen hQle hQr
    hP0 hP1 hP2 hP3 hQ01 hQ02 hQ03 hQ12 hQ13 hQ23 hdeg => ?_⟩
  let U := P0 ∪ P1 ∪ P2 ∪ P3
  let inc (a b : ℝ²) := a 0 * b 0 + a 1 * b 1 = 1
  have hQ4 : ∀ q ∈ Q, (U.filter (fun p => inc p q)).card = 4 := fun q hq => by
    obtain ⟨hq0, hq1, hq2, hq3⟩ := hQr q hq
    exact rainbow_card_four h01 h02 h03 h12 h13 h23 hq0 hq1 hq2 hq3
  let w : ℝ² × ℝ² → ℕ := fun uv =>
    (U.filter (fun p => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
      inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card
  have hU_pos : 0 < U.card := by dsimp only [N, U] at hNU ⊢; omega
  have hI_le : (U.offDiag.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by
    have h1 : U.offDiag.card ≤ U.card * U.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : (U.offDiag.card : ℝ) ≤ ((U.card * U.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2; nlinarith
  have hw_le : ∀ uv ∈ U.offDiag, w uv ≤ U.card := fun _ _ => Finset.card_filter_le _ _
  have hsum_ge : (9 / 2 : ℝ) * c ^ 2 * (U.card : ℝ) ^ 3 ≤ ∑ uv ∈ U.offDiag, (w uv : ℝ) := by
    have hswap : ∑ uv ∈ U.offDiag, w uv =
        ∑ p ∈ U, (U.offDiag.filter (fun uv => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
          inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card := by
      simp_rw [w, Finset.card_filter]
      rw [Finset.sum_comm]
    have hnat_sum : ∑ p ∈ U, 9 * ((Q.filter (fun q => inc p q)).card *
        ((Q.filter (fun q => inc p q)).card - 1)) ≤ ∑ uv ∈ U.offDiag, w uv := by
      rw [hswap]
      exact Finset.sum_le_sum fun p hp => polar_hinge_count_at_p hQ4 hp
    have hU_ge_2c : 2 / c ≤ (U.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [N, U] at hNU ⊢; omega :
        Nat.ceil (2 / c) ≤ U.card))
    have h2_le_cU : (2 : ℝ) ≤ c * (U.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hU_ge_2c hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at hm
    have hterm : ∀ p ∈ U, (9 / 2 : ℝ) * c ^ 2 * (U.card : ℝ) ^ 2 ≤
        (9 * ((Q.filter (fun q => inc p q)).card *
          ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) := by
      intro p hp
      set d := (Q.filter (fun q => inc p q)).card
      have hd_ge : c * (U.card : ℝ) ≤ (d : ℝ) := hdeg p hp
      have hd1 : 1 ≤ d := by
        have h1 : (2 : ℝ) ≤ (d : ℝ) := h2_le_cU.trans hd_ge
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (d : ℝ))
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
      have hhalf : (1 / 2 : ℝ) * c * (U.card : ℝ) ≤ (d : ℝ) - 1 := by linarith
      have hmul : (1 / 2 : ℝ) * c ^ 2 * (U.card : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
        have h1 := mul_le_mul hd_ge hhalf (by positivity) (by positivity)
        linarith
      push_cast [hcast]
      linarith
    have hsum_r : ∑ p ∈ U, ((9 * ((Q.filter (fun q => inc p q)).card *
        ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) : ℝ) ≤ ∑ uv ∈ U.offDiag, (w uv : ℝ) := by
      exact_mod_cast hnat_sum
    have hlower : (9 / 2 : ℝ) * c ^ 2 * (U.card : ℝ) ^ 3 ≤
        ∑ p ∈ U, ((9 * ((Q.filter (fun q => inc p q)).card *
          ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) : ℝ) := by
      calc (9 / 2 : ℝ) * c ^ 2 * (U.card : ℝ) ^ 3
          = (U.card : ℝ) * ((9 / 2 : ℝ) * c ^ 2 * (U.card : ℝ) ^ 2) := by ring
        _ = ∑ _p ∈ U, ((9 / 2 : ℝ) * c ^ 2 * (U.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ U, ((9 * ((Q.filter (fun q => inc p q)).card *
              ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) : ℝ) := Finset.sum_le_sum hterm
    exact hlower.trans hsum_r
  have hrich := hmarkov ((9 / 2 : ℝ) * c ^ 2) U.card U.offDiag w (by positivity) hU_pos
    hI_le hw_le hsum_ge
  have hrich' : (9 / 4 : ℝ) * ((3 / 64 : ℝ) * η) ^ 2 * (U.card : ℝ) ^ 2 ≤
      ((U.offDiag.filter (fun uv => (9 / 4 : ℝ) * ((3 / 64 : ℝ) * η) ^ 2 * (U.card : ℝ) ≤
        (w uv : ℝ))).card : ℝ) := by
    have h1 : (9 / 2 : ℝ) * c ^ 2 / 2 = (9 / 4 : ℝ) * ((3 / 64 : ℝ) * η) ^ 2 := by
      dsimp only [c]; ring
    simpa only [h1] using hrich
  exact hN₀ P0 P1 P2 P3 Q ((le_max_left _ _).trans hNU) h01 h02 h03 h12 h13 h23 hnz hgen hQle hQr
    hP0 hP1 hP2 hP3 hQ01 hQ02 hQ03 hQ12 hQ13 hQ23 hdeg hrich'

end OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1
