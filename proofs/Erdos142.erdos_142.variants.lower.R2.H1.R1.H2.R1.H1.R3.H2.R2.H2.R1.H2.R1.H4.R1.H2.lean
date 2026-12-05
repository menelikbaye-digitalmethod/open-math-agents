-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R2.H2.R1.H2.R1.H4.R1.H2
-- Credit: @filandra (clone of merged proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1.H3)

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1_H4_R1
import Mathlib
namespace OMA.BSG
open Finset
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]
def r (A : Finset G) (x : G) : ℕ := ((A ×ˢ A).filter (fun q => q.1 - q.2 = x)).card
def Dset (A : Finset G) : Finset G := (A ×ˢ A).image (fun q => q.1 - q.2)
theorem sum_r (A : Finset G) : ∑ x ∈ Dset A, r A x = A.card ^ 2 := by
  unfold r Dset
  rw [← Finset.card_eq_sum_card_image, card_product, sq]
theorem r_le (A : Finset G) (x : G) : r A x ≤ A.card := by
  unfold r
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro q hq
    exact (mem_product.mp (mem_filter.mp (mem_coe.mp hq)).1).1
  · intro q hq q' hq' h
    have h1 := (mem_filter.mp (mem_coe.mp hq)).2
    have h2 := (mem_filter.mp (mem_coe.mp hq')).2
    refine Prod.ext h ?_
    have h3 : q.1 - q.2 = q'.1 - q'.2 := h1.trans h2.symm
    rw [h] at h3
    exact sub_right_injective h3
theorem E_le (A : Finset G) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤
      ∑ u ∈ A ×ˢ A, r A (u.1 - u.2) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : (G × G) × (G × G) => (q.1.1, q.2.1))
    (t := A ×ˢ A)]
  · refine sum_le_sum fun u hu => ?_
    unfold r
    refine Finset.card_le_card_of_injOn (fun q : (G × G) × (G × G) => (q.2.2, q.1.2)) ?_ ?_
    · intro q hq
      have h1 := mem_filter.mp (mem_coe.mp hq)
      have h2 := mem_filter.mp h1.1
      have h3 := mem_product.mp h2.1
      have h4 := mem_product.mp h3.1
      have h5 := mem_product.mp h3.2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨h5.2, h4.2⟩, ?_⟩)
      have h6 := h1.2
      have h7 := h2.2
      rw [← h6]
      show q.2.2 - q.1.2 = q.1.1 - q.2.1
      rw [sub_eq_sub_iff_add_eq_add]
      rw [add_comm q.2.2]
      exact h7.symm
    · intro q hq q' hq' h
      have h1 := (mem_filter.mp (mem_coe.mp hq)).2
      have h2 := (mem_filter.mp (mem_coe.mp hq')).2
      have h3 : (q.1.1, q.2.1) = (q'.1.1, q'.2.1) := h1.trans h2.symm
      simp only [Prod.mk.injEq] at h h3
      exact Prod.ext (Prod.ext h3.1 h.2) (Prod.ext h3.2 h.1)
  · intro q hq
    have h2 := mem_filter.mp hq
    have h3 := mem_product.mp h2.1
    exact mem_product.mpr ⟨(mem_product.mp h3.1).1, (mem_product.mp h3.2).1⟩
def pop (A : Finset G) (c : ℝ) (x : G) : Prop := (c / 2) * (A.card : ℝ) ≤ (r A x : ℝ)
theorem edges (A : Finset G) (hA : A.Nonempty) (c : ℝ) (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    (c / 2) * (A.card : ℝ) ^ 2 ≤ ∑ v ∈ A, ∑ a ∈ A, (if pop A c (a - v) then (1 : ℝ) else 0) := by
  classical
  have h1 : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) ≤
      ∑ u ∈ A ×ˢ A, (r A (u.1 - u.2) : ℝ) := by exact_mod_cast E_le A
  have h2 : ∀ u : G × G, (r A (u.1 - u.2) : ℝ) ≤
      (if pop A c (u.1 - u.2) then (1 : ℝ) else 0) * (A.card : ℝ) + (c / 2) * (A.card : ℝ) := by
    intro u
    by_cases hp : pop A c (u.1 - u.2)
    · rw [if_pos hp, one_mul]
      have : (r A (u.1 - u.2) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast r_le A _
      have : (0 : ℝ) ≤ (c / 2) * (A.card : ℝ) := by positivity
      linarith
    · rw [if_neg hp, zero_mul, zero_add]
      exact (not_le.mp hp).le
  have h3 : ∑ u ∈ A ×ˢ A, (r A (u.1 - u.2) : ℝ) ≤
      (∑ u ∈ A ×ˢ A, (if pop A c (u.1 - u.2) then (1 : ℝ) else 0)) * (A.card : ℝ) +
        (A.card : ℝ) ^ 2 * ((c / 2) * (A.card : ℝ)) := by
    calc ∑ u ∈ A ×ˢ A, (r A (u.1 - u.2) : ℝ)
        ≤ ∑ u ∈ A ×ˢ A, ((if pop A c (u.1 - u.2) then (1 : ℝ) else 0) * (A.card : ℝ) +
            (c / 2) * (A.card : ℝ)) := sum_le_sum fun u _ => h2 u
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, card_product,
            nsmul_eq_mul]
          push_cast
          ring
  have h4 : ∑ u ∈ A ×ˢ A, (if pop A c (u.1 - u.2) then (1 : ℝ) else 0) =
      ∑ v ∈ A, ∑ a ∈ A, (if pop A c (a - v) then (1 : ℝ) else 0) := by
    rw [Finset.sum_product_right]
  rw [h4] at h3
  have hn' : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have h5 : (A.card : ℝ) * ((c / 2) * (A.card : ℝ) ^ 2) ≤
      (A.card : ℝ) * ∑ v ∈ A, ∑ a ∈ A, (if pop A c (a - v) then (1 : ℝ) else 0) := by
    nlinarith
  exact le_of_mul_le_mul_left h5 hn'
def com {α : Type} (A : Finset α) (P : α → α → Prop) (a b : α) : ℕ :=
  (A.filter (fun x => P a x ∧ P b x)).card
theorem com_symm {α : Type} (A : Finset α) (P : α → α → Prop) (a b : α) :
    com A P a b = com A P b a := by
  unfold com
  congr 1
  ext x
  simp only [mem_filter]
  tauto
theorem drc {α : Type} (A : Finset α) (hA : A.Nonempty) (P : α → α → Prop) (c : ℝ) (hc : 0 < c)
    (hE : (c / 2) * (A.card : ℝ) ^ 2 ≤ ∑ v ∈ A, ∑ a ∈ A, (if P a v then (1 : ℝ) else 0)) :
    ∃ (A' : Finset α) (m : ℝ), A' ⊆ A ∧ 0 < m ∧ c ^ 2 * (A.card : ℝ) ^ 2 / 8 ≤ m ^ 2 ∧
      3 * m / 4 ≤ (A'.card : ℝ) ∧
      ∀ a ∈ A', ∀ b ∈ A', (m / 2) * ((c ^ 2 / 128) * (A.card : ℝ)) ^ 2 ≤
        ∑ a' ∈ A, (com A P a a' : ℝ) * (com A P a' b : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  set n : ℝ := (A.card : ℝ) with hndef
  set δ : ℝ := c ^ 2 / 128 with hδ
  have hδ0 : 0 < δ := by positivity
  have hdeg : ∀ v, ∑ a ∈ A, (if P a v then (1 : ℝ) else 0) = ((A.filter (fun a => P a v)).card : ℝ) :=
    fun v => by rw [Finset.sum_boole]
  simp only [hdeg] at hE
  have hCS : (∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ)) ^ 2 ≤
      n * ∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsq : c ^ 2 * n ^ 3 / 4 ≤ ∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ) ^ 2 := by
    have h1 : ((c / 2) * n ^ 2) ^ 2 ≤ (∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE 2
    have h2 : n * (c ^ 2 * n ^ 3 / 4) ≤
        n * ∑ v ∈ A, ((A.filter (fun a => P a v)).card : ℝ) ^ 2 := by
      calc n * (c ^ 2 * n ^ 3 / 4) = ((c / 2) * n ^ 2) ^ 2 := by ring
        _ ≤ _ := h1.trans hCS
    exact le_of_mul_le_mul_left h2 hn
  have hbadsum : ∑ v ∈ A, ∑ a ∈ A, ∑ b ∈ A,
      (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) ≤ n ^ 2 * (δ * n) := by
    calc ∑ v ∈ A, ∑ a ∈ A, ∑ b ∈ A,
          (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0)
        = ∑ a ∈ A, ∑ b ∈ A, ∑ v ∈ A,
          (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun a _ => Finset.sum_comm
      _ ≤ ∑ a ∈ A, ∑ b ∈ A, δ * n := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          by_cases hb : (com A P a b : ℝ) < δ * n
          · have : ∑ v ∈ A, (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) =
                (com A P a b : ℝ) := by
              rw [Finset.sum_boole]
              unfold com
              congr 2
              ext x
              simp only [mem_filter]
              tauto
            rw [this]
            exact hb.le
          · have : ∑ v ∈ A, (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) =
                0 := by
              refine Finset.sum_eq_zero fun v _ => if_neg ?_
              tauto
            rw [this]
            positivity
      _ = n ^ 2 * (δ * n) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hsel : ∑ v ∈ A, c ^ 2 * n ^ 2 / 8 ≤ ∑ v ∈ A,
      (((A.filter (fun a => P a v)).card : ℝ) ^ 2 - 16 * ∑ a ∈ A, ∑ b ∈ A,
        (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have : n * (c ^ 2 * n ^ 2 / 8) = c ^ 2 * n ^ 3 / 4 - 16 * (n ^ 2 * (δ * n)) := by
      rw [hδ]
      ring
    rw [← hndef, this]
    linarith
  obtain ⟨v, hv, hvsel⟩ := Finset.exists_le_of_sum_le hA hsel
  set N := A.filter (fun a => P a v) with hN
  set m : ℝ := (N.card : ℝ) with hm
  have hB0 : 0 ≤ ∑ a ∈ A, ∑ b ∈ A,
      (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => by split_ifs <;> norm_num
  have hm2 : c ^ 2 * n ^ 2 / 8 ≤ m ^ 2 := by linarith
  have hmpos : 0 < m := by
    have : 0 < m ^ 2 := lt_of_lt_of_le (by positivity) hm2
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    rcases hm0.eq_or_lt with h | h
    · rw [← h] at this
      norm_num at this
    · exact h
  have hBm : ∑ a ∈ A, ∑ b ∈ A,
      (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) ≤ m ^ 2 / 16 := by
    have : (0 : ℝ) ≤ c ^ 2 * n ^ 2 / 8 := by positivity
    linarith
  have hcnt : ∀ a, ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) =
      ∑ b ∈ A, (if P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) := by
    intro a
    rw [Finset.sum_boole, hN, Finset.filter_filter]
  have hBsum : ∑ a ∈ N, ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) =
      ∑ a ∈ A, ∑ b ∈ A,
        (if P a v ∧ P b v ∧ (com A P a b : ℝ) < δ * n then (1 : ℝ) else 0) := by
    rw [hN, Finset.sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : P a v
    · rw [if_pos ha, ← hN, hcnt]
      refine sum_congr rfl fun b _ => ?_
      simp only [ha, true_and]
    · rw [if_neg ha]
      symm
      refine Finset.sum_eq_zero fun b _ => if_neg ?_
      tauto
  set A' := N.filter (fun a => 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)
    with hA'
  have hcompl : ((N.filter (fun a =>
      ¬ 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) ≤ m / 4 := by
    have h1 : ((N.filter (fun a =>
        ¬ 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) * (m / 4) ≤
        m ^ 2 / 16 := by
      calc ((N.filter (fun a =>
            ¬ 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) * (m / 4)
          = (N.filter (fun a =>
            ¬ 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card • (m / 4) := by
            rw [nsmul_eq_mul]
        _ ≤ ∑ a ∈ N.filter (fun a =>
            ¬ 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m),
              ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) :=
            Finset.card_nsmul_le_sum _ _ _ fun a ha => by
              have := not_le.mp (mem_filter.mp ha).2
              linarith
        _ ≤ ∑ a ∈ N, ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun a _ _ => Nat.cast_nonneg _)
        _ ≤ m ^ 2 / 16 := by rw [hBsum]; exact hBm
    have h2 : (m / 4) * ((N.filter (fun a =>
        ¬ 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) ≤
        (m / 4) * (m / 4) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hA'card : 3 * m / 4 ≤ (A'.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := N)
      (fun a => 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)
    have h' : (A'.card : ℝ) + ((N.filter (fun a =>
        ¬ 4 * ((N.filter (fun b => (com A P a b : ℝ) < δ * n)).card : ℝ) ≤ m)).card : ℝ) = m := by
      exact (Nat.cast_add _ _).symm.trans (congrArg Nat.cast h)
    linarith
  refine ⟨A', m, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hmpos, hm2,
    hA'card, ?_⟩
  intro a ha b hb
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  have hcover : N ⊆ (N.filter (fun a' => ¬ (com A P a a' : ℝ) < δ * n ∧
      ¬ (com A P a' b : ℝ) < δ * n)) ∪ (N.filter (fun b' => (com A P a b' : ℝ) < δ * n) ∪
        N.filter (fun b' => (com A P b b' : ℝ) < δ * n)) := by
    intro x hx
    simp only [mem_union, mem_filter, hx, true_and]
    rw [com_symm A P b x]
    tauto
  have hmid : m / 2 ≤ ((N.filter (fun a' => ¬ (com A P a a' : ℝ) < δ * n ∧
      ¬ (com A P a' b : ℝ) < δ * n)).card : ℝ) := by
    have h1 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h2 : m ≤ ((N.filter (fun a' => ¬ (com A P a a' : ℝ) < δ * n ∧
        ¬ (com A P a' b : ℝ) < δ * n)).card : ℝ) +
        (((N.filter (fun b' => (com A P a b' : ℝ) < δ * n)).card : ℝ) +
          ((N.filter (fun b' => (com A P b b' : ℝ) < δ * n)).card : ℝ)) := by
      rw [hm]
      exact_mod_cast h1
    linarith
  calc (m / 2) * (δ * n) ^ 2
      ≤ ((N.filter (fun a' => ¬ (com A P a a' : ℝ) < δ * n ∧
          ¬ (com A P a' b : ℝ) < δ * n)).card : ℝ) * (δ * n) ^ 2 :=
        mul_le_mul_of_nonneg_right hmid (by positivity)
    _ = (N.filter (fun a' => ¬ (com A P a a' : ℝ) < δ * n ∧
          ¬ (com A P a' b : ℝ) < δ * n)).card • (δ * n) ^ 2 := by rw [nsmul_eq_mul]
    _ ≤ ∑ a' ∈ N.filter (fun a' => ¬ (com A P a a' : ℝ) < δ * n ∧
          ¬ (com A P a' b : ℝ) < δ * n), (com A P a a' : ℝ) * (com A P a' b : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun x hx => by
          have h := (mem_filter.mp hx).2
          have h1 := not_lt.mp h.1
          have h2 := not_lt.mp h.2
          have h0 : 0 ≤ δ * n := by positivity
          calc (δ * n) ^ 2 = (δ * n) * (δ * n) := by ring
            _ ≤ (com A P a x : ℝ) * (com A P x b : ℝ) := mul_le_mul h1 h2 h0 (h0.trans h1)
    _ ≤ ∑ a' ∈ A, (com A P a a' : ℝ) * (com A P a' b : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          (fun x _ _ => by positivity)
def w (A : Finset G) (q : G × G × G × G) : ℝ :=
  (r A q.1 : ℝ) * ((r A q.2.1 : ℝ) * ((r A q.2.2.1 : ℝ) * (r A q.2.2.2 : ℝ)))
theorem w_nonneg (A : Finset G) (q : G × G × G × G) : 0 ≤ w A q := by
  unfold w
  positivity
theorem w_total (A : Finset G) :
    ∑ q ∈ Dset A ×ˢ (Dset A ×ˢ (Dset A ×ˢ Dset A)), w A q = ((A.card : ℝ) ^ 2) ^ 4 := by
  have h : ∑ x ∈ Dset A, (r A x : ℝ) = (A.card : ℝ) ^ 2 := by exact_mod_cast sum_r A
  simp only [w, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, h]
  ring
theorem fiber_le (A : Finset G) (S : Finset G) :
    ∑ d ∈ S, ∑ q ∈ (Dset A ×ˢ (Dset A ×ˢ (Dset A ×ˢ Dset A))).filter
      (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d), w A q ≤ ((A.card : ℝ) ^ 2) ^ 4 := by
  rw [← w_total A]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_le_sum fun q _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact w_nonneg A q
theorem half_step (A : Finset G) (c : ℝ) (hc : 0 < c) (a b : G) :
    (com A (fun a x => pop A c (a - x)) a b : ℝ) * ((c / 2) * (A.card : ℝ)) ^ 2 ≤
      ∑ x ∈ A, (r A (a - x) : ℝ) * (r A (b - x) : ℝ) := by
  have hK : (0 : ℝ) ≤ (c / 2) * (A.card : ℝ) := by positivity
  unfold com
  calc ((A.filter (fun x => pop A c (a - x) ∧ pop A c (b - x))).card : ℝ) *
        ((c / 2) * (A.card : ℝ)) ^ 2
      = (A.filter (fun x => pop A c (a - x) ∧ pop A c (b - x))).card •
          ((c / 2) * (A.card : ℝ)) ^ 2 := by rw [nsmul_eq_mul]
    _ ≤ ∑ x ∈ A.filter (fun x => pop A c (a - x) ∧ pop A c (b - x)),
          (r A (a - x) : ℝ) * (r A (b - x) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun x hx => by
          have h := (mem_filter.mp hx).2
          have h1 : (c / 2) * (A.card : ℝ) ≤ (r A (a - x) : ℝ) := h.1
          have h2 : (c / 2) * (A.card : ℝ) ≤ (r A (b - x) : ℝ) := h.2
          calc ((c / 2) * (A.card : ℝ)) ^ 2 = ((c / 2) * (A.card : ℝ)) * ((c / 2) * (A.card : ℝ)) := by
                ring
            _ ≤ _ := mul_le_mul h1 h2 hK (hK.trans h1)
    _ ≤ ∑ x ∈ A, (r A (a - x) : ℝ) * (r A (b - x) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => by positivity)
theorem path (A : Finset G) (c : ℝ) (hc : 0 < c) (a b : G) (ha : a ∈ A) (hb : b ∈ A) :
    (∑ a' ∈ A, (com A (fun a x => pop A c (a - x)) a a' : ℝ) *
        (com A (fun a x => pop A c (a - x)) a' b : ℝ)) * ((c / 2) * (A.card : ℝ)) ^ 4 ≤
      ∑ q ∈ (Dset A ×ˢ (Dset A ×ˢ (Dset A ×ˢ Dset A))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a - b), w A q := by
  have hmemD : ∀ u ∈ A, ∀ v ∈ A, u - v ∈ Dset A := fun u hu v hv =>
    mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
  calc (∑ a' ∈ A, (com A (fun a x => pop A c (a - x)) a a' : ℝ) *
        (com A (fun a x => pop A c (a - x)) a' b : ℝ)) * ((c / 2) * (A.card : ℝ)) ^ 4
      = ∑ a' ∈ A, ((com A (fun a x => pop A c (a - x)) a a' : ℝ) * ((c / 2) * (A.card : ℝ)) ^ 2) *
          ((com A (fun a x => pop A c (a - x)) a' b : ℝ) * ((c / 2) * (A.card : ℝ)) ^ 2) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun a' _ => by ring
    _ ≤ ∑ a' ∈ A, (∑ x ∈ A, (r A (a - x) : ℝ) * (r A (a' - x) : ℝ)) *
          (∑ y ∈ A, (r A (a' - y) : ℝ) * (r A (b - y) : ℝ)) :=
        sum_le_sum fun a' _ => mul_le_mul (half_step A c hc a a') (half_step A c hc a' b)
          (by positivity) (sum_nonneg fun x _ => by positivity)
    _ = ∑ t ∈ A ×ˢ (A ×ˢ A), w A (a - t.2.1, t.1 - t.2.1, t.1 - t.2.2, b - t.2.2) := by
        simp only [Finset.sum_product, w, Finset.sum_mul_sum]
        exact sum_congr rfl fun a' _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = ∑ q ∈ (A ×ˢ (A ×ˢ A)).image
          (fun t : G × G × G => (a - t.2.1, t.1 - t.2.1, t.1 - t.2.2, b - t.2.2)), w A q := by
        rw [Finset.sum_image]
        intro t _ t' _ h
        simp only [Prod.mk.injEq] at h
        have h1 : t.2.1 = t'.2.1 := sub_right_injective h.1
        have h2 : t.1 = t'.1 := by
          have := h.2.1
          rw [h1] at this
          exact sub_left_injective this
        have h3 : t.2.2 = t'.2.2 := sub_right_injective h.2.2.2
        exact Prod.ext h2 (Prod.ext h1 h3)
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => w_nonneg A q)
        intro q hq
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
        have h1 := mem_product.mp ht
        have h2 := mem_product.mp h1.2
        refine mem_filter.mpr ⟨?_, ?_⟩
        · exact mem_product.mpr ⟨hmemD a ha _ h2.1, mem_product.mpr ⟨hmemD _ h1.1 _ h2.1,
            mem_product.mpr ⟨hmemD _ h1.1 _ h2.2, hmemD b hb _ h2.2⟩⟩⟩
        · simp only
          abel
theorem bsg (A : Finset G) (c : ℝ) (hA : A.Nonempty) (hc : 0 < c) (hc1 : c ≤ 1)
    (hE : c * (A.card : ℝ) ^ 3 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  obtain ⟨A', m, hsub, hm, hm2, hcard, hpath⟩ :=
    drc A hA (fun a x => pop A c (a - x)) c hc (edges A hA c hc hE)
  have hmn : c * (A.card : ℝ) / 3 ≤ m := by
    by_contra h
    have h' := not_le.mp h
    have : m ^ 2 < (c * (A.card : ℝ) / 3) ^ 2 := pow_lt_pow_left₀ h' hm.le (by norm_num)
    nlinarith [sq_nonneg (c * (A.card : ℝ))]
  refine ⟨A', hsub, by nlinarith, ?_⟩
  have hL : ∀ d ∈ (A' ×ˢ A').image (fun q => q.1 - q.2),
      (m / 2) * ((c ^ 2 / 128) * (A.card : ℝ)) ^ 2 * ((c / 2) * (A.card : ℝ)) ^ 4 ≤
      ∑ q ∈ (Dset A ×ˢ (Dset A ×ˢ (Dset A ×ˢ Dset A))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d), w A q := by
    intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    have hu' := mem_product.mp hu
    refine le_trans ?_ (path A c hc u.1 u.2 (hsub hu'.1) (hsub hu'.2))
    exact mul_le_mul_of_nonneg_right (hpath u.1 hu'.1 u.2 hu'.2) (by positivity)
  have hS : (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) *
      ((m / 2) * ((c ^ 2 / 128) * (A.card : ℝ)) ^ 2 * ((c / 2) * (A.card : ℝ)) ^ 4) ≤
      ((A.card : ℝ) ^ 2) ^ 4 := by
    refine le_trans ?_ (fiber_le A ((A' ×ˢ A').image (fun q => q.1 - q.2)))
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hL
  set n : ℝ := (A.card : ℝ)
  set s : ℝ := (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have h1 : s * m * c ^ 8 ≤ 2 ^ 19 * n ^ 2 := by
    have e : s * ((m / 2) * ((c ^ 2 / 128) * n) ^ 2 * ((c / 2) * n) ^ 4) =
        (s * m * c ^ 8) * (n ^ 6 / 2 ^ 19) := by ring
    rw [e] at hS
    have e2 : (n ^ 2) ^ 4 = (2 ^ 19 * n ^ 2) * (n ^ 6 / 2 ^ 19) := by ring
    rw [e2] at hS
    exact le_of_mul_le_mul_right hS (by positivity)
  have h2 : m * (s * c ^ 10) ≤ m * (2 ^ 22 * m) := by
    have : s * m * c ^ 8 * c ^ 2 ≤ 2 ^ 19 * n ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  have h3 : s * c ^ 10 ≤ 2 ^ 22 * m := le_of_mul_le_mul_left h2 hm
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith
end
end OMA.BSG
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro G _ _ A c hA hc hc1 hE
  exact OMA.BSG.bsg A c hA hc hc1 hE
