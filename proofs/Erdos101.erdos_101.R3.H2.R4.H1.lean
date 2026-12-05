import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4
import Mathlib

/-!
# Pre-verified proof of PR #41081 H1 (`Erdos101.erdos_101.R3.H2.R4.H1`)
Credit: @DPS0340
-/

namespace Scratch41081H1

open EuclideanGeometry
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem line_bipartition_sampling :
    ∀ U : Finset ℝ², ∀ LB : Finset (AffineSubspace ℝ ℝ²),
      (∀ M ∈ LB, (U.filter (fun p => p ∈ M)).card ≤ 2) →
      (∀ p ∈ U, ∃ L1 ∈ LB, ∃ L2 ∈ LB, L1 ≠ L2 ∧ p ∈ L1 ∧ p ∈ L2) →
      ∃ M0 M1 : Finset (AffineSubspace ℝ ℝ²),
        M0 ⊆ LB ∧ M1 ⊆ LB ∧ Disjoint M0 M1 ∧
        (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
          16 * (linesWithPointsFor 4
            ((U.filter (fun p => (∃ L0 ∈ M0, p ∈ L0) ∧ (∃ L1 ∈ M1, p ∈ L1)) : Finset ℝ²) : Set ℝ²)).ncard := by
  intro U LB hLB2 hcov
  let hfin := four_lines_finite U
  let A := hfin.toFinset
  have hAncard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  let M0 (c : LB → Bool) : Finset (AffineSubspace ℝ ℝ²) :=
    LB.attach.filter (fun x => c x = false) |>.image Subtype.val
  let M1 (c : LB → Bool) : Finset (AffineSubspace ℝ ℝ²) :=
    LB.attach.filter (fun x => c x = true) |>.image Subtype.val
  let U' (c : LB → Bool) : Finset ℝ² :=
    U.filter (fun p => (∃ L0 ∈ M0 c, p ∈ L0) ∧ (∃ L1 ∈ M1 c, p ∈ L1))
  let surv (L : AffineSubspace ℝ ℝ²) (c : LB → Bool) : Prop :=
    ∀ p ∈ U, p ∈ L → p ∈ U' c
  have hM0_sub (c : LB → Bool) : M0 c ⊆ LB := by
    rintro M hM
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hM
    exact x.2
  have hM1_sub (c : LB → Bool) : M1 c ⊆ LB := by
    rintro M hM
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hM
    exact x.2
  have hDisj (c : LB → Bool) : Disjoint (M0 c) (M1 c) := by
    rw [Finset.disjoint_left]
    intro M h0 h1
    obtain ⟨x0, hx0, he0⟩ := Finset.mem_image.mp h0
    obtain ⟨x1, hx1, he1⟩ := Finset.mem_image.mp h1
    have hx : x0 = x1 := Subtype.ext (he0.trans he1.symm)
    subst hx
    have c0 := (Finset.mem_filter.mp hx0).2
    have c1 := (Finset.mem_filter.mp hx1).2
    rw [c0] at c1
    exact Bool.false_ne_true c1
  have hLine_mem (c : LB → Bool) {L : AffineSubspace ℝ ℝ²} (hLA : L ∈ A) (hs : surv L c) :
      L ∈ linesWithPointsFor 4 ((U' c : Finset ℝ²) : Set ℝ²) := by
    have hL4 : L ∈ linesWithPointsFor 4 (U : Set ℝ²) := hfin.mem_toFinset.mp hLA
    have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := four_points hL4
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
      (show 1 < (U.filter (fun p => p ∈ L)).card by omega)
    obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqU, hqL⟩ := Finset.mem_filter.mp hq
    refine ⟨⟨p, hs p hpU hpL, q, hs q hqU hqL, hpq, line_through hL4 hpL hqL hpq⟩, ?_⟩
    have heq : (L : Set ℝ²) ∩ ((U' c : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe]
      constructor
      · rintro ⟨hxL, hxU'⟩; exact ⟨hxL, (Finset.mem_filter.mp hxU').1⟩
      · rintro ⟨hxL, hxU⟩; exact ⟨hxL, hs x hxU hxL⟩
    rw [heq]
    exact hL4.2
  have hPerLine : ∀ L ∈ A,
      Fintype.card (LB → Bool) ≤ 16 * (Finset.univ.filter (fun c : LB → Bool => surv L c)).card := by
    intro L hLA
    have hL4 : L ∈ linesWithPointsFor 4 (U : Set ℝ²) := hfin.mem_toFinset.mp hLA
    let PL := U.filter (fun p => p ∈ L)
    have hPL4 : Fintype.card PL = 4 := by
      rw [Fintype.card_coe]; exact four_points hL4
    let e4 : Fin 4 ≃ PL := (Fintype.equivOfCardEq hPL4).symm
    let pt (i : Fin 4) : ℝ² := (e4 i).1
    have hptU (i : Fin 4) : pt i ∈ U := (Finset.mem_filter.mp (e4 i).2).1
    have hptL (i : Fin 4) : pt i ∈ L := (Finset.mem_filter.mp (e4 i).2).2
    have hpt_inj : Function.Injective pt := fun i j hij => e4.injective (Subtype.ext hij)
    let l0 (i : Fin 4) : LB := ⟨(hcov (pt i) (hptU i)).choose, (hcov (pt i) (hptU i)).choose_spec.1⟩
    let l1 (i : Fin 4) : LB :=
      ⟨(hcov (pt i) (hptU i)).choose_spec.2.choose,
       (hcov (pt i) (hptU i)).choose_spec.2.choose_spec.1⟩
    have hl_ne (i : Fin 4) : l0 i ≠ l1 i := fun h =>
      (hcov (pt i) (hptU i)).choose_spec.2.choose_spec.2.1 (congrArg Subtype.val h)
    have hpt_l0 (i : Fin 4) : pt i ∈ (l0 i).1 :=
      (hcov (pt i) (hptU i)).choose_spec.2.choose_spec.2.2.1
    have hpt_l1 (i : Fin 4) : pt i ∈ (l1 i).1 :=
      (hcov (pt i) (hptU i)).choose_spec.2.choose_spec.2.2.2
    let g : Fin 4 × Bool → LB := fun ⟨i, b⟩ => if b then l1 i else l0 i
    have hpt_g (i : Fin 4) (b : Bool) : pt i ∈ (g (i, b)).1 := by
      cases b <;> simp [g, hpt_l0, hpt_l1]
    have hg_inj : Function.Injective g := by
      rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hgeq
      by_cases hij : i = j
      · subst hij
        cases b₁ <;> cases b₂
        · rfl
        · exact (hl_ne i hgeq).elim
        · exact (hl_ne i hgeq.symm).elim
        · rfl
      · exfalso
        let M := (g (i, b₁)).1
        have hMLB : M ∈ LB := (g (i, b₁)).2
        have hpiM : pt i ∈ M := hpt_g i b₁
        have hpjM : pt j ∈ M := by
          rw [show M = (g (j, b₂)).1 from congrArg Subtype.val hgeq]
          exact hpt_g j b₂
        have hne_pt : pt i ≠ pt j := fun h => hij (hpt_inj h)
        have hLeq : line[ℝ, pt i, pt j] = L := line_through hL4 (hptL i) (hptL j) hne_pt
        have hL_le_M : L ≤ M := by
          rw [← hLeq]
          refine affineSpan_le.mpr ?_
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx
          · exact hpiM
          · rw [Set.mem_singleton_iff.mp hx]; exact hpjM
        have hsub4 : U.filter (fun p => p ∈ L) ⊆ U.filter (fun p => p ∈ M) := fun p hp =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hL_le_M (Finset.mem_filter.mp hp).2⟩
        have h4le2 : 4 ≤ 2 := by
          calc 4 = (U.filter (fun p => p ∈ L)).card := (four_points hL4).symm
            _ ≤ (U.filter (fun p => p ∈ M)).card := Finset.card_le_card hsub4
            _ ≤ 2 := hLB2 M hMLB
        omega
    let fixup (c : LB → Bool) : LB → Bool := fun x =>
      if h : ∃ i : Fin 4, x = g (i, true) then
        !(c (g (h.choose, false)))
      else c x
    have hfix_false (c : LB → Bool) (i : Fin 4) : fixup c (l0 i) = c (l0 i) := by
      have hno : ¬ ∃ j : Fin 4, l0 i = g (j, true) := by
        rintro ⟨j, hj⟩
        have hpair := @hg_inj (i, false) (j, true) hj
        exact Bool.false_ne_true (Prod.mk.inj hpair).2
      simp [fixup, hno]
    have hfix_true (c : LB → Bool) (i : Fin 4) : fixup c (l1 i) = !(c (l0 i)) := by
      have hyes : ∃ j : Fin 4, l1 i = g (j, true) := ⟨i, rfl⟩
      have hch : hyes.choose = i :=
        (Prod.mk.inj (@hg_inj (hyes.choose, true) (i, true) hyes.choose_spec.symm)).1
      simp only [fixup, dif_pos hyes, hch]
      rfl
    have hfix_surv (c : LB → Bool) : surv L (fixup c) := by
      intro p hpU hpL
      let i : Fin 4 := e4.symm ⟨p, Finset.mem_filter.mpr ⟨hpU, hpL⟩⟩
      have hpti : pt i = p := by
        change (e4 (e4.symm ⟨p, _⟩)).1 = p
        rw [Equiv.apply_symm_apply]
      refine Finset.mem_filter.mpr ⟨hpU, ?_⟩
      cases hc : c (l0 i)
      · refine ⟨⟨(l0 i).1, Finset.mem_image.mpr ⟨l0 i, Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, by rw [hfix_false, hc]⟩, rfl⟩, hpti ▸ hpt_l0 i⟩,
          ⟨(l1 i).1, Finset.mem_image.mpr ⟨l1 i, Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, by rw [hfix_true, hc]; rfl⟩, rfl⟩, hpti ▸ hpt_l1 i⟩⟩
      · refine ⟨⟨(l1 i).1, Finset.mem_image.mpr ⟨l1 i, Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, by rw [hfix_true, hc]; rfl⟩, rfl⟩, hpti ▸ hpt_l1 i⟩,
          ⟨(l0 i).1, Finset.mem_image.mpr ⟨l0 i, Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, by rw [hfix_false, hc]⟩, rfl⟩, hpti ▸ hpt_l0 i⟩⟩
    let Good := Finset.univ.filter (fun c : LB → Bool => surv L c)
    let Φ : (LB → Bool) → (LB → Bool) × (Fin 4 → Bool) :=
      fun c => (fixup c, fun i => c (l1 i))
    have hΦ_maps : ∀ c ∈ (Finset.univ : Finset (LB → Bool)),
        Φ c ∈ Good ×ˢ (Finset.univ : Finset (Fin 4 → Bool)) := by
      intro c _
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix_surv c⟩, Finset.mem_univ _⟩
    have hΦ_inj : Set.InjOn Φ ↑(Finset.univ : Finset (LB → Bool)) := by
      intro c₁ _ c₂ _ heq
      obtain ⟨hfix_eq, hbits_eq⟩ := Prod.mk.inj heq
      funext x
      by_cases hx : ∃ i : Fin 4, x = g (i, true)
      · obtain ⟨i, rfl⟩ := hx
        exact congrFun hbits_eq i
      · have e1 : fixup c₁ x = c₁ x := by simp [fixup, hx]
        have e2 : fixup c₂ x = c₂ x := by simp [fixup, hx]
        rw [← e1, ← e2]
        exact congrFun hfix_eq x
    have hcard_le := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
    have h16 : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by decide
    rw [Finset.card_univ, Finset.card_product, h16, mul_comm] at hcard_le
    exact hcard_le
  have hSum : Fintype.card (LB → Bool) * A.card ≤
      16 * ∑ c : LB → Bool, (A.filter (fun L => surv L c)).card := by
    have hswap : (∑ L ∈ A, (Finset.univ.filter (fun c : LB → Bool => surv L c)).card) =
        ∑ c ∈ (Finset.univ : Finset (LB → Bool)), (A.filter (fun L => surv L c)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L c => surv L c)
    calc Fintype.card (LB → Bool) * A.card
        = ∑ _L ∈ A, Fintype.card (LB → Bool) := by simp [mul_comm]
      _ ≤ ∑ L ∈ A, 16 * (Finset.univ.filter (fun c : LB → Bool => surv L c)).card :=
          Finset.sum_le_sum hPerLine
      _ = 16 * ∑ L ∈ A, (Finset.univ.filter (fun c : LB → Bool => surv L c)).card :=
          (Finset.mul_sum ..).symm
      _ = 16 * ∑ c : LB → Bool, (A.filter (fun L => surv L c)).card := by rw [hswap]
  obtain ⟨c₀, -, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (LB → Bool))
    (fun c => (A.filter (fun L => surv L c)).card) ⟨fun _ => false, Finset.mem_univ _⟩
  have hSum_le : ∑ c : LB → Bool, (A.filter (fun L => surv L c)).card ≤
      Fintype.card (LB → Bool) * (A.filter (fun L => surv L c₀)).card := by
    calc ∑ c ∈ Finset.univ, (A.filter (fun L => surv L c)).card
        ≤ ∑ _c ∈ (Finset.univ : Finset (LB → Bool)), (A.filter (fun L => surv L c₀)).card :=
          Finset.sum_le_sum fun c hc => hc₀_max c hc
      _ = Fintype.card (LB → Bool) * (A.filter (fun L => surv L c₀)).card := by simp
  have hpos : 0 < Fintype.card (LB → Bool) := Fintype.card_pos
  have hA_le : A.card ≤ 16 * (A.filter (fun L => surv L c₀)).card := by
    have hmul : Fintype.card (LB → Bool) * A.card ≤
        Fintype.card (LB → Bool) * (16 * (A.filter (fun L => surv L c₀)).card) := by
      calc Fintype.card (LB → Bool) * A.card
          ≤ 16 * (Fintype.card (LB → Bool) * (A.filter (fun L => surv L c₀)).card) :=
            hSum.trans (Nat.mul_le_mul_left 16 hSum_le)
        _ = Fintype.card (LB → Bool) * (16 * (A.filter (fun L => surv L c₀)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hSurv_le : (A.filter (fun L => surv L c₀)).card ≤
      (linesWithPointsFor 4 ((U' c₀ : Finset ℝ²) : Set ℝ²)).ncard := by
    let hfin' := four_lines_finite (U' c₀)
    rw [Set.ncard_eq_toFinset_card _ hfin']
    refine Finset.card_le_card fun L hL => ?_
    obtain ⟨hLA, hsL⟩ := Finset.mem_filter.mp hL
    exact hfin'.mem_toFinset.mpr (hLine_mem c₀ hLA hsL)
  refine ⟨M0 c₀, M1 c₀, hM0_sub c₀, hM1_sub c₀, hDisj c₀, ?_⟩
  rw [hAncard]
  exact hA_le.trans (Nat.mul_le_mul_left 16 hSurv_le)

end Scratch41081H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4.H1 := Scratch41081H1.line_bipartition_sampling
