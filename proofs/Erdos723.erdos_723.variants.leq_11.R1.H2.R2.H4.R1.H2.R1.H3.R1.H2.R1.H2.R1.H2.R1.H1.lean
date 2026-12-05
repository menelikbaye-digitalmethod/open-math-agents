import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

/-! Forced unique three-secant through point 0 and its eight zero-heavy exterior points
in the two four-support weight-19 layouts. -/

namespace Erdos723FourSupT0

open Finset

private def D_of (i : Fin 2) (p : Fin 19) : Finset (Fin 6) :=
  (((([[[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[4,5],[0],[0],[1],[1],[2],[2],[3],[3],[]],
       [[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],[0],[0],[1],[1],[2],[2],[3],[3],[4],[5]]] :
      List (List (List (Fin 6))))[i.val]!)[p.val]!).toFinset)

private def E_of (i : Fin 2) (q : Fin 92) : Finset (Fin 6) :=
  let double := i = 1
  let blocks := (List.finRange 6).flatMap fun a => List.replicate (if double ∧ 4 ≤ a.val then 5 else 6) [a]
  (((if double then [[4,5]] else []) ++ blocks)[q.val]!).toFinset

private lemma D0_card (i : Fin 2) : (D_of i 0).card = 4 := by
  fin_cases i <;> decide

private lemma D_disj_iff (i : Fin 2) (p : Fin 19) :
    Disjoint (D_of i 0) (D_of i p) ↔ p = (if i = 0 then 9 else 17) ∨ p = 18 := by
  fin_cases i <;> revert p <;> decide

private lemma D_union_univ (i : Fin 2) :
    D_of i 0 ∪ D_of i (if i = 0 then 9 else 17) ∪ D_of i 18 = univ := by
  fin_cases i <;> decide

private lemma E_empty_iff (i : Fin 2) (q : Fin 92) :
    E_of i q = ∅ ↔ (if i = 0 then 36 else 35) ≤ q.val := by
  fin_cases i <;> revert q <;> decide

private lemma win_card (i : Fin 2) :
    (univ.filter fun q : Fin 92 => (if i = 0 then 36 else 35) ≤ q.val ∧ q.val < (if i = 0 then 44 else 43)).card = 8 := by
  fin_cases i <;> decide

private lemma triple_card (i : Fin 2) :
    ({0, (if i = 0 then (9 : Fin 19) else 17), 18} : Finset (Fin 19)).card = 3 := by
  fin_cases i <;> decide

private lemma card_filter_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (univ.filter P).card =
      (univ.filter fun a : α => P (.inl a)).card + (univ.filter fun b : β => P (.inr b)).card := by
  have hU : (univ : Finset (α ⊕ β)) = (univ : Finset α).disjSum (univ : Finset β) := by
    ext x; cases x <;> simp
  rw [hU]
  have hF : ((univ : Finset α).disjSum (univ : Finset β)).filter P =
      (univ.filter fun a : α => P (.inl a)).disjSum (univ.filter fun b : β => P (.inr b)) := by
    ext x; cases x <;> simp
  rw [hF, Finset.card_disjSum]

private lemma exists_perm_subset {α : Type} [Fintype α] [DecidableEq α]
    (Tail A B : Finset α) (hA : A ⊆ Tail) (hB : B ⊆ Tail) (hcard : A.card = B.card) :
    ∃ ε : Equiv.Perm α, (∀ x, x ∉ Tail → ε x = x) ∧ (∀ x, x ∈ Tail → ε x ∈ Tail) ∧ (∀ x, ε x ∈ B ↔ x ∈ A) := by
  classical
  have h1 : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ B} := by
    simp [Fintype.card_coe, hcard]
  have h2 : Fintype.card {x // x ∈ Tail \ A} = Fintype.card {x // x ∈ Tail \ B} := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB, hcard]
  let e1 : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq h1
  let e2 : {x // x ∈ Tail \ A} ≃ {x // x ∈ Tail \ B} := Fintype.equivOfCardEq h2
  let f : α → α := fun x =>
    if hxA : x ∈ A then (e1 ⟨x, hxA⟩).val
    else if hxT : x ∈ Tail then (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val
    else x
  let g : α → α := fun y =>
    if hyB : y ∈ B then (e1.symm ⟨y, hyB⟩).val
    else if hyT : y ∈ Tail then (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).val
    else y
  have hfg : Function.LeftInverse g f := by
    intro x
    by_cases hxA : x ∈ A
    · have hf : f x = (e1 ⟨x, hxA⟩).val := dif_pos hxA
      have hmem : (e1 ⟨x, hxA⟩).val ∈ B := (e1 ⟨x, hxA⟩).property
      rw [hf]
      simp [g, hmem]
    · by_cases hxT : x ∈ Tail
      · have hf : f x = (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val := by simp [f, hxA, hxT]
        have hmem := (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).property
        have hnotB : (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val ∉ B := (mem_sdiff.mp hmem).2
        have hinT : (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val ∈ Tail := (mem_sdiff.mp hmem).1
        rw [hf]
        simp [g, hnotB, hinT]
      · have hf : f x = x := by simp [f, hxA, hxT]
        have hnotB : x ∉ B := fun h => hxT (hB h)
        rw [hf]
        simp [g, hnotB, hxT]
  have hgf : Function.RightInverse g f := by
    intro y
    by_cases hyB : y ∈ B
    · have hg : g y = (e1.symm ⟨y, hyB⟩).val := dif_pos hyB
      have hmem : (e1.symm ⟨y, hyB⟩).val ∈ A := (e1.symm ⟨y, hyB⟩).property
      rw [hg]
      simp [f, hmem]
    · by_cases hyT : y ∈ Tail
      · have hg : g y = (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).val := by simp [g, hyB, hyT]
        have hmem := (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).property
        have hnotA : (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).val ∉ A := (mem_sdiff.mp hmem).2
        have hinT : (e2.symm ⟨y, mem_sdiff.mpr ⟨hyT, hyB⟩⟩).val ∈ Tail := (mem_sdiff.mp hmem).1
        rw [hg]
        simp [f, hnotA, hinT]
      · have hg : g y = y := by simp [g, hyB, hyT]
        have hnotA : y ∉ A := fun h => hyT (hA h)
        rw [hg]
        simp [f, hnotA, hyT]
  let ε : Equiv.Perm α := ⟨f, g, hfg, hgf⟩
  refine ⟨ε, ?_, ?_, ?_⟩
  · intro x hx
    have hxA : x ∉ A := fun h => hx (hA h)
    simp [ε, f, hxA, hx]
  · intro x hx
    change f x ∈ Tail
    dsimp only [f]
    split_ifs with hxA
    · exact hB (e1 ⟨x, hxA⟩).property
    · exact (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨hx, hxA⟩⟩).property).1
  · intro x
    change f x ∈ B ↔ x ∈ A
    dsimp only [f]
    split_ifs with hxA hxT
    · exact ⟨fun _ => hxA, fun _ => (e1 ⟨x, hxA⟩).property⟩
    · have hnotB : (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).val ∉ B :=
        (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨hxT, hxA⟩⟩).property).2
      exact ⟨fun h => absurd h hnotB, fun h => absurd h hxA⟩
    · have hnotB : x ∉ B := fun h => hxT (hB h)
      exact ⟨fun h => absurd h hnotB, fun h => absurd h hxA⟩

end Erdos723FourSupT0

open Finset

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1
  dsimp only
  intro i M hRows hRP hThree hInside hSupD hSupE
  classical
  let D := Erdos723FourSupT0.D_of i
  let E := Erdos723FourSupT0.E_of i
  have hSupD' : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = D p := hSupD
  have hSupE' : ∀ q : Fin 92, (univ.filter fun a : Fin 6 => M (.inl a) (.inr q) = true) = E q := hSupE
  let p2 : Fin 19 := if i = 0 then 9 else 17
  let k0 : Nat := if i = 0 then 36 else 35
  have hB0card : (univ.filter fun b : Fin 37 => M (.inr (.inl b)) (.inl 0) = true).card = 1 := by
    have h1 := hInside 0
    have h2 : (D 0).card = 4 := Erdos723FourSupT0.D0_card i
    dsimp only [D, Erdos723FourSupT0.D_of] at h2
    omega
  obtain ⟨b0, hb0eq⟩ := Finset.card_eq_one.mp hB0card
  have hb0_0 : M (.inr (.inl b0)) (.inl 0) = true := by
    have h := mem_singleton_self b0
    rw [← hb0eq, mem_filter] at h
    exact h.2
  let S_in := univ.filter fun p : Fin 19 => M (.inr (.inl b0)) (.inl p) = true
  have hSin_sub : S_in ⊆ {0, p2, 18} := by
    intro p hp
    have hbp : M (.inr (.inl b0)) (.inl p) = true := (mem_filter.mp hp).2
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hdisj : Disjoint (D 0) (D p) := by
        rw [Finset.disjoint_left]
        intro a ha0 hap
        have hM0 : M (.inl a) (.inl 0) = true := by
          rw [← hSupD' 0, mem_filter] at ha0; exact ha0.2
        have hMp : M (.inl a) (.inl p) = true := by
          rw [← hSupD' p, mem_filter] at hap; exact hap.2
        have huniq := hRP (.inl a) (.inr (.inl b0)) (by simp)
        have heq := huniq.unique ⟨hM0, hb0_0⟩ ⟨hMp, hbp⟩
        exact hp0 (Sum.inl.inj heq).symm
      have hor := (Erdos723FourSupT0.D_disj_iff i p).mp hdisj
      rcases hor with rfl | rfl <;> simp [p2]
  have hSin_eq : S_in = {0, p2, 18} := by
    apply Finset.eq_of_subset_of_card_le hSin_sub
    have h3 : ({0, p2, 18} : Finset (Fin 19)).card = 3 := Erdos723FourSupT0.triple_card i
    have hSin3 : S_in.card = 3 := hThree b0
    omega
  let S_out := univ.filter fun q : Fin 92 => M (.inr (.inl b0)) (.inr q) = true
  have hSout_card : S_out.card = 8 := by
    have htot := hRows (.inr (.inl b0))
    have hsplit := Erdos723FourSupT0.card_filter_sum (fun p : Fin 19 ⊕ Fin 92 => M (.inr (.inl b0)) p = true)
    have hSin3 : S_in.card = 3 := hThree b0
    change _ = S_in.card + S_out.card at hsplit
    omega
  let Tail := univ.filter fun q : Fin 92 => k0 ≤ q.val
  have hSout_sub : S_out ⊆ Tail := by
    intro q hq
    have hbq : M (.inr (.inl b0)) (.inr q) = true := (mem_filter.mp hq).2
    have hEqEmpty : E q = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      have hMaq : M (.inl a) (.inr q) = true := by
        rw [← hSupE' q, mem_filter] at ha; exact ha.2
      have haU : a ∈ D 0 ∪ D p2 ∪ D 18 := by
        rw [Erdos723FourSupT0.D_union_univ i]; exact mem_univ a
      have hex : ∃ p ∈ ({0, p2, 18} : Finset (Fin 19)), a ∈ D p := by
        simp only [mem_union] at haU
        rcases haU with (h | h) | h
        · exact ⟨0, by simp, h⟩
        · exact ⟨p2, by simp, h⟩
        · exact ⟨18, by simp, h⟩
      obtain ⟨p, hpMem, hap⟩ := hex
      have hMap : M (.inl a) (.inl p) = true := by
        rw [← hSupD' p, mem_filter] at hap; exact hap.2
      have hbp : M (.inr (.inl b0)) (.inl p) = true := by
        rw [← hSin_eq, mem_filter] at hpMem; exact hpMem.2
      have huniq := hRP (.inl a) (.inr (.inl b0)) (by simp)
      have heq := huniq.unique ⟨hMap, hbp⟩ ⟨hMaq, hbq⟩
      exact Sum.inl_ne_inr heq
    exact mem_filter.mpr ⟨mem_univ _, (Erdos723FourSupT0.E_empty_iff i q).mp hEqEmpty⟩
  let Win := univ.filter fun q : Fin 92 => k0 ≤ q.val ∧ q.val < k0 + 8
  have hWin_sub : Win ⊆ Tail := by
    intro q hq
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.1⟩
  have hWin_card : Win.card = S_out.card := by
    have h8 : Win.card = 8 := by
      have := Erdos723FourSupT0.win_card i
      fin_cases i <;> simpa [Win, k0] using this
    omega
  obtain ⟨ε, hFix, hPresT, hMap⟩ := Erdos723FourSupT0.exists_perm_subset Tail Win S_out hWin_sub hSout_sub hWin_card
  let σ : Equiv.Perm (Fin 37) := Equiv.swap 0 b0
  refine ⟨σ, ε, ?_, ?_, ?_⟩
  · intro q
    by_cases hqT : q ∈ Tail
    · have h1 : E q = ∅ := (Erdos723FourSupT0.E_empty_iff i q).mpr (mem_filter.mp hqT).2
      have h2 : E (ε q) = ∅ := (Erdos723FourSupT0.E_empty_iff i (ε q)).mpr (mem_filter.mp (hPresT q hqT)).2
      exact h2.trans h1.symm
    · rw [hFix q hqT]
  · intro p
    have hσ0 : σ 0 = b0 := Equiv.swap_apply_left 0 b0
    rw [hσ0]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hpMem : M (.inr (.inl b0)) (.inl p) = true ↔ p ∈ S_in := by simp [S_in]
    rw [hpMem, hSin_eq]
    simp [p2]
  · intro q
    have hσ0 : σ 0 = b0 := Equiv.swap_apply_left 0 b0
    rw [hσ0]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hqMem : M (.inr (.inl b0)) (.inr (ε q)) = true ↔ ε q ∈ S_out := by simp [S_out]
    rw [hqMem, hMap q]
    fin_cases i <;> simp [Win, k0]
