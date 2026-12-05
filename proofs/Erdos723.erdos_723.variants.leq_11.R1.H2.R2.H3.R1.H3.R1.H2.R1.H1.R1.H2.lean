import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! Transport a six-point star cover to the indexed packed-cover encoding via a permutation of `Fin 111`. -/

namespace Erdos723PackingTransfer

open Finset

private def base6 : Finset (Fin 111) := ([0, 1, 2, 3, 4, 5] : List (Fin 111)).toFinset

private def isPM (L : Finset (Fin 111)) (M : Finset (Finset (Fin 111))) : Prop :=
  M.card = 3 ∧ (∀ e ∈ M, e ⊆ L ∧ e.card = 2) ∧
    ∀ l ∈ L, ∃! e, e ∈ M ∧ l ∈ e

private def isEL (L : Finset (Fin 111)) (C : Finset (Finset (Finset (Fin 111)))) : Prop :=
  C.card = 2 ∧ (∀ M ∈ C, isPM L M) ∧
    ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N

private def mapFinset {α : Type*} (e : α ≃ α) : Finset α ≃ Finset α where
  toFun s := s.map e.toEmbedding
  invFun s := s.map e.symm.toEmbedding
  left_inv s := by
    ext x
    simp
  right_inv s := by
    ext x
    simp

private lemma mem_mapFinset_iff {α : Type*} (e : α ≃ α) (s : Finset α) (x : α) :
    e x ∈ mapFinset e s ↔ x ∈ s := by
  simp [mapFinset]

private lemma mem_mapFinset_symm_iff {α : Type*} (e : α ≃ α) (s : Finset α) (y : α) :
    y ∈ mapFinset e s ↔ e.symm y ∈ s := by
  simpa using mem_mapFinset_iff e s (e.symm y)

private lemma card_mapFinset {α : Type*} (e : α ≃ α) (s : Finset α) :
    (mapFinset e s).card = s.card := by
  simp [mapFinset]

private lemma subset_mapFinset_iff {α : Type*} (e : α ≃ α) (s t : Finset α) :
    mapFinset e s ⊆ mapFinset e t ↔ s ⊆ t := by
  constructor
  · intro h x hx
    exact (mem_mapFinset_iff e t x).mp (h ((mem_mapFinset_iff e s x).mpr hx))
  · intro h y hy
    rw [mem_mapFinset_symm_iff] at hy ⊢
    exact h hy

private lemma disjoint_mapFinset_iff {α : Type*} (e : α ≃ α) (s t : Finset α) :
    Disjoint (mapFinset e s) (mapFinset e t) ↔ Disjoint s t := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h x hx hxt
    exact h ((mem_mapFinset_iff e s x).mpr hx) ((mem_mapFinset_iff e t x).mpr hxt)
  · intro h y hy hyt
    rw [mem_mapFinset_symm_iff] at hy hyt
    exact h hy hyt

private lemma exists_perm_map_eq {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hcard : A.card = B.card) :
    ∃ φ : α ≃ α, mapFinset φ A = B := by
  classical
  have e1 : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simp [hcard])
  have e2 : ↥Aᶜ ≃ ↥Bᶜ := Fintype.equivOfCardEq (by simp [hcard])
  let toFun (x : α) : α :=
    if h : x ∈ A then (e1 ⟨x, h⟩).val else (e2 ⟨x, Finset.mem_compl.mpr h⟩).val
  let invFun (y : α) : α :=
    if h : y ∈ B then (e1.symm ⟨y, h⟩).val else (e2.symm ⟨y, Finset.mem_compl.mpr h⟩).val
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x ∈ A
    · have hmem : (e1 ⟨x, hx⟩).val ∈ B := (e1 ⟨x, hx⟩).property
      simp [toFun, invFun, hx, hmem]
    · have hnot : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ B :=
        Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).property
      simp [toFun, invFun, hx, hnot]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy : y ∈ B
    · have hmem : (e1.symm ⟨y, hy⟩).val ∈ A := (e1.symm ⟨y, hy⟩).property
      simp [toFun, invFun, hy, hmem]
    · have hnot : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ A :=
        Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).property
      simp [toFun, invFun, hy, hnot]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
  ext y
  simp only [mapFinset, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [toFun, dif_pos hx]
    exact (e1 ⟨x, hx⟩).property
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
    simp [toFun, (e1.symm ⟨y, hy⟩).property]

private lemma isPM_map (φ : Fin 111 ≃ Fin 111) (A : Finset (Fin 111))
    (M : Finset (Finset (Fin 111))) :
    isPM (mapFinset φ A) (mapFinset (mapFinset φ) M) ↔ isPM A M := by
  let f1 := mapFinset φ
  let f2 := mapFinset f1
  change (f2 M).card = 3 ∧ (∀ e ∈ f2 M, e ⊆ f1 A ∧ e.card = 2) ∧
      (∀ l ∈ f1 A, ∃! e, e ∈ f2 M ∧ l ∈ e) ↔
    M.card = 3 ∧ (∀ e ∈ M, e ⊆ A ∧ e.card = 2) ∧
      ∀ l ∈ A, ∃! e, e ∈ M ∧ l ∈ e
  constructor
  · rintro ⟨hcard, hsub, hcov⟩
    refine ⟨by simpa [f2, card_mapFinset] using hcard, ?_, ?_⟩
    · intro e he
      have h1 := hsub (f1 e) ((mem_mapFinset_iff f1 M e).mpr he)
      exact ⟨(subset_mapFinset_iff φ e A).mp h1.1, by simpa [f1, card_mapFinset] using h1.2⟩
    · intro l hl
      obtain ⟨e', ⟨he', hle'⟩, huniq⟩ := hcov (φ l) ((mem_mapFinset_iff φ A l).mpr hl)
      refine ⟨f1.symm e', ⟨(mem_mapFinset_symm_iff f1 M e').mp he', ?_⟩, ?_⟩
      · have : φ l ∈ f1 (f1.symm e') := by simpa using hle'
        exact (mem_mapFinset_iff φ (f1.symm e') l).mp this
      · intro e ⟨he, hle⟩
        have hfeq : f1 e = e' :=
          huniq (f1 e) ⟨(mem_mapFinset_iff f1 M e).mpr he, (mem_mapFinset_iff φ e l).mpr hle⟩
        exact f1.injective (by simpa using hfeq)
  · rintro ⟨hcard, hsub, hcov⟩
    refine ⟨by simpa [f2, card_mapFinset] using hcard, ?_, ?_⟩
    · intro e' he'
      have he : f1.symm e' ∈ M := (mem_mapFinset_symm_iff f1 M e').mp he'
      have h1 := hsub (f1.symm e') he
      have heq : f1 (f1.symm e') = e' := f1.apply_symm_apply e'
      refine ⟨?_, ?_⟩
      · rw [← heq]
        exact (subset_mapFinset_iff φ (f1.symm e') A).mpr h1.1
      · rw [← heq, card_mapFinset]
        exact h1.2
    · intro l' hl'
      have hl : φ.symm l' ∈ A := (mem_mapFinset_symm_iff φ A l').mp hl'
      obtain ⟨e, ⟨he, hle⟩, huniq⟩ := hcov (φ.symm l') hl
      refine ⟨f1 e, ⟨(mem_mapFinset_iff f1 M e).mpr he, ?_⟩, ?_⟩
      · exact (mem_mapFinset_symm_iff φ e l').mpr hle
      · intro e' ⟨he', hle'⟩
        have hmem_symm : φ.symm l' ∈ f1.symm e' := by
          have htmp : φ (φ.symm l') ∈ f1 (f1.symm e') := by
            rw [φ.apply_symm_apply, f1.apply_symm_apply]
            exact hle'
          exact (mem_mapFinset_iff φ (f1.symm e') (φ.symm l')).mp htmp
        have h1 : f1.symm e' = e :=
          huniq (f1.symm e') ⟨(mem_mapFinset_symm_iff f1 M e').mp he', hmem_symm⟩
        simpa [h1] using (f1.apply_symm_apply e').symm

private lemma isEL_map (φ : Fin 111 ≃ Fin 111) (A : Finset (Fin 111))
    (C : Finset (Finset (Finset (Fin 111)))) :
    isEL (mapFinset φ A) (mapFinset (mapFinset (mapFinset φ)) C) ↔ isEL A C := by
  let f1 := mapFinset φ
  let f2 := mapFinset f1
  let f3 := mapFinset f2
  change (f3 C).card = 2 ∧ (∀ M ∈ f3 C, isPM (f1 A) M) ∧
      (∀ M ∈ f3 C, ∀ N ∈ f3 C, M ≠ N → Disjoint M N) ↔
    C.card = 2 ∧ (∀ M ∈ C, isPM A M) ∧
      ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N
  constructor
  · rintro ⟨hcard, hpm, hdisj⟩
    refine ⟨by simpa [f3, card_mapFinset] using hcard, ?_, ?_⟩
    · intro M hM
      exact (isPM_map φ A M).mp (hpm (f2 M) ((mem_mapFinset_iff f2 C M).mpr hM))
    · intro M hM N hN hne
      have hd := hdisj (f2 M) ((mem_mapFinset_iff f2 C M).mpr hM)
        (f2 N) ((mem_mapFinset_iff f2 C N).mpr hN) (fun h => hne (f2.injective h))
      exact (disjoint_mapFinset_iff f1 M N).mp hd
  · rintro ⟨hcard, hpm, hdisj⟩
    refine ⟨by simpa [f3, card_mapFinset] using hcard, ?_, ?_⟩
    · intro M' hM'
      have hM : f2.symm M' ∈ C := (mem_mapFinset_symm_iff f2 C M').mp hM'
      have h1 := (isPM_map φ A (f2.symm M')).mpr (hpm (f2.symm M') hM)
      have hM'eq : mapFinset (mapFinset φ) (f2.symm M') = M' := f2.apply_symm_apply M'
      rw [hM'eq] at h1
      exact h1
    · intro M' hM' N' hN' hne
      have hM : f2.symm M' ∈ C := (mem_mapFinset_symm_iff f2 C M').mp hM'
      have hN : f2.symm N' ∈ C := (mem_mapFinset_symm_iff f2 C N').mp hN'
      have hne' : f2.symm M' ≠ f2.symm N' := fun h => hne (f2.symm.injective h)
      have hd := (disjoint_mapFinset_iff f1 (f2.symm M') (f2.symm N')).mpr (hdisj _ hM _ hN hne')
      have hM'eq : mapFinset f1 (f2.symm M') = M' := f2.apply_symm_apply M'
      have hN'eq : mapFinset f1 (f2.symm N') = N' := f2.apply_symm_apply N'
      rw [hM'eq, hN'eq] at hd
      exact hd

private lemma base6_card : base6.card = 6 := by decide

end Erdos723PackingTransfer

theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hcat hstar
  rcases hcat with ⟨medium, exterior, group, hgroup_inj, hext_inj, hext_surj,
    hmed, hext, hallow, hreq, hend⟩
  rcases hstar with ⟨L, hLcard, stars, hstars_mem, hstars_med, hstars_ext, hstars_inter⟩
  obtain ⟨φ, hφ⟩ := Erdos723PackingTransfer.exists_perm_map_eq
    Erdos723PackingTransfer.base6 L (Erdos723PackingTransfer.base6_card.trans hLcard.symm)
  let f1 := Erdos723PackingTransfer.mapFinset φ
  let f2 := Erdos723PackingTransfer.mapFinset f1
  let f3 := Erdos723PackingTransfer.mapFinset f2
  have hL_eq : f1 Erdos723PackingTransfer.base6 = L := hφ
  let G (g : Fin 15) : ↥(L.powersetCard 2) :=
    ⟨f1 (group g).val, by
      have hg := Finset.mem_powersetCard.mp (group g).property
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · rw [← hL_eq]
        exact (Erdos723PackingTransfer.subset_mapFinset_iff φ (group g).val
          Erdos723PackingTransfer.base6).mpr hg.1
      · simpa [f1, Erdos723PackingTransfer.card_mapFinset] using hg.2⟩
  have hG_inj : Function.Injective G := by
    intro g1 g2 h
    apply hgroup_inj
    apply Subtype.ext
    exact f1.injective (congrArg Subtype.val h)
  let M (m : Fin 15) := f2 (medium m)
  let E (p : Fin 60) := f3 (exterior p)
  have hE_inj : Function.Injective E := f3.injective.comp hext_inj
  let s (g : Fin 15) (i : Fin 6) : Finset (Fin 60) :=
    Finset.univ.filter fun p => E p ∈ stars (G g) i
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro g i p hp
    have hmem : E p ∈ stars (G g) i := (Finset.mem_filter.mp hp).2
    have hnot := (hstars_mem (G g) i (E p) hmem).2
    refine (hallow g p).mpr ?_
    intro m hm hgm
    have h1 := hnot (f2 m) ((Erdos723PackingTransfer.mem_mapFinset_iff f2 (exterior p) m).mpr hm)
    exact h1 ((Erdos723PackingTransfer.mem_mapFinset_iff f1 m (group g).val).mpr hgm)
  · intro g i m hrgm
    have hgm : (group g).val ∉ medium m := (hreq g m).mp hrgm
    have hpmL : Erdos723PackingTransfer.isPM L (M m) := by
      rw [← hL_eq]
      exact (Erdos723PackingTransfer.isPM_map φ Erdos723PackingTransfer.base6 (medium m)).mpr (hmed m)
    have hnotM : (G g).val ∉ M m := by
      intro hmem
      exact hgm ((Erdos723PackingTransfer.mem_mapFinset_iff f1 (medium m) (group g).val).mp hmem)
    obtain ⟨C, ⟨hCstar, hMC⟩, hCuniq⟩ := hstars_med (G g) i (M m) hpmL hnotM
    have hCEL : Erdos723PackingTransfer.isEL L C := (hstars_mem (G g) i C hCstar).1
    have hCEL0 : Erdos723PackingTransfer.isEL Erdos723PackingTransfer.base6 (f3.symm C) := by
      have htmp : Erdos723PackingTransfer.isEL (f1 Erdos723PackingTransfer.base6) (f3 (f3.symm C)) := by
        simpa [hL_eq, f3] using hCEL
      exact (Erdos723PackingTransfer.isEL_map φ Erdos723PackingTransfer.base6 (f3.symm C)).mp htmp
    obtain ⟨p, hpC⟩ := hext_surj (f3.symm C) hCEL0
    have hEpC : E p = C := by
      change f3 (exterior p) = C
      rw [hpC, f3.apply_symm_apply]
    refine ⟨p, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hEpC.symm ▸ hCstar⟩, ?_⟩, ?_⟩
    · refine (hend p m).mpr ?_
      have hM_in_E : f2 (medium m) ∈ f3 (exterior p) := by
        change M m ∈ E p
        rw [hEpC]
        exact hMC
      exact (Erdos723PackingTransfer.mem_mapFinset_iff f2 (exterior p) (medium m)).mp hM_in_E
    · intro p' ⟨hp's, hp'end⟩
      have hp'star : E p' ∈ stars (G g) i := (Finset.mem_filter.mp hp's).2
      have hm_in : medium m ∈ exterior p' := (hend p' m).mp hp'end
      have hM_in : M m ∈ E p' :=
        (Erdos723PackingTransfer.mem_mapFinset_iff f2 (exterior p') (medium m)).mpr hm_in
      have hEq : E p' = C := hCuniq (E p') ⟨hp'star, hM_in⟩
      exact hE_inj (hEq.trans hEpC.symm)
  · intro g p hgp
    have hnot : ∀ m ∈ exterior p, (group g).val ∉ m := (hallow g p).mp hgp
    have hEL : Erdos723PackingTransfer.isEL L (E p) := by
      rw [← hL_eq]
      exact (Erdos723PackingTransfer.isEL_map φ Erdos723PackingTransfer.base6 (exterior p)).mpr (hext p)
    have hnotE : ∀ M' ∈ E p, (G g).val ∉ M' := by
      intro M' hM' hmem
      have hm : f2.symm M' ∈ exterior p :=
        (Erdos723PackingTransfer.mem_mapFinset_symm_iff f2 (exterior p) M').mp hM'
      have hmem' : f1 (group g).val ∈ f2 (f2.symm M') := by simpa [f2] using hmem
      exact hnot (f2.symm M') hm
        ((Erdos723PackingTransfer.mem_mapFinset_iff f1 (f2.symm M') (group g).val).mp hmem')
    obtain ⟨i, hi, huniq⟩ := hstars_ext (G g) (E p) hEL hnotE
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hi⟩, ?_⟩
    intro j hj
    exact huniq j (Finset.mem_filter.mp hj).2
  · intro g h i j hne
    have hGne : G g ≠ G h := fun heq => hne (hG_inj heq)
    have hcard_img : (s g i ∩ s h j).card = ((s g i ∩ s h j).image E).card :=
      (Finset.card_image_of_injective _ hE_inj).symm
    rw [hcard_img]
    have hsub : (s g i ∩ s h j).image E ⊆ stars (G g) i ∩ stars (G h) j := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨p, hp, rfl⟩
      rcases Finset.mem_inter.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
    exact (Finset.card_le_card hsub).trans (hstars_inter (G g) (G h) hGne i j)
