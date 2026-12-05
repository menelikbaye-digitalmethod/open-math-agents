import OMAStatements.S_mo_378051
import Mathlib

namespace OMA.P378051
open OMA.S_mo_378051

lemma mem_assignments {α β : Type} [DecidableEq β] (r : α → β → Prop) [DecidableRel r] :
    ∀ (l : List α) (B : Finset β) (L : List β),
      L ∈ assignments r l B ↔ (List.Forall₂ r l L ∧ L.Nodup ∧ L.toFinset = B) := by
  intro l
  induction l with
  | nil =>
    intro B L
    unfold assignments
    by_cases hB : B = ∅
    · subst hB
      simp only [if_true, Finset.mem_singleton, List.forall₂_nil_left_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact h
    · simp only [hB, if_false, Finset.notMem_empty, List.forall₂_nil_left_iff, false_iff]
      rintro ⟨rfl, -, h⟩
      exact hB (by simpa using h.symm)
  | cons a as ih =>
    intro B L
    unfold assignments
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, ih]
    constructor
    · rintro ⟨b, ⟨hbB, hab⟩, L', ⟨hF, hN, hT⟩, rfl⟩
      refine ⟨List.Forall₂.cons hab hF, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hN⟩
        intro hb
        have : b ∈ L'.toFinset := List.mem_toFinset.2 hb
        rw [hT] at this
        exact (Finset.notMem_erase b B) this
      · rw [List.toFinset_cons, hT, Finset.insert_erase hbB]
    · rintro ⟨hF, hN, hT⟩
      cases hF with
      | cons hab hF' =>
        rename_i b L'
        rw [List.nodup_cons] at hN
        rw [List.toFinset_cons] at hT
        refine ⟨b, ⟨?_, hab⟩, L', ⟨hF', hN.2, ?_⟩, rfl⟩
        · rw [← hT]; exact Finset.mem_insert_self _ _
        · rw [← hT, Finset.erase_insert]
          simpa using hN.1

lemma exists_map {α β : Type} [Inhabited β] (r : α → β → Prop) :
    ∀ (l : List α) (L : List β), List.Forall₂ r l L → l.Nodup → ∃ ψ : α → β, L = l.map ψ := by
  classical
  intro l L h
  induction h with
  | nil => intro _; exact ⟨fun _ => default, rfl⟩
  | @cons a b as bs hab _ ih =>
    intro hn
    rw [List.nodup_cons] at hn
    obtain ⟨ψ, hψ⟩ := ih hn.2
    refine ⟨Function.update ψ a b, ?_⟩
    rw [List.map_cons, Function.update_self, hψ]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [Function.update_of_ne]
    rintro rfl
    exact hn.1 hx

lemma mem_levelList (m k : ℕ) (S : Finset (Fin m)) : S ∈ levelList m k ↔ S.card = k := by
  unfold levelList
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [List.mem_sublistsLen] at hl
    rw [List.toFinset_card_of_nodup (hl.1.nodup (List.nodup_finRange m))]
    exact hl.2
  · intro hS
    refine ⟨(List.finRange m).filter (· ∈ S), ?_, ?_⟩
    · rw [List.mem_sublistsLen]
      refine ⟨List.filter_sublist, ?_⟩
      rw [← hS, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1
      ext x; simp
    · ext x; simp

lemma nodup_levelList (m k : ℕ) : (levelList m k).Nodup := List.nodup_dedup _

noncomputable def phi (k : ℕ) (f : Perfect k) (S : Finset (Fin (2*k+1))) : Finset (Fin (2*k+1)) :=
  if h : S.card = k then (f.1 ⟨S, h⟩).1 else ∅

lemma phi_eq (k : ℕ) (f : Perfect k) (S : Finset (Fin (2*k+1))) (h : S.card = k) :
    phi k f S = (f.1 ⟨S, h⟩).1 := by
  unfold phi; rw [dif_pos h]

noncomputable def g (k : ℕ) (f : Perfect k) : List (Finset (Fin (2*k+1))) :=
  (levelList (2*k+1) k).map (phi k f)

lemma g_mem (k : ℕ) (f : Perfect k) : g k f ∈ middleAssignments k := by
  unfold middleAssignments g
  rw [mem_assignments]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro S hS
    rw [mem_levelList] at hS
    rw [phi_eq k f S hS]
    exact f.2 ⟨S, hS⟩
  · apply List.Nodup.map_on _ (nodup_levelList _ _)
    intro S hS S' hS' h
    rw [mem_levelList] at hS hS'
    rw [phi_eq k f S hS, phi_eq k f S' hS'] at h
    have := f.1.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · ext T
    rw [List.mem_toFinset, List.mem_map, Finset.mem_powersetCard]
    constructor
    · rintro ⟨S, hS, rfl⟩
      rw [mem_levelList] at hS
      rw [phi_eq k f S hS]
      exact ⟨Finset.subset_univ _, (f.1 ⟨S, hS⟩).2⟩
    · rintro ⟨-, hT⟩
      refine ⟨(f.1.symm ⟨T, hT⟩).1, ?_, ?_⟩
      · rw [mem_levelList]; exact (f.1.symm ⟨T, hT⟩).2
      · rw [phi_eq k f _ (f.1.symm ⟨T, hT⟩).2]
        simp

lemma g_inj (k : ℕ) : Function.Injective (g k) := by
  intro f f' h
  unfold g at h
  rw [List.map_inj_left] at h
  apply Subtype.ext
  apply Equiv.ext
  intro S
  apply Subtype.ext
  have := h S.1 ((mem_levelList _ _ _).2 S.2)
  rw [phi_eq k f S.1 S.2, phi_eq k f' S.1 S.2] at this
  exact this

lemma g_surj (k : ℕ) (L : List (Finset (Fin (2*k+1)))) (hL : L ∈ middleAssignments k) :
    ∃ f, g k f = L := by
  unfold middleAssignments at hL
  rw [mem_assignments] at hL
  obtain ⟨hF, hN, hT⟩ := hL
  obtain ⟨ψ, rfl⟩ := exists_map _ _ _ hF (nodup_levelList _ _)
  rw [List.forall₂_map_right_iff, List.forall₂_same] at hF
  have hcard : ∀ S : Finset (Fin (2*k+1)), S.card = k → (ψ S).card = k + 1 := by
    intro S hS
    have : ψ S ∈ ((levelList (2*k+1) k).map ψ).toFinset :=
      List.mem_toFinset.2 (List.mem_map.2 ⟨S, (mem_levelList _ _ _).2 hS, rfl⟩)
    rw [hT, Finset.mem_powersetCard] at this
    exact this.2
  have hinj := List.inj_on_of_nodup_map hN
  let F : Level (2*k+1) k → Level (2*k+1) (k+1) := fun S => ⟨ψ S.1, hcard S.1 S.2⟩
  have hFinj : Function.Injective F := by
    intro S S' h
    apply Subtype.ext
    exact hinj ((mem_levelList _ _ _).2 S.2) ((mem_levelList _ _ _).2 S'.2) (congrArg Subtype.val h)
  have hFbij : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hFinj, ?_⟩
    rw [Fintype.card_finset_len, Fintype.card_finset_len, Fintype.card_fin, Nat.choose_symm_half]
  refine ⟨⟨Equiv.ofBijective F hFbij, ?_⟩, ?_⟩
  · intro S
    exact hF S.1 ((mem_levelList _ _ _).2 S.2)
  · unfold g
    apply List.map_congr_left
    intro S hS
    rw [mem_levelList] at hS
    rw [phi_eq k _ S hS]
    rfl

lemma card_eq (k : ℕ) : Nat.card (Perfect k) = (middleAssignments k).card := by
  classical
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun f => ⟨g k f, g_mem k f⟩) ⟨?_, ?_⟩
  · intro f f' h
    exact g_inj k (congrArg Subtype.val h)
  · rintro ⟨L, hL⟩
    obtain ⟨f, rfl⟩ := g_surj k L hL
    exact ⟨f, rfl⟩

lemma c0 : (middleAssignments 0).card = 1 := by decide +kernel
lemma c1 : (middleAssignments 1).card = 2 := by decide +kernel
lemma c2 : (middleAssignments 2).card = 60 := by decide +kernel

end OMA.P378051

theorem OMA.solution : type_of% @OMA.S_mo_378051.main := by
  refine ⟨OMA.P378051.card_eq, ?_, ?_, ?_⟩
  · rw [OMA.P378051.card_eq]; exact OMA.P378051.c0
  · rw [OMA.P378051.card_eq]; exact OMA.P378051.c1
  · rw [OMA.P378051.card_eq]; exact OMA.P378051.c2
