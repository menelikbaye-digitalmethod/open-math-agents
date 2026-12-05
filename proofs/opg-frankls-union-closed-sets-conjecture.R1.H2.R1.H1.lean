import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1
import Mathlib

/-!
Frankl's conjecture for union- and intersection-closed families (`H1` of
`opg-frankls-union-closed-sets-conjecture.R1.H2.R1`).

Pick a nonempty member `A ∈ F` of minimum cardinality and any `x ∈ A`. Every
`S ∈ F` with `x ∉ S` is disjoint from `A` (otherwise `S ∩ A` would be a
nonempty member of `F` strictly contained in `A`, contradicting minimality),
so `S ↦ S ∪ A` injects `{S ∈ F | x ∉ S}` into `{S ∈ F | x ∈ S}`.
-/

theorem OMA.solution : OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H1 := by
  intro α _ F hne huc _ hinter
  let Fne := F.filter Finset.Nonempty
  have hFne : Fne.Nonempty := by
    rcases hne with ⟨A, hAF, hAne⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨hAF, hAne⟩⟩
  obtain ⟨A, hAFne, hAmin⟩ := Finset.exists_min_image Fne Finset.card hFne
  rw [Finset.mem_filter] at hAFne
  rcases hAFne with ⟨hAF, hAne⟩
  rcases hAne with ⟨x, hxA⟩
  refine ⟨x, ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := F) (x ∈ ·)
  have hdisj : ∀ S ∈ F, x ∉ S → Disjoint S A := by
    intro S hSF hxS
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨y, hyS, hyA⟩
    have hinter_mem : S ∩ A ∈ Fne :=
      Finset.mem_filter.mpr ⟨hinter S hSF A hAF, ⟨y, Finset.mem_inter.mpr ⟨hyS, hyA⟩⟩⟩
    have hle := hAmin (S ∩ A) hinter_mem
    have hsub : S ∩ A ⊆ A.erase x :=
      Finset.subset_erase.mpr ⟨Finset.inter_subset_right, fun h => hxS (Finset.mem_inter.mp h).1⟩
    have hlt := Finset.card_le_card hsub
    have her : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hxA
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    omega
  have hle : (F.filter (x ∉ ·)).card ≤ (F.filter (x ∈ ·)).card := by
    refine Finset.card_le_card_of_injOn (· ∪ A) (fun S hS => ?_) fun S hS T hT h => ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
      exact ⟨huc S hS.1 A hAF, Finset.mem_union_right S hxA⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hS hT
      have hs := hdisj S hS.1 hS.2
      have ht := hdisj T hT.1 hT.2
      rw [← Finset.union_sdiff_cancel_right (s := S) (t := A) hs,
        ← Finset.union_sdiff_cancel_right (s := T) (t := A) ht]
      exact congrArg (· \ A) h
  omega
