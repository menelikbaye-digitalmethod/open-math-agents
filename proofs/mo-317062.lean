import OMAStatements.S_mo_317062
import Mathlib

open OMA.S_mo_317062

theorem mo317062_facet {α : Type} [Fintype α] [DecidableEq α] (Δ : Set (Finset α))
    (s : Finset α) (hs : s ∈ Δ) : ∃ F, IsFacet Δ F ∧ s ⊆ F := by
  classical
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun t : Finset α => t ∈ Δ ∧ s ⊆ t)) Finset.card ⟨s, by simp [hs]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF hmax
  refine ⟨F, ⟨hF.1, fun G hG hFG => ?_⟩, hF.2⟩
  exact (Finset.eq_of_subset_of_card_le hFG (hmax G ⟨hG, hF.2.trans hFG⟩)).symm

theorem mo317062_minnf {α : Type} [Fintype α] [DecidableEq α] (Δ : Set (Finset α))
    (G : Finset α) (hG : G ∉ Δ) : ∃ C ⊆ G, IsMinNonface Δ C := by
  classical
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image
    (G.powerset.filter (fun t => t ∉ Δ)) Finset.card ⟨G, by simp [hG]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hC hmin
  refine ⟨C, hC.1, hC.2, fun H hH => ?_⟩
  by_contra hH'
  have h1 := hmin H ⟨hH.1.trans hC.1, hH'⟩
  have h2 := Finset.card_lt_card hH
  omega

theorem mo317062_swap {α : Type} [Fintype α] [DecidableEq α] (Δ : Set (Finset α))
    (hpure : IsPure Δ)
    (F : Finset α) (hF : IsFacet Δ F) (v : α) (hv : v ∉ F) (C : Finset α)
    (huniq : ∀ G, IsMinNonface Δ G → G ⊆ insert v F → G = C)
    (z : α) (hzC : z ∈ C) (hzv : z ≠ v) (hzF : z ∈ F) :
    IsFacet Δ (insert v (F.erase z)) := by
  have hface : insert v (F.erase z) ∈ Δ := by
    by_contra h
    obtain ⟨C', hC's, hC'⟩ := mo317062_minnf Δ _ h
    have hsub : C' ⊆ insert v F :=
      hC's.trans (Finset.insert_subset_insert _ (Finset.erase_subset _ _))
    have he := huniq C' hC' hsub
    subst he
    have hz := hC's hzC
    rw [Finset.mem_insert, Finset.mem_erase] at hz
    rcases hz with hz | ⟨hz, -⟩
    · exact hzv hz
    · exact hz rfl
  obtain ⟨G, hG, hsG⟩ := mo317062_facet Δ _ hface
  have hvz : v ∉ F.erase z := fun h => hv (Finset.mem_of_mem_erase h)
  have hcard : (insert v (F.erase z)).card = F.card := by
    rw [Finset.card_insert_of_notMem hvz, Finset.card_erase_of_mem hzF]
    have : 0 < F.card := Finset.card_pos.mpr ⟨z, hzF⟩
    omega
  have hGF := hpure G F hG hF
  have heq : insert v (F.erase z) = G := Finset.eq_of_subset_of_card_le hsG (by omega)
  rw [heq]; exact hG

theorem mo317062_BE {α : Type} [Fintype α] [DecidableEq α] (Δ : Set (Finset α))
    (hdown : ∀ s t : Finset α, s ∈ Δ → t ⊆ s → t ∈ Δ) (hpure : IsPure Δ)
    (hcond : ∀ F : Finset α, IsFacet Δ F → ∀ v : α, v ∉ F →
      ∃! G : Finset α, IsMinNonface Δ G ∧ G ⊆ insert v F) :
    ∀ d : ℕ, ∀ B1 B2 : Finset α, IsFacet Δ B1 → IsFacet Δ B2 → (B1 \ B2).card = d →
      ∀ x ∈ B1, x ∉ B2 → ∃ y ∈ B2, y ∉ B1 ∧ IsFacet Δ (insert y (B1.erase x)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro B1 B2 hB1 hB2 hd x hx1 hx2
  have hmem : ∀ F, IsFacet Δ F → ∀ v, v ∉ F → ∀ C, IsMinNonface Δ C → C ⊆ insert v F → v ∈ C := by
    intro F hF v hv C hC hCs
    by_contra hvC
    apply hC.1
    apply hdown F C hF.1
    intro w hw
    have h := hCs hw
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · exact absurd (h ▸ hw) hvC
    · exact h
  by_cases hcase : ∃ y ∈ B2, y ∉ B1 ∧ ∃ C, IsMinNonface Δ C ∧ C ⊆ insert y B1 ∧ x ∈ C
  · obtain ⟨y, hy2, hy1, C, hC, hCs, hxC⟩ := hcase
    refine ⟨y, hy2, hy1, mo317062_swap Δ hpure B1 hB1 y hy1 C ?_ x hxC ?_ hx1⟩
    · intro G hG hGs
      obtain ⟨G0, _, hG0⟩ := hcond B1 hB1 y hy1
      exact (hG0 G ⟨hG, hGs⟩).trans (hG0 C ⟨hC, hCs⟩).symm
    · rintro rfl; exact hx2 hy2
  · push_neg at hcase
    obtain ⟨y, hy2, hy1⟩ : ∃ y ∈ B2, y ∉ B1 := by
      by_contra hne
      push_neg at hne
      have heq := Finset.eq_of_subset_of_card_le hne (by rw [hpure B1 B2 hB1 hB2])
      exact hx2 (heq ▸ hx1)
    obtain ⟨C, ⟨hC, hCs⟩, hCu⟩ := hcond B1 hB1 y hy1
    have hxC := hcase y hy2 hy1 C hC hCs
    have hyC := hmem B1 hB1 y hy1 C hC hCs
    obtain ⟨z, hzC, hz2⟩ : ∃ z ∈ C, z ∉ B2 := by
      by_contra hne
      push_neg at hne
      exact hC.1 (hdown B2 C hB2.1 hne)
    have hzy : z ≠ y := by rintro rfl; exact hz2 hy2
    have hz1 : z ∈ B1 := by
      have h := hCs hzC
      rw [Finset.mem_insert] at h
      exact h.resolve_left hzy
    have hzx : z ≠ x := by rintro rfl; exact hxC hzC
    have hB1' := mo317062_swap Δ hpure B1 hB1 y hy1 C (fun G hG hGs => hCu G ⟨hG, hGs⟩)
      z hzC hzy hz1
    have hd' : (insert y (B1.erase z) \ B2).card = d - 1 := by
      have hs : insert y (B1.erase z) \ B2 = (B1 \ B2).erase z := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
          · exact absurd (h1 ▸ hy2) h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      rw [hs, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩), hd]
    have hdpos : 0 < d := by
      rw [← hd]; exact Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx1, hx2⟩⟩
    have hx1' : x ∈ insert y (B1.erase z) := by
      rw [Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hzx.symm, hx1⟩
    obtain ⟨y', hy'2, hy'1, hB3⟩ := ih (d - 1) (by omega) _ B2 hB1' hB2 hd' x hx1' hx2
    have hy'y : y' ≠ y := by rintro rfl; exact hy'1 (Finset.mem_insert_self _ _)
    have hy'z : y' ≠ z := by rintro rfl; exact hz2 hy'2
    have hy'B1 : y' ∉ B1 := by
      intro h; apply hy'1; rw [Finset.mem_insert, Finset.mem_erase]; exact Or.inr ⟨hy'z, h⟩
    obtain ⟨C', ⟨hC', hC's⟩, -⟩ := hcond B1 hB1 y' hy'B1
    have hxC' := hcase y' hy'2 hy'B1 C' hC' hC's
    have hzB3 : z ∉ insert y' ((insert y (B1.erase z)).erase x) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_erase] at h
      rcases h with h | ⟨-, h | ⟨h1, -⟩⟩
      · exact hy'z h.symm
      · exact hzy h
      · exact h1 rfl
    have hW : ∀ w, (w = y ∨ w = y' ∨ w ∈ B1) → w ≠ x →
        w ∈ insert z (insert y' ((insert y (B1.erase z)).erase x)) := by
      intro w hw hwx
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hwz : w = z
      · exact Or.inl hwz
      · rcases hw with h | h | h
        · exact Or.inr (Or.inr ⟨hwx, Or.inl h⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hwx, Or.inr ⟨hwz, h⟩⟩)
    have h1 : C ⊆ insert z (insert y' ((insert y (B1.erase z)).erase x)) := by
      intro w hw
      have h := hCs hw
      rw [Finset.mem_insert] at h
      exact hW w (h.elim Or.inl (fun h => Or.inr (Or.inr h))) (by rintro rfl; exact hxC hw)
    have h2 : C' ⊆ insert z (insert y' ((insert y (B1.erase z)).erase x)) := by
      intro w hw
      have h := hC's hw
      rw [Finset.mem_insert] at h
      exact hW w (h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
        (by rintro rfl; exact hxC' hw)
    obtain ⟨G, -, hGu⟩ := hcond _ hB3 z hzB3
    have hCC : C = C' := (hGu C ⟨hC, h1⟩).trans (hGu C' ⟨hC', h2⟩).symm
    rw [hCC] at hyC
    have h := hC's hyC
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · exact absurd h.symm hy'y
    · exact absurd h hy1

theorem OMA.solution : type_of% @OMA.S_mo_317062.main := by
  intro α _ _ Δ hempty hdown hpure
  constructor
  · rintro ⟨M, hME, hM⟩ F hF v hv
    have hnot : insert v F ∉ Δ := by
      intro h
      have he := hF.2 _ h (Finset.subset_insert _ _)
      apply hv
      rw [← he]
      exact Finset.mem_insert_self v F
    obtain ⟨C, hCs, hC⟩ := mo317062_minnf Δ _ hnot
    refine ⟨C, ⟨hC, hCs⟩, ?_⟩
    have hcirc : ∀ G, IsMinNonface Δ G → M.IsCircuit (G : Set α) := by
      intro G hG
      rw [Matroid.isCircuit_iff_forall_ssubset]
      refine ⟨?_, ?_⟩
      · rw [Matroid.dep_iff]
        exact ⟨fun h => hG.1 ((hM G).mpr h), by rw [hME]; exact Set.subset_univ _⟩
      · intro I hI
        obtain ⟨H, rfl⟩ : ∃ H : Finset α, (H : Set α) = I := ⟨(Set.toFinite I).toFinset, by simp⟩
        exact (hM H).mp (hG.2 H (Finset.coe_ssubset.mp hI))
    have hFi : M.Indep (F : Set α) := (hM F).mp hF.1
    rintro G ⟨hG, hGs⟩
    have e1 := (hcirc G hG).eq_fundCircuit_of_subset hFi (e := v) (by
      intro w hw
      have h := hGs (Finset.mem_coe.mp hw)
      simpa using h)
    have e2 := (hcirc C hC).eq_fundCircuit_of_subset hFi (e := v) (by
      intro w hw
      have h := hCs (Finset.mem_coe.mp hw)
      simpa using h)
    exact Finset.coe_inj.mp (e1.trans e2.symm)
  · intro hcond
    obtain ⟨F0, hF0, -⟩ := mo317062_facet Δ ∅ hempty
    have hBE := mo317062_BE Δ hdown hpure hcond
    have hex : Matroid.ExchangeProperty (fun S : Set α => ∃ F, IsFacet Δ F ∧ (F : Set α) = S) := by
      rintro X Y ⟨B1, hB1, rfl⟩ ⟨B2, hB2, rfl⟩ a ⟨ha1, ha2⟩
      obtain ⟨y, hy2, hy1, hB⟩ := hBE _ B1 B2 hB1 hB2 rfl a ha1 ha2
      refine ⟨y, ⟨hy2, hy1⟩, insert y (B1.erase a), hB, ?_⟩
      simp [Finset.coe_insert, Finset.coe_erase]
    refine ⟨Matroid.ofExistsFiniteIsBase Set.univ
      (fun S : Set α => ∃ F, IsFacet Δ F ∧ (F : Set α) = S)
      ⟨_, ⟨F0, hF0, rfl⟩, Finset.finite_toSet F0⟩ hex (fun _ _ => Set.subset_univ _), rfl, ?_⟩
    intro s
    rw [Matroid.indep_iff, Matroid.ofExistsFiniteIsBase_isBase]
    constructor
    · intro hs
      obtain ⟨F, hF, hsF⟩ := mo317062_facet Δ s hs
      exact ⟨F, ⟨F, hF, rfl⟩, Finset.coe_subset.mpr hsF⟩
    · rintro ⟨B, ⟨F, hF, rfl⟩, hsF⟩
      exact hdown F s hF.1 (Finset.coe_subset.mp hsF)
