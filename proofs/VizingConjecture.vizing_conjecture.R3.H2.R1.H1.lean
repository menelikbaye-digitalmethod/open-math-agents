import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R1

-- Proof of VizingConjecture.vizing_conjecture.R3.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `VizingConjecture.vizing_conjecture.R3.H2.R1.H1`: establishes the 2-packing lower bound
`|S| * γ(H) ≤ γ(G □ H)`, discharges `γ ≤ 1` and `ρ = γ`, normalizes `2 ≤ γ(G) ≤ γ(H)`, and
transports to concrete `Fin m, Fin n`.
-/

open SimpleGraph
open OMA.R_VizingConjecture_vizing_conjecture_R3 (dominationNumber_boxProd_comm_le)

private lemma dominationNumber_le_of_iso {α α' : Type} [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] {G : SimpleGraph α} {G' : SimpleGraph α'}
    (f : G ≃g G') : G.dominationNumber ≤ G'.dominationNumber := by
  obtain ⟨D', hD', hcard⟩ := exists_isNDominatingSet_dominationNumber G'
  refine (dominationNumber_le_of_isDominating G (D'.image f.symm) fun v => ?_).trans
    (hcard ▸ Finset.card_image_le)
  rcases hD' (f v) with hmem | ⟨w', hw', hadj⟩
  · left
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f v, Finset.mem_coe.mp hmem, f.symm_apply_apply v⟩)
  · right
    refine ⟨f.symm w', Finset.mem_coe.mpr (Finset.mem_image_of_mem f.symm (Finset.mem_coe.mp hw')), ?_⟩
    have h1 : G'.Adj (f v) (f (f.symm w')) := by simpa only [RelIso.apply_symm_apply] using hadj
    exact f.map_adj_iff.mp h1

private lemma dominationNumber_eq_of_iso {α α' : Type} [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] {G : SimpleGraph α} {G' : SimpleGraph α'}
    (f : G ≃g G') : G.dominationNumber = G'.dominationNumber :=
  le_antisymm (dominationNumber_le_of_iso f) (dominationNumber_le_of_iso f.symm)

private lemma card_mul_dominationNumber_le_of_twoPacking
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (S : Finset α)
    (hpack : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y ∧ ∀ z : α, ¬ (G.Adj x z ∧ G.Adj y z)) :
    S.card * H.dominationNumber ≤ (G □ H).dominationNumber := by
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let B : α → Finset (α × β) := fun x => D.filter (fun p => p.1 = x ∨ G.Adj x p.1)
  have hB_dom : ∀ x : α, H.dominationNumber ≤ (B x).card := by
    intro x
    refine (dominationNumber_le_of_isDominating H ((B x).image Prod.snd) fun b => ?_).trans
      Finset.card_image_le
    rcases hD (x, b) with hmem | ⟨⟨a, c⟩, hw, hadj⟩
    · left
      have hBmem : (x, b) ∈ B x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hmem, Or.inl rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hBmem)
    · rcases boxProd_adj.mp hadj with ⟨hxa, hbc⟩ | ⟨hbc, hxa⟩
      · left
        dsimp only at hxa hbc
        have hBmem : (a, c) ∈ B x := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hw, Or.inr hxa⟩
        rw [hbc]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hBmem)
      · right
        dsimp only at hxa hbc
        have hBmem : (a, c) ∈ B x :=
          Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hw, Or.inl hxa.symm⟩
        exact ⟨c, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd hBmem), hbc⟩
  have hdisj : (S : Set α).PairwiseDisjoint B := by
    intro x hx y hy hne
    change Disjoint (B x) (B y)
    rw [Finset.disjoint_left]
    intro p hpx hpy
    have hx' := (Finset.mem_filter.mp hpx).2
    have hy' := (Finset.mem_filter.mp hpy).2
    have hp := hpack x hx y hy hne
    rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2
    · exact hne (h1.symm.trans h2)
    · exact hp.1 (h1 ▸ h2.symm)
    · exact hp.1 (h2 ▸ h1)
    · exact hp.2 p.1 ⟨h1, h2⟩
  have hsub : S.biUnion B ⊆ D := by
    intro p hp
    obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpx).1
  calc S.card * H.dominationNumber
      = ∑ _x ∈ S, H.dominationNumber := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, (B x).card := Finset.sum_le_sum (fun x _ => hB_dom x)
    _ = (S.biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ D.card := Finset.card_le_card hsub
    _ = (G □ H).dominationNumber := hDc

private lemma dominationNumber_eq_zero_of_isEmpty {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hemp : IsEmpty α) : G.dominationNumber = 0 := by
  have h0 : G.dominationNumber ≤ (∅ : Finset α).card :=
    dominationNumber_le_of_isDominating G ∅ (fun v => hemp.elim v)
  simpa using h0

private lemma one_mul_le_of_dom_eq_one {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β)
    (h1 : G.dominationNumber = 1) :
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := by
  have hne : Nonempty α := by
    by_contra h
    have hemp : IsEmpty α := not_nonempty_iff.mp h
    have h0 := dominationNumber_eq_zero_of_isEmpty G hemp
    omega
  obtain ⟨x₀⟩ := hne
  have hpack := card_mul_dominationNumber_le_of_twoPacking G H {x₀} (by
    intro x hx y hy hne
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
    exact absurd rfl hne)
  rw [Finset.card_singleton, ← h1] at hpack
  exact hpack

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1.H1 := by
  intro hmain α β _ _ _ _ G H hGc hHc
  let m : ℕ := Fintype.card α
  let n : ℕ := Fintype.card β
  let eα : α ≃ Fin m := Fintype.equivFin α
  let eβ : β ≃ Fin n := Fintype.equivFin β
  let G' : SimpleGraph (Fin m) := G.comap eα.symm
  let H' : SimpleGraph (Fin n) := H.comap eβ.symm
  let fG : G ≃g G' := ⟨eα, fun {a b} => by simp [G', SimpleGraph.comap_adj]⟩
  let fH : H ≃g H' := ⟨eβ, fun {a b} => by simp [H', SimpleGraph.comap_adj]⟩
  let fGH : (G □ H) ≃g (G' □ H') :=
    ⟨eα.prodCongr eβ, by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [G', H', boxProd_adj]⟩
  have hGdom : G.dominationNumber = G'.dominationNumber := dominationNumber_eq_of_iso fG
  have hHdom : H.dominationNumber = H'.dominationNumber := dominationNumber_eq_of_iso fH
  have hGHdom : (G □ H).dominationNumber = (G' □ H').dominationNumber :=
    dominationNumber_eq_of_iso fGH
  rw [hGdom, hHdom, hGHdom]
  have hG'c : ¬ ∃ c : Fin m → Fin G'.dominationNumber,
      ∀ x y : Fin m, x ≠ y → c x = c y → G'.Adj x y := by
    rintro ⟨c, hc⟩
    apply hGc
    refine ⟨fun x => Fin.cast hGdom.symm (c (eα x)), fun x y hxy hceq => ?_⟩
    have hce : c (eα x) = c (eα y) := by
      have := congrArg Fin.val hceq
      exact Fin.ext this
    have hadj := hc (eα x) (eα y) (fun h => hxy (eα.injective h)) hce
    exact fG.map_adj_iff.mp hadj
  have hH'c : ¬ ∃ d : Fin n → Fin H'.dominationNumber,
      ∀ x y : Fin n, x ≠ y → d x = d y → H'.Adj x y := by
    rintro ⟨d, hd⟩
    apply hHc
    refine ⟨fun x => Fin.cast hHdom.symm (d (eβ x)), fun x y hxy hdeq => ?_⟩
    have hde : d (eβ x) = d (eβ y) := by
      have := congrArg Fin.val hdeq
      exact Fin.ext this
    have hadj := hd (eβ x) (eβ y) (fun h => hxy (eβ.injective h)) hde
    exact fH.map_adj_iff.mp hadj
  by_cases hG0 : G'.dominationNumber = 0
  · rw [hG0, zero_mul]; exact Nat.zero_le (G' □ H').dominationNumber
  by_cases hH0 : H'.dominationNumber = 0
  · rw [hH0, mul_zero]; exact Nat.zero_le (G' □ H').dominationNumber
  by_cases hG1 : G'.dominationNumber = 1
  · exact one_mul_le_of_dom_eq_one G' H' hG1
  by_cases hH1 : H'.dominationNumber = 1
  · rw [mul_comm]
    exact (one_mul_le_of_dom_eq_one H' G' hH1).trans (dominationNumber_boxProd_comm_le G' H')
  by_cases hGp : ∃ S : Finset (Fin m), S.card = G'.dominationNumber ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G'.Adj x y ∧ ∀ z : Fin m, ¬ (G'.Adj x z ∧ G'.Adj y z)
  · obtain ⟨S, hSc, hSp⟩ := hGp
    rw [← hSc]
    exact card_mul_dominationNumber_le_of_twoPacking G' H' S hSp
  by_cases hHp : ∃ T : Finset (Fin n), T.card = H'.dominationNumber ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ H'.Adj x y ∧ ∀ z : Fin n, ¬ (H'.Adj x z ∧ H'.Adj y z)
  · obtain ⟨T, hTc, hTp⟩ := hHp
    rw [mul_comm, ← hTc]
    exact (card_mul_dominationNumber_le_of_twoPacking H' G' T hTp).trans
      (dominationNumber_boxProd_comm_le G' H')
  have hG2 : 2 ≤ G'.dominationNumber := by omega
  have hH2 : 2 ≤ H'.dominationNumber := by omega
  by_cases hle : G'.dominationNumber ≤ H'.dominationNumber
  · exact hmain m n G' H' hG2 hle hG'c hH'c hGp hHp
  · rw [mul_comm]
    exact (hmain n m H' G' hH2 (by omega) hH'c hG'c hHp hGp).trans
      (dominationNumber_boxProd_comm_le G' H')
