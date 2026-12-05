import OMAStatements.S_mo_391406
import Mathlib

private lemma key {R : Type} [CommRing R] (t : R) {n : ℕ} (F G : Finset (Fin n)) :
    (∑ s ∈ Finset.Icc F G, t ^ (s.card - F.card) * (-t) ^ (G.card - s.card))
      = if F = G then 1 else 0 := by
  by_cases h : F ⊆ G
  · have hd : ∀ u ∈ (G \ F).powerset, Disjoint F u := fun u hu =>
      Disjoint.mono_right (Finset.mem_powerset.mp hu) disjoint_sdiff_self_right
    have hinj : Set.InjOn (fun u => F ∪ u) ((G \ F).powerset : Set (Finset (Fin n))) := by
      intro u hu v hv e
      have e' : (F ∪ u) \ F = (F ∪ v) \ F := congrArg (fun x => x \ F) e
      rwa [Finset.union_sdiff_cancel_left (hd u hu),
        Finset.union_sdiff_cancel_left (hd v hv)] at e'
    have e : ∀ u ∈ (G \ F).powerset,
        t ^ ((F ∪ u).card - F.card) * (-t) ^ (G.card - (F ∪ u).card)
          = t ^ u.card * (-t) ^ ((G \ F).card - u.card) := by
      intro u hu
      have hc := Finset.card_sdiff_add_card_eq_card h
      rw [Finset.card_union_of_disjoint (hd u hu)]
      have h1 : F.card + u.card - F.card = u.card := by omega
      have h2 : G.card - (F.card + u.card) = (G \ F).card - u.card := by omega
      rw [h1, h2]
    rw [Finset.Icc_eq_image_powerset h, Finset.sum_image hinj, Finset.sum_congr rfl e,
      Finset.sum_pow_mul_eq_add_pow, add_neg_cancel]
    have hz : (G \ F).card = 0 ↔ F = G := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      refine ⟨fun h' => Finset.Subset.antisymm h h', fun e => ?_⟩
      subst e
      exact Finset.Subset.refl _
    split_ifs with h'
    · rw [hz.mpr h', pow_zero]
    · rw [zero_pow (mt hz.mp h')]
  · rw [Finset.Icc_eq_empty h, Finset.sum_empty, if_neg]
    rintro rfl
    exact h (Finset.Subset.refl _)

open OMA.S_mo_391406 in
theorem OMA.solution : type_of% @OMA.S_mo_391406.main := by
  intro R _ t d
  have hn : oddNegated t d = codimMatrix (-t) d := by
    ext F G
    by_cases h1 : F.1 ⊆ G.1
    · rcases Nat.even_or_odd (G.1.card - F.1.card) with h2 | h2
      · simp [oddNegated, codimMatrix, h1, h2.neg_pow, Nat.not_odd_iff_even.mpr h2]
      · simp [oddNegated, codimMatrix, h1, h2, h2.neg_pow]
    · simp [oddNegated, codimMatrix, h1]
  have h : ∀ s : R, codimMatrix s d * codimMatrix (-s) d = 1 := by
    intro s
    ext F G
    let f : Finset (Fin (d + 1)) → R := fun H =>
      if H ∈ Finset.Icc F.1 G.1 then s ^ (H.card - F.1.card) * (-s) ^ (G.1.card - H.card)
      else 0
    have hf : ∀ H : Face d, codimMatrix s d F H * codimMatrix (-s) d H G = f H.1 := by
      intro H
      by_cases h1 : F.1 ⊆ H.1 <;> by_cases h2 : H.1 ⊆ G.1 <;>
        simp [codimMatrix, f, h1, h2, Finset.le_eq_subset]
    have hs : Finset.univ.filter (fun H : Finset (Fin (d + 1)) => H.Nonempty)
        ∩ Finset.Icc F.1 G.1 = Finset.Icc F.1 G.1 :=
      Finset.inter_eq_right.mpr fun H hH => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.Nonempty.mono (Finset.mem_Icc.mp hH).1 F.2⟩
    rw [Matrix.mul_apply, Fintype.sum_congr _ _ hf,
      ← Finset.sum_subtype (Finset.univ.filter (fun H : Finset (Fin (d + 1)) => H.Nonempty))
        (fun x => by simp) f]
    simp only [f]
    rw [Finset.sum_ite_mem, hs, key, Matrix.one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  rw [hn]
  exact ⟨h t, by simpa only [neg_neg] using h (-t)⟩
