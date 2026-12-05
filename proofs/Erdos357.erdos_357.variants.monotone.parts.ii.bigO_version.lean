import FormalConjectures.ErdosProblems.«357»

/-! Shorter proof of Erdős Problem 357 (monotone `bigO` version) with answer `n ↦ √n`.
Distinct-length contiguous sums of `n - ⌊√n⌋ + 1, ..., n` are separated by `⌊√n⌋² ≤ n`,
and equal-length distinct intervals are strictly ordered on their symmetric differences. -/

noncomputable def OMA.answer : ℕ → ℝ := fun n ↦ √(n : ℝ)

open Finset Filter Asymptotics in
theorem OMA.solution : Erdos357.erdos_357.variants.monotone.parts.ii.bigO_version.answer = OMA.answer →
    type_of% @Erdos357.erdos_357.variants.monotone.parts.ii.bigO_version := by
  intro h; rw [h]
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hle : n.sqrt ≤ Erdos357.h n := by
    let a : Fin n.sqrt → ℤ := fun i => (n : ℤ) - n.sqrt + 1 + i.1
    refine le_csSup ⟨n, ?_⟩ ⟨a, ?_, ?_, ?_⟩
    · rintro k ⟨b, hbR, _, hbS⟩
      have hinj : Function.Injective b := fun i j hij => singleton_injective <| hbS
        (by simpa using Set.ordConnected_singleton) (by simpa using Set.ordConnected_singleton)
        (by simp [hij])
      have hc := card_le_card (show univ.image b ⊆ Icc (1 : ℤ) n by
        intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact mem_Icc.2 (hbR ⟨i, rfl⟩))
      rw [card_image_of_injective _ hinj] at hc
      simpa [Int.card_Icc] using hc
    · rintro _ ⟨i, rfl⟩; have := Nat.sqrt_le_self n; have := i.2; simp only [a, Set.mem_Icc]; omega
    · intro i j hij; simp only [a]; have : i.1 ≤ j.1 := hij; omega
    · intro J hJ K hK hsum
      have hbnd (L : Finset (Fin n.sqrt)) :
          (L.card : ℤ) * ((n : ℤ) - n.sqrt + 1) ≤ ∑ i ∈ L, a i ∧ ∑ i ∈ L, a i ≤ (L.card : ℤ) * n :=
        ⟨by simpa using sum_le_sum fun (i : Fin n.sqrt) _ => show (n : ℤ) - n.sqrt + 1 ≤ a i by simp [a],
         by simpa using sum_le_sum fun (i : Fin n.sqrt) _ => show a i ≤ n by have := i.2; simp [a]; omega⟩
      have hne_len {A B : Finset (Fin n.sqrt)} (hAB : A.card < B.card) : ∑ i ∈ A, a i ≠ ∑ i ∈ B, a i := by
        have h1 : (A.card : ℤ) + 1 ≤ B.card := by exact_mod_cast hAB
        have h2 : (B.card : ℤ) ≤ n.sqrt := by exact_mod_cast (by simpa using card_le_univ B : B.card ≤ n.sqrt)
        have h3 : (n.sqrt : ℤ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
        nlinarith [(hbnd A).2, (hbnd B).1]
      have hcard : J.card = K.card := by
        rcases lt_trichotomy J.card K.card with h | h | h
        · exact (hne_len h hsum).elim
        · exact h
        · exact (hne_len h hsum.symm).elim
      by_contra hne
      have hJK : (J \ K).Nonempty := sdiff_nonempty.2 fun h => hne (eq_of_subset_of_card_le h hcard.ge)
      have hKJ : (K \ J).Nonempty := sdiff_nonempty.2 fun h => hne (eq_of_subset_of_card_le h hcard.le).symm
      have hcd : (J \ K).card = (K \ J).card := by
        have h1 := card_sdiff_add_card_inter J K
        have h2 := card_sdiff_add_card_inter K J
        rw [inter_comm] at h2; omega
      have hsep {A B : Finset (Fin n.sqrt)} (hA : (A : Set (Fin n.sqrt)).OrdConnected)
          (hAB : (A \ B).Nonempty) (hBA : (B \ A).Nonempty) (hc : (A \ B).card = (B \ A).card)
          (hlt : (A \ B).min' hAB < (B \ A).min' hBA) : ∑ i ∈ A, a i < ∑ i ∈ B, a i := by
        set b := (B \ A).min' hBA
        have hltA : ∀ x ∈ A \ B, a x < a b := fun x hx => by
          have hxb : x < b := lt_of_not_ge fun hbx => (mem_sdiff.1 (min'_mem _ hBA)).2 <|
            hA.out (mem_sdiff.1 (min'_mem _ hAB)).1 (mem_sdiff.1 hx).1 ⟨hlt.le, hbx⟩
          simp only [a]; have : x.1 < b.1 := hxb; omega
        have hleB : ∀ y ∈ B \ A, a b ≤ a y := fun y hy => by
          have hby : b ≤ y := min'_le _ _ hy
          simp only [a]; have : b.1 ≤ y.1 := hby; omega
        have hs1 : ∑ x ∈ A \ B, a x < (A \ B).card • a b := by
          simpa using sum_lt_sum_of_nonempty hAB hltA
        have hs2 : (B \ A).card • a b ≤ ∑ y ∈ B \ A, a y := by
          simpa using sum_le_sum hleB
        have h1 : ∑ x ∈ A \ B, a x + ∑ x ∈ A ∩ B, a x = ∑ x ∈ A, a x := by
          rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
        have h2 : ∑ x ∈ B \ A, a x + ∑ x ∈ B ∩ A, a x = ∑ x ∈ B, a x := by
          rw [← sum_union (disjoint_sdiff_inter B A), sdiff_union_inter]
        rw [inter_comm] at h2
        linarith [hc ▸ hs1, hs2]
      rcases lt_trichotomy ((J \ K).min' hJK) ((K \ J).min' hKJ) with h | h | h
      · exact (hsep hJ hJK hKJ hcd h).ne hsum
      · exact (mem_sdiff.1 (min'_mem _ hKJ)).2 (h ▸ (mem_sdiff.1 (min'_mem _ hJK)).1)
      · exact (hsep hK hKJ hJK hcd.symm h).ne hsum.symm
  have h1 : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast Nat.sqrt_pos.2 hn
  have h2 : √(n : ℝ) < (n.sqrt : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).2 <| by
    exact_mod_cast (show n < (n.sqrt + 1) ^ 2 by simpa [pow_two] using Nat.lt_succ_sqrt n)
  have h3 : (n.sqrt : ℝ) ≤ Erdos357.h n := by exact_mod_cast hle
  simpa [OMA.answer, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
    (by nlinarith : √(n : ℝ) ≤ 2 * Erdos357.h n)
