import OMAReductions.R_wp_frankl_conjecture_R1

-- Step wp-frankl-conjecture.R1.H1: hypothesis H1 of reduction wp-frankl-conjecture.R1
-- Credit: @nnkostov

/-!
# Sarvate-Renaud Case of Frankl's Union-Closed Sets Conjecture (Set Version)

If a finite union-closed family `F : Finset (Set α)` contains a set `S = {x, y}`
(covering both singletons `x = y` and pairs `x ≠ y`), then either `x` or `y` belongs
to at least half of the sets in `F`. The map `A ↦ A ∪ {x, y}` embeds the subfamily
containing neither `x` nor `y` injectively into the subfamily containing both,
yielding `|F| ≤ |F_x| + |F_y|`.
-/

open Classical in
theorem OMA.solution : OMA.R_wp_frankl_conjecture_R1.H1 := by
  intro α F huc ⟨S, hSF, x, y, hSxy⟩
  subst hSxy
  let X := F.filter (fun A => x ∈ A)
  let Y := F.filter (fun A => y ∈ A)
  have hinj : (F.filter fun A => x ∉ A ∧ y ∉ A).card ≤ (X ∩ Y).card := by
    refine Finset.card_le_card_of_injOn (· ∪ {x, y}) (fun A hA => ?_) (fun A hA B hB hAB => ?_)
    · simp only [X, Y, Finset.mem_coe, Finset.mem_filter, Finset.mem_inter] at hA ⊢
      have := huc A hA.1 _ hSF
      exact ⟨⟨this, by simp⟩, this, by simp⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hA hB
      ext z
      have := Set.ext_iff.mp hAB z
      by_cases hzx : z = x
      · subst hzx; simp_all
      by_cases hzy : z = y
      · subst hzy; simp_all
      simpa [hzx, hzy] using this
  have h := Finset.card_union_add_card_inter X Y
  have h3 := (Finset.card_le_card (show F ⊆ X ∪ Y ∪ F.filter fun A => x ∉ A ∧ y ∉ A from
    fun A hA => by simp only [X, Y, Finset.mem_union, Finset.mem_filter]; tauto)).trans
    (Finset.card_union_le _ _)
  have h4 := Finset.card_union_le X Y
  by_contra hc
  push Not at hc
  have : 2 * X.card < F.card := hc x
  have : 2 * Y.card < F.card := hc y
  omega
