import OMAStatements.S_mo_412664

open OMA.S_mo_412664

private lemma prec_of_subset {n : ℕ} {x y : Finset (Fin n)} (hxy : x ⊆ y) : prec x y := by
  refine ⟨Finset.card_le_card hxy, fun k hx hy => ?_⟩
  by_contra hlt
  push Not at hlt
  let a := x.orderEmbOfFin rfl ⟨x.card - 1 - k, by omega⟩
  let b := y.orderEmbOfFin rfl ⟨y.card - 1 - k, by omega⟩
  have hba : b < a := hlt
  let S : Finset (Fin n) := x.filter (fun u => a ≤ u)
  let T : Finset (Fin n) := y.filter (fun u => b < u)
  have hST : S ⊆ T := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hxy hu.1, lt_of_lt_of_le hba hu.2⟩
  have hS_card : k + 1 ≤ S.card := by
    let f : Fin (k + 1) → Fin n := fun j => x.orderEmbOfFin rfl ⟨x.card - 1 - j.val, by omega⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hj
      have := (x.orderEmbOfFin rfl).injective hj
      have hval := congrArg Fin.val this
      dsimp only at hval
      ext
      omega
    have hf_mem : ∀ j : Fin (k + 1), f j ∈ S := by
      intro j
      rw [Finset.mem_filter]
      refine ⟨Finset.orderEmbOfFin_mem x rfl _, ?_⟩
      change x.orderEmbOfFin rfl ⟨x.card - 1 - k, _⟩ ≤ x.orderEmbOfFin rfl ⟨x.card - 1 - j.val, _⟩
      exact (x.orderEmbOfFin rfl).monotone (by show x.card - 1 - k ≤ x.card - 1 - j.val; omega)
    have hsub : (Finset.univ : Finset (Fin (k + 1))).image f ⊆ S := by
      intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact hf_mem j
    calc k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := (Finset.card_fin _).symm
      _ = ((Finset.univ : Finset (Fin (k + 1))).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hT_card : T.card ≤ k := by
    let g : Fin k → Fin n := fun j => y.orderEmbOfFin rfl ⟨y.card - 1 - j.val, by omega⟩
    have hsub : T ⊆ (Finset.univ : Finset (Fin k)).image g := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hmem_range : u ∈ Set.range (y.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hu.1
      obtain ⟨idx, rfl⟩ := hmem_range
      have hlt_idx : (⟨y.card - 1 - k, by omega⟩ : Fin y.card) < idx :=
        (y.orderEmbOfFin rfl).lt_iff_lt.mp hu.2
      have hval_lt : y.card - 1 - k < idx.val := hlt_idx
      refine Finset.mem_image.mpr ⟨⟨y.card - 1 - idx.val, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [g]
      congr 1
      ext
      dsimp only
      omega
    calc T.card ≤ ((Finset.univ : Finset (Fin k)).image g).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
  have hle := Finset.card_le_card hST
  omega

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have hsub_anti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    intro x hx y hy hne hxy
    exact hA hx hy hne (prec_of_subset hxy)
  simpa using hsub_anti.sperner
