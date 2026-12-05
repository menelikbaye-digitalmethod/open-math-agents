import OMAStatements.S_oeis_a347699

open OMA.S_oeis_a347699

private def S1 (k : ℕ) : Columns k :=
  (Finset.univ : Finset (Fin k)).val.map singletonColumn

private lemma S1_card (k : ℕ) : Multiset.card (S1 k) = k := by
  simp [S1]

private lemma singletonColumn_injective (k : ℕ) : Function.Injective (@singletonColumn k) := by
  intro i j h
  have := congrArg Subtype.val h
  simpa [singletonColumn] using this

private lemma S1_nodup (k : ℕ) : (S1 k).Nodup :=
  Multiset.Nodup.map (singletonColumn_injective k) Finset.univ.nodup

private lemma S1_le (k : ℕ) (m : Columns k) (h : ∀ i, singletonColumn i ∈ m) : S1 k ≤ m := by
  rw [Multiset.le_iff_subset (S1_nodup k)]
  intro x hx
  simp only [S1, Multiset.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact h i

private lemma S1_mem (k : ℕ) (i : Fin k) : singletonColumn i ∈ S1 k := by
  simp only [S1, Multiset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma relabel_singleton (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    relabel σ (singletonColumn i) = singletonColumn (σ i) := by
  apply Subtype.ext
  simp [relabel, singletonColumn]

private lemma S1_map (k : ℕ) (σ : Equiv.Perm (Fin k)) : (S1 k).map (relabel σ) = S1 k := by
  have h1 : (S1 k).map (relabel σ) =
      ((Finset.univ : Finset (Fin k)).val.map σ).map singletonColumn := by
    simp only [S1, Multiset.map_map, Function.comp_def, relabel_singleton]
  rw [h1, Multiset.map_univ_val_equiv]
  rfl

private def E (k l : ℕ) : nonzeroMatrices k l ≃ minimalCovers k l where
  toFun m := ⟨m.val + S1 k, by
    refine ⟨?_, ?_⟩
    · rw [Multiset.card_add, m.prop, S1_card]; omega
    · intro i
      exact Multiset.mem_add.mpr (Or.inr (S1_mem k i))⟩
  invFun c := ⟨c.val - S1 k, by
    rw [Multiset.card_sub (S1_le k c.val c.prop.2), c.prop.1, S1_card]
    omega⟩
  left_inv m := by
    apply Subtype.ext
    simp
  right_inv c := by
    apply Subtype.ext
    exact tsub_add_cancel_of_le (S1_le k c.val c.prop.2)

theorem OMA.solution : type_of% @OMA.S_oeis_a347699.main := by
  intro k l _
  refine ⟨Quot.congr (E k l) ?_⟩
  intro a b
  show (∃ σ : Equiv.Perm (Fin k), a.val.map (relabel σ) = b.val) ↔
    ∃ σ : Equiv.Perm (Fin k), (a.val + S1 k).map (relabel σ) = b.val + S1 k
  simp only [Multiset.map_add, S1_map, add_left_inj]
