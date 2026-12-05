import OMAStatements.S_oeis_a378174

namespace OMA.Helpers_a378174

open OMA.S_oeis_a378174

/-- The all-white 6 X 6 grid. -/
def W6 : Fin 6 → Fin 6 → Bool := fun _ _ => true

theorem adj_symm {n : ℕ} (g : Fin n → Fin n → Bool) (p q : Fin n × Fin n) (h : adj g p q) :
    adj g q p := by
  unfold adj at *
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  rcases h3 with ⟨e, f⟩ | ⟨e, f⟩
  · exact Or.inl ⟨e.symm, f.symm⟩
  · exact Or.inr ⟨e.symm, f.symm⟩

theorem rev {n : ℕ} (g : Fin n → Fin n → Bool) {x y : Fin n × Fin n}
    (h : Relation.ReflTransGen (adj g) x y) : Relation.ReflTransGen (adj g) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm g _ _ hbc) ih

theorem reach (i j : ℕ) (hi : i < 6) (hj : j < 6) :
    Relation.ReflTransGen (adj W6) (0, 0) (⟨i, hi⟩, ⟨j, hj⟩) := by
  induction i with
  | zero =>
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      refine (ih (by omega)).tail ?_
      simp [adj, W6]
  | succ i ih =>
    refine (ih (by omega)).tail ?_
    simp [adj, W6]

theorem W6_adm : Admissible W6 := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> decide +kernel
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;> decide +kernel
  · intro p q _ _
    have hp := reach p.1.val p.2.val p.1.isLt p.2.isLt
    have hq := reach q.1.val q.2.val q.1.isLt q.2.isLt
    exact (rev W6 hp).trans hq

theorem W6_clues : clues W6 = 12 := by decide +kernel

theorem clues_le {n : ℕ} (g : Fin n → Fin n → Bool) : clues g ≤ 2 * (n * n) := by
  unfold clues
  have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n))
    (fun p => acrossStart g p.1 p.2)
  have h2 := Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n))
    (fun p => downStart g p.1 p.2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1 h2
  omega

theorem bdd (n : ℕ) : BddAbove {c : ℕ | ∃ g : Fin n → Fin n → Bool, Admissible g ∧ clues g = c} :=
  ⟨2 * (n * n), by
    rintro c ⟨g, -, rfl⟩
    exact clues_le g⟩

theorem a6 : 12 ≤ a 6 :=
  le_csSup (bdd 6) ⟨W6, W6_adm, W6_clues⟩

theorem clues1 (g : Fin 1 → Fin 1 → Bool) : clues g ≤ 2 := by
  have : ∀ g : Fin 1 → Fin 1 → Bool, clues g ≤ 2 := by decide +kernel
  exact this g

theorem a1 : a 1 ≤ 2 := by
  apply csSup_le
  · exact ⟨0, fun _ _ => false, by
      refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
      · intro i j _ _ hs
        exact absurd hs.1 (by simp [cellAt])
      · intro i j _ _ hs
        exact absurd hs.1 (by simp [cellAt])
      · intro p _ hp; simp at hp, by decide +kernel⟩
  · rintro c ⟨g, -, rfl⟩
    exact clues1 g

end OMA.Helpers_a378174

open OMA.S_oeis_a378174 OMA.Helpers_a378174 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378174.main) := by
  intro h
  have h6 := h.1 6 (le_refl 6) (by decide) (by decide) (by decide) (by decide)
  have e6 := a6
  have e1 := a1
  norm_num at h6
  omega
