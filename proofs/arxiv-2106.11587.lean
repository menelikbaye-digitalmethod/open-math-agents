import OMAStatements.S_arxiv_2106_11587

open OMA.S_arxiv_2106_11587 Finset
open scoped BigOperators

private theorem dimension {F : Type} [Field F] (n : ℕ) :
    Module.finrank F (Fin n → F) = n := by simp

private theorem candidate_top {F : Type} [Field F] {A C : Operator F}
    {W : Submodule F (Fin C.1 → F)} (e : (Fin A.1 → F) ≃ₗ[F] W)
    (h : C.1 ≤ A.1) : W = ⊤ := by
  have heq := e.finrank_eq
  have hW := W.finrank_le
  rw [dimension] at heq hW
  apply Submodule.eq_top_of_finrank_eq
  rw [dimension]
  omega

private theorem character_diagonal {F : Type} [Field F] [Finite F]
    (C : Operator F) : character C C = 1 := by
  have htop : ∃ e : (Fin C.1 → F) ≃ₗ[F] (⊤ : Submodule F (Fin C.1 → F)),
      ∀ x, (e (C.2 x) : Fin C.1 → F) = C.2 (e x) :=
    ⟨Submodule.topEquiv.symm, fun _ => rfl⟩
  let T := {W : Submodule F (Fin C.1 → F) //
    ∃ e : (Fin C.1 → F) ≃ₗ[F] W, ∀ x, (e (C.2 x) : Fin C.1 → F) = C.2 (e x)}
  let t : T := ⟨⊤, htop⟩
  have hall (s : T) : s = t :=
    Subtype.ext (candidate_top s.2.choose le_rfl)
  let e : T ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => t
      left_inv := fun s => (hall s).symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp)

private theorem character_zero {F : Type} [Field F] [Finite F] {A C : Operator F}
    (h : C.1 ≤ A.1) (hn : ¬ Similar A C) : character A C = 0 := by
  have hEmpty : IsEmpty {W : Submodule F (Fin C.1 → F) //
      ∃ e : (Fin A.1 → F) ≃ₗ[F] W, ∀ x, (e (A.2 x) : Fin C.1 → F) = C.2 (e x)} := by
    constructor
    rintro ⟨W, hw⟩
    obtain ⟨e, he⟩ := hw
    have hW := candidate_top e h
    subst W
    exact hn ⟨e.trans Submodule.topEquiv, he⟩
  exact Nat.card_of_isEmpty

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11587.main := by
  classical
  intro F _ _ I _ A B C r huniq hexpand i
  have hterm (j : I) :
      r j * (character (C j) (C i) : ℤ) =
        (if j = i then r i else 0) +
          (if (C j).1 < (C i).1 then r j * (character (C j) (C i) : ℤ) else 0) := by
    by_cases h : j = i
    · subst j
      simp [character_diagonal]
    · by_cases hs : (C j).1 < (C i).1
      · simp [h, hs]
      · simp [h, hs, character_zero (le_of_not_gt hs) (fun hh => h (huniq j i hh))]
  have he := hexpand (C i)
  rw [Finset.sum_congr rfl (fun j _ => hterm j)] at he
  rw [sum_add_distrib] at he
  simp only [sum_ite_eq', mem_univ, if_true] at he
  omega
