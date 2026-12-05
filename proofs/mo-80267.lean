import OMAStatements.S_mo_80267

open OMA.S_mo_80267

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80267.main) := by
  have bound (t : Strategy) (a b : ℕ) (h : Valid a b t) :
      (a<b → a≤cost t) ∧ (a+2≤b → a+1≤cost t) ∧ (a+3≤b → 2*a+2≤cost t) := by
    induction t generalizing a b with
    | leaf => simp only [Valid] at h; omega
    | guess p l r il ir =>
      obtain ⟨ap,pb,hl,hr⟩ := h
      obtain ⟨L,_,_⟩ := il _ _ hl
      obtain ⟨R,S,_⟩ := ir _ _ hr
      simp only [cost]
      omega
  let s := Strategy.guess 1 .leaf (.guess 3 .leaf .leaf)
  let t := Strategy.guess 3 (.guess 1 .leaf .leaf) .leaf
  have best (u : Strategy) (v : Valid 1 4 u) (c : cost u = 4) : IsOptimal 4 u :=
    ⟨v,fun w hw => c ▸ (bound w 1 4 hw).2.2 (by decide)⟩
  intro all
  have := all 4 s t (best s (by simp [s,Valid]) rfl) (best t (by simp [t,Valid]) rfl)
  exact (by decide : (some 1 : Option ℕ) ≠ some 3) this
