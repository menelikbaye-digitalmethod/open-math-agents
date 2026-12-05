import OMAReductions.R_mo_241958_R1

open OMA.S_mo_241958

private theorem allPortPairs : ∀ u v : Fin 3, u < v → checkPortPair u v := by decide

variable {V : Type*} {t : ℕ}

private theorem only_gadget_triangles (G : SimpleGraph V) (loc : (Fin t × Fin 3) ↪ V)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False)
    (x y z : V ⊕ (Fin t × Fin 3))
    (hxy : edge G loc x y) (hyz : edge G loc y z) (hzx : edge G loc z x) :
    ∃ (i : Fin t) (a b c : Fin 3), x = .inr (i,a) ∧ y = .inr (i,b) ∧ z = .inr (i,c) ∧
      a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  have loop (v : V) : ¬ G.Adj v v := G.loopless.irrefl v
  have inj := loc.injective
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      cases z with
      | inl z => exact (ht x y z hxy hyz hzx).elim
      | inr z =>
        change loc z = y at hyz
        change loc z = x at hzx
        exact (loop x (show G.Adj x x from (hyz.symm.trans hzx) ▸ hxy)).elim
    | inr y =>
      cases z with
      | inl z =>
        change loc y = x at hxy
        change loc y = z at hyz
        exact (loop x (show G.Adj x x from (hyz.symm.trans hxy) ▸ hzx)).elim
      | inr z =>
        change loc y = x at hxy
        change loc z = x at hzx
        exact (hyz.2 (congrArg Prod.snd (inj (hxy.trans hzx.symm)))).elim
  | inr x =>
    cases y with
    | inl y =>
      cases z with
      | inl z =>
        change loc x = y at hxy
        change loc x = z at hzx
        exact (loop y (show G.Adj y y from (hzx.symm.trans hxy) ▸ hyz)).elim
      | inr z =>
        change loc x = y at hxy
        change loc z = y at hyz
        exact (hzx.2 (congrArg Prod.snd (inj (hyz.trans hxy.symm)))).elim
    | inr y =>
      cases z with
      | inl z =>
        change loc y = z at hyz
        change loc x = z at hzx
        exact (hxy.2 (congrArg Prod.snd (inj (hzx.trans hyz.symm)))).elim
      | inr z =>
        refine ⟨x.1,x.2,y.2,z.2,rfl,?_,?_,hxy.2,hyz.2,hzx.2⟩
        · rw [hxy.1]
        · rw [← hzx.1]


theorem OMA.solution : OMA.R_mo_241958_R1.H2 := by
  exact ⟨allPortPairs, fun n t G loc ht x y z => only_gadget_triangles G loc ht x y z⟩
