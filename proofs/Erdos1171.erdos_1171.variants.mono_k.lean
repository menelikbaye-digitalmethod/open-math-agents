import FormalConjectures.ErdosProblems.«1171»

/-! Transport the coloring along the order isomorphism between the two universe copies of `ω₁ ^ 2`.
A color not below `j` is never used, so its clique has at most one vertex, not three. -/

open Ordinal Cardinal

theorem OMA.solution : type_of% @Erdos1171.erdos_1171.variants.mono_k := by
  intro j k l h c
  obtain ⟨r⟩ := lift_type_eq.{_, _, 0}.1 (show lift.{u_2} (typeLT (ω_ 1 ^ 2 : Ordinal.{u_1}).ToType) = lift.{u_1} (typeLT (ω_ 1 ^ 2 : Ordinal.{u_2}).ToType) by simp [pow_two])
  let g (A : Set _) : (· < · : A → A → Prop) ≃r (· < · : r '' A → _ → Prop) := ⟨r.toEquiv.image A, r.map_rel_iff⟩
  obtain ⟨A, m, t⟩ | ⟨i, A, m, t⟩ := h fun p => Fin.castLE (by omega) (c (p.map r))
  on_goal 1 =>
    refine .inl ⟨r '' A, ?_, Ordinal.lift_inj.{u_1}.1 (by simpa [t] using (g A).ordinal_lift_type_eq.symm)⟩
  on_goal 2 =>
    have q : i < j := by
      by_contra q
      have s : A.Subsingleton := fun x a y b => by
        by_contra n
        have := congrArg Fin.val (m x a y b n)
        have := (c (s(x, y).map r)).2
        simp at *
        omega
      have := t ▸ s.cardinalMk_le_one
      norm_num at this
    refine .inr ⟨⟨i, q⟩, r '' A, ?_, Cardinal.lift_inj.{u_2, u_1}.1 (by
      simpa [t] using Cardinal.mk_image_eq_lift r A r.injective)⟩
  all_goals
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩ n
    exact Fin.ext (congrArg Fin.val (m x a y b (n <| congrArg r ·)) :)
