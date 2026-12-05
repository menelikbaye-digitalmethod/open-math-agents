import OMAStatements.S_mo_186301

/-! All graphs of linear maps have the same vertical complement. The modularity
relations identify their classes, even for the zero map and the identity. -/

open OMA.S_mo_186301

private theorem common_complement {A : Type} [Lattice A] [BoundedOrder A] {a b c : A}
    (ha : IsCompl a c) (hb : IsCompl b c) : toSimp A a = toSimp A b := by
  let e (v : A) := Finsupp.single v (1 : ℝ)
  have relation (v : A) : e v + e c - e (v ⊔ c) - e (v ⊓ c) ∈ rel A :=
    Submodule.subset_span (Set.mem_union_right _ ⟨(v,c),rfl⟩)
  have h := (rel A).sub_mem (relation a) (relation b)
  rw [ha.sup_eq_top, hb.sup_eq_top, ha.inf_eq_bot, hb.inf_eq_bot] at h
  apply (Submodule.Quotient.eq (rel A)).2
  convert h using 1
  abel

private theorem graph_complement (f : ℚ →ₗ[ℚ] ℚ) :
    IsCompl f.graph (LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)) := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro ⟨x,y⟩ ⟨hy,hx⟩
    change x = 0 at hx
    change y = f x at hy
    subst x
    simp_all
  · rw [codisjoint_iff_le_sup]
    rintro ⟨x,y⟩ _
    exact Submodule.mem_sup.2 ⟨(x,f x),rfl,(0,y-f x),rfl,by simp⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186301.main) := by
  intro injective
  have eqn := injective _ (common_complement (graph_complement 0) (graph_complement LinearMap.id))
  have mem : ((1,0) : ℚ × ℚ) ∈ (0 : ℚ →ₗ[ℚ] ℚ).graph := rfl
  rw [eqn] at mem
  exact zero_ne_one (show (0:ℚ) = 1 from mem)
