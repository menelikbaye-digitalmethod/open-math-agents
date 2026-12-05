import OMAStatements.S_mo_488526

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_488526.main := by
  let C := AddCommGrpCat.{0}
  let Z : C := AddCommGrpCat.of ℤ
  let Z0 : C := AddCommGrpCat.of PUnit
  have hZ_ne : (𝟙 Z : Z ⟶ Z) ≠ 0 := by
    intro h
    have h1 : (𝟙 Z : Z ⟶ Z) (1 : ℤ) = (0 : Z ⟶ Z) (1 : ℤ) := congrArg (fun f => f (1 : ℤ)) h
    change (1 : ℤ) = 0 at h1
    omega
  let I : OMA.S_mo_488526.CategoryIdeal (Arrow C) :=
    { ideal := fun X Y =>
        { carrier := {h : X ⟶ Y | h.right = 0}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => show (a + b).right = 0 by
            simp [show a.right = 0 from ha, show b.right = 0 from hb]
          neg_mem' := fun {a} ha => show (-a).right = 0 by
            simp [show a.right = 0 from ha] }
      comp_mem_left := fun {_ _ _} g {f} hf => show (g ≫ f).right = 0 by
        simp [show f.right = 0 from hf]
      comp_mem_right := fun {_ _ _} {f} g hf => show (f ≫ g).right = 0 by
        simp [show f.right = 0 from hf] }
  refine ⟨C, inferInstance, inferInstance, I, ?_, ?_, ?_, ?_⟩
  · let X : Arrow C := Arrow.mk (0 : Z ⟶ Z0)
    let u : X ⟶ X := Arrow.homMk (𝟙 Z) (0 : Z0 ⟶ Z0) (by dsimp [X]; simp)
    refine ⟨X, X, u, ?_, ?_⟩
    · intro h
      apply hZ_ne
      simpa [u] using congrArg CommaMorphism.left h
    · change u.right = 0
      simp [u]
  · let Y : Arrow C := Arrow.mk (𝟙 Z)
    refine ⟨Y, Y, 𝟙 Y, ?_⟩
    intro h
    change Arrow.Hom.right (𝟙 Y) = 0 at h
    simp [Y] at h
    exact hZ_ne h
  · let Q := CategoryTheory.Quotient I.toHomRel
    let qF : Arrow C ⥤ Q := CategoryTheory.Quotient.functor I.toHomRel
    have heq_iff : ∀ {X Y : Arrow C} (f g : X ⟶ Y), qF.map f = qF.map g ↔ f.right = g.right := by
      intro X Y f g
      rw [CategoryTheory.Quotient.functor_map_eq_iff]
      change f - g ∈ I.ideal X Y ↔ f.right = g.right
      change f.right - g.right = 0 ↔ f.right = g.right
      exact sub_eq_zero
    have hzero_map : ∀ {X Y : Arrow C}, (0 : qF.obj X ⟶ qF.obj Y) = qF.map 0 := fun {_ _} => rfl
    refine ⟨fun {P₁ P₂} f => ?_⟩
    obtain ⟨u, rfl⟩ := qF.map_surjective f
    let K : Arrow C := Arrow.mk (P₂.as.hom ≫ cokernel.π u.right)
    let p_arr : P₂.as ⟶ K := Arrow.homMk (𝟙 P₂.as.left) (cokernel.π u.right) (by simp [K])
    let g : qF.obj P₂.as ⟶ qF.obj K := qF.map p_arr
    have heq : qF.map u ≫ g = 0 := by
      rw [hzero_map, ← qF.map_comp, heq_iff]
      simp [p_arr]
    let huq_fn : ∀ {Z' : Q} (g' : qF.obj P₂.as ⟶ Z'),
        qF.map u ≫ g' = 0 → u.right ≫ (Quot.out g').right = 0 := by
      intro Z' g' hg'
      have hg'' : qF.map (u ≫ Quot.out g') = qF.map (0 : P₁.as ⟶ Z'.as) := by
        have hq : qF.map (Quot.out g') = g' := Quot.out_eq g'
        rw [qF.map_comp, hq, ← hzero_map]
        exact hg'
      rw [heq_iff] at hg''
      simpa using hg''
    let descFn : {Z' : Q} → (g' : qF.obj P₂.as ⟶ Z') → qF.map u ≫ g' = 0 → (qF.obj K ⟶ Z') :=
      fun {Z'} g' hg' =>
        let q : P₂.as ⟶ Z'.as := Quot.out g'
        let m_arr : K ⟶ Z'.as := Arrow.homMk q.left (cokernel.desc u.right q.right (huq_fn g' hg')) (by
          change q.left ≫ Z'.as.hom =
            (P₂.as.hom ≫ cokernel.π u.right) ≫ cokernel.desc u.right q.right (huq_fn g' hg')
          rw [Category.assoc, cokernel.π_desc, Arrow.w])
        qF.map m_arr
    refine HasColimit.mk ⟨CokernelCofork.ofπ g heq,
      CokernelCofork.IsColimit.ofπ g heq descFn ?_ ?_⟩
    · intro Z' g' hg'
      dsimp [descFn]
      refine Eq.trans ?_ (Quot.out_eq g')
      change qF.map p_arr ≫ qF.map _ = qF.map (Quot.out g')
      rw [← qF.map_comp, heq_iff]
      change cokernel.π u.right ≫ cokernel.desc u.right (Quot.out g').right (huq_fn g' hg') =
        (Quot.out g').right
      rw [cokernel.π_desc]
    · intro Z' g' hg' m hm
      dsimp [descFn]
      have hq : qF.map (Quot.out g') = g' := Quot.out_eq g'
      obtain ⟨m₀, rfl⟩ := qF.map_surjective m
      change qF.map p_arr ≫ qF.map m₀ = g' at hm
      rw [← hq, ← qF.map_comp, heq_iff] at hm
      change cokernel.π u.right ≫ m₀.right = (Quot.out g').right at hm
      rw [heq_iff]
      apply (cancel_epi (cokernel.π u.right)).mp
      change cokernel.π u.right ≫ m₀.right =
        cokernel.π u.right ≫ cokernel.desc u.right (Quot.out g').right (huq_fn g' hg')
      rw [cokernel.π_desc]
      exact hm
  · intro h
    let X : Arrow C := Arrow.mk (0 : Z ⟶ Z)
    let Y : Arrow C := Arrow.mk (𝟙 Z)
    let u : X ⟶ Y := Arrow.homMk (0 : Z ⟶ Z) (𝟙 Z) (by simp [X, Y])
    have hu_ex : u ∈ (OMA.S_mo_488526.exampleIdeal C).ideal X Y :=
      ⟨𝟙 Z, by simp [u, Y]⟩
    rw [← h] at hu_ex
    change u.right = 0 at hu_ex
    simp [u] at hu_ex
    exact hZ_ne hu_ex
