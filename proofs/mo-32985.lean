import OMAStatements.S_mo_32985

open OMA.S_mo_32985

private def copyIn {U V : Type} (G : SimpleGraph U) (F : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ e : U ↪ V, (∀ x, e x ∈ A) ∧ ∀ x y, F.Adj (e x) (e y) ↔ G.Adj x y

private def productGraph {U V : Type} (G : SimpleGraph U) (F : SimpleGraph V) :
    SimpleGraph (U × V) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ F.Adj x.2 y.2)
  symm := ⟨by rintro x y (h | ⟨h, a⟩); exact Or.inl h.symm; exact Or.inr ⟨h.symm, a.symm⟩⟩
  loopless := ⟨by intro x; simp⟩

private theorem sparse {m : ℕ} (G : SimpleGraph (Fin m)) (d : ℕ) :
    ∃ (V : Type) (inst : Fintype V) (F : SimpleGraph V),
      Fintype.card V = 2 * m^d ∧ ∀ A : Finset V,
        ¬ copyIn G F A → A.card ≤ 2 * (m-1)^d := by
  classical
  induction d with
  | zero =>
    exact ⟨Fin 2, inferInstance, ⊥, by simp, fun A _ => by simpa using A.card_le_univ⟩
  | succ d ih =>
    obtain ⟨V, inst, F, size, bound⟩ := ih
    letI := inst
    refine ⟨Fin m × V, inferInstance, productGraph G F, by simp [size, pow_succ]; ring, ?_⟩
    intro A absent
    let used := A.image Prod.fst
    have missed : used ≠ Finset.univ := by
      intro full
      have all (x : Fin m) : ∃ y : V, (x,y) ∈ A := by
        have mem : x ∈ used := full ▸ Finset.mem_univ x
        obtain ⟨⟨i,y⟩, h, rfl⟩ := Finset.mem_image.mp mem
        exact ⟨y,h⟩
      choose y hy using all
      let e : Fin m ↪ Fin m × V := ⟨fun i => (i,y i), fun _ _ h => congrArg Prod.fst h⟩
      apply absent
      refine ⟨e, hy, ?_⟩
      intro i j
      by_cases h : i = j
      · subst j; simp
      · change (G.Adj i j ∨ (i = j ∧ _)) ↔ _
        simp [h]
    have smaller : used.card ≤ m-1 := by
      have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ used, missed⟩)
      simp at h
      omega
    have fiber (a : Fin m) : (A.filter (fun p => p.1 = a)).card ≤ 2 * (m-1)^d := by
      let B := Finset.univ.filter (fun y : V => (a,y) ∈ A)
      have hb : ¬ copyIn G F B := by
        rintro ⟨e, he, he'⟩
        apply absent
        refine ⟨⟨fun i => (a, e i), fun _ _ h => e.injective (congrArg Prod.snd h)⟩,
          fun i => (Finset.mem_filter.mp (he i)).2, ?_⟩
        intro i j
        change (G.Adj a a ∨ (a = a ∧ F.Adj (e i) (e j))) ↔ G.Adj i j
        simpa using he' i j
      apply le_trans _ (bound B hb)
      apply Finset.card_le_card_of_injOn Prod.snd
      · rintro ⟨i,y⟩ h
        have hi : i = a := (Finset.mem_filter.mp h).2
        subst a
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).1⟩
      · intro x hx y hy h
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h
    calc
      A.card = ∑ a ∈ used, (A.filter (fun p => p.1 = a)).card := Finset.card_eq_sum_card_image _ _
      _ ≤ ∑ _a ∈ used, 2 * (m-1)^d := Finset.sum_le_sum fun a _ => fiber a
      _ = used.card * (2 * (m-1)^d) := by simp
      _ ≤ (m-1) * (2 * (m-1)^d) := Nat.mul_le_mul_right _ smaller
      _ = 2 * (m-1)^(d+1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_32985.main := by
  classical
  refine ⟨fun _ _ H => splitClass H, fun _ _ _ => Iff.rfl, ?_⟩
  intro m G
  by_cases hm : m = 0
  · subst m
    refine ⟨Fin 0, inferInstance, ⊥, by simp, fun H _ => ?_⟩
    exact ⟨Function.Embedding.refl _, fun i => i.elim0, Or.inl (fun i => i.elim0)⟩
  have hpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr : ((m-1 : ℕ) : ℝ) / m < 1 := by
    apply (div_lt_one hpos).2
    exact_mod_cast (show m - 1 < m by omega)
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/2 by norm_num) hr
  rw [div_pow, div_lt_iff₀ (pow_pos hpos d)] at hd
  have gap : 2 * (m-1)^d < m^d := by
    have h : (2:ℝ) * ((m-1 : ℕ):ℝ)^d < (m:ℝ)^d := by linarith
    exact_mod_cast h
  obtain ⟨V, inst, F, size, bound⟩ := sparse G d
  letI := inst
  refine ⟨V, inst, F, ⟨m^d, by omega⟩, ?_⟩
  rintro H ⟨A, half, clique, _⟩
  have found : copyIn G F A := by
    by_contra h
    have := bound A h
    omega
  obtain ⟨e, he, ind⟩ := found
  exact ⟨e, ind, Or.inl fun i j hij => clique _ (he i) _ (he j) (e.injective.ne hij)⟩
