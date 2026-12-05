import OMAStatements.S_mo_470722
import Mathlib

open Cardinal

namespace OMA.P_mo_470722

open OMA.S_mo_470722

private lemma dens_le_of_dense {X : Type} [TopologicalSpace X] {S : Set X} (hS : Dense S) :
    dens X ≤ #S :=
  csInf_le (OrderBot.bddBelow _) ⟨S, hS, rfl⟩

private lemma exists_dual_vanishing_of_isClosed_notMem
    {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X)) {y : X} (hy : y ∉ W) :
    ∃ φ : StrongDual 𝕜 X, (∀ v ∈ W, φ v = 0) ∧ φ y ≠ 0 := by
  have : IsClosed (W : Set X) := hW
  have hq : (Submodule.Quotient.mk y : X ⧸ W) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, -, hgy⟩ := exists_dual_vector 𝕜 (Submodule.Quotient.mk y : X ⧸ W)
    (norm_ne_zero_iff.mpr hq)
  refine ⟨g.comp W.mkQL, ?_, ?_⟩
  · intro v hv
    simp [Submodule.mkQL_apply, (Submodule.Quotient.mk_eq_zero W).mpr hv]
  · simp [Submodule.mkQL_apply, hgy, hq]

private lemma closure_add_mem {X : Type} [TopologicalSpace X] [Add X] [ContinuousAdd X]
    {E : Set X} (hadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E)
    {x y : X} (hx : x ∈ closure E) (hy : y ∈ closure E) :
    x + y ∈ closure E := by
  have hxy : (x, y) ∈ closure (E ×ˢ E) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  have hmem : x + y ∈ closure ((fun p : X × X => p.1 + p.2) '' (E ×ˢ E)) :=
    image_closure_subset_closure_image continuous_add ⟨(x, y), hxy, rfl⟩
  refine closure_mono ?_ hmem
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  exact hadd a ha b hb

private lemma topologicalClosure_span_ne_top
    {𝕜 : Type} [RCLike 𝕜] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hinf : ¬ FiniteDimensional 𝕜 X) {ι : Type} (hι : #ι < dens X) (f : ι → X) :
    (Submodule.span 𝕜 (Set.range f)).topologicalClosure ≠ ⊤ := by
  by_cases hfin : Finite ι
  · have hSfin : (Set.range f).Finite := Set.finite_range f
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range f)) :=
      Module.Finite.span_of_finite 𝕜 hSfin
    have hclosed : IsClosed ((Submodule.span 𝕜 (Set.range f)) : Set X) :=
      Submodule.closed_of_finiteDimensional _
    have hcl_eq : (Submodule.span 𝕜 (Set.range f)).topologicalClosure =
        Submodule.span 𝕜 (Set.range f) :=
      SetLike.coe_injective hclosed.closure_eq
    rw [hcl_eq]
    intro htop
    apply hinf
    have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 X) := htop ▸ inferInstance
    exact Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := X))
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense 𝕜
    let φ : List (D × ι) → X := fun l => (l.map (fun p => (p.1 : 𝕜) • f p.2)).sum
    let E : Set X := Set.range φ
    have hE_add : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E := by
      rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩
      exact ⟨l₁ ++ l₂, by simp [φ]⟩
    have hsmul_mem : ∀ (c : 𝕜) (i : ι), c • f i ∈ closure E := by
      intro c i
      have hc : c ∈ closure D := hD_dense c
      have hcont : Continuous (fun t : 𝕜 => t • f i) := continuous_id.smul continuous_const
      have hmem : c • f i ∈ closure ((fun t : 𝕜 => t • f i) '' D) :=
        image_closure_subset_closure_image hcont ⟨c, hc, rfl⟩
      refine closure_mono ?_ hmem
      rintro _ ⟨d, hd, rfl⟩
      exact ⟨[(⟨d, hd⟩, i)], by simp [φ]⟩
    let ψ : List (𝕜 × ι) → X := fun l => (l.map (fun p => p.1 • f p.2)).sum
    have hψ_mem : ∀ l : List (𝕜 × ι), ψ l ∈ closure E := by
      intro l
      induction l with
      | nil =>
        exact subset_closure ⟨[], by simp [φ, ψ]⟩
      | cons p t ih =>
        simpa [ψ] using closure_add_mem hE_add (hsmul_mem p.1 p.2) ih
    have hspan_sub : ((Submodule.span 𝕜 (Set.range f)) : Set X) ⊆ closure E := by
      intro v hv
      have hrange : v ∈ Set.range ψ := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨i, rfl⟩
          exact ⟨[(1, i)], by simp [ψ]⟩
        · exact ⟨[], by simp [ψ]⟩
        · rintro _ _ _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
          exact ⟨l₁ ++ l₂, by simp [ψ]⟩
        · rintro c _ hx ⟨l, rfl⟩
          clear hx
          refine ⟨l.map (fun p => (c * p.1, p.2)), ?_⟩
          induction l with
          | nil => simp [ψ]
          | cons p t ih =>
            simp only [ψ, List.map_cons, List.sum_cons, smul_add, mul_smul] at ih ⊢
            rw [ih]
      rcases hrange with ⟨l, rfl⟩
      exact hψ_mem l
    have hcl_sub : (((Submodule.span 𝕜 (Set.range f)).topologicalClosure) : Set X) ⊆ closure E := by
      rw [Submodule.topologicalClosure_coe]
      exact closure_minimal hspan_sub isClosed_closure
    intro htop
    have hE_dense : Dense E := by
      intro x
      have hx : x ∈ (((Submodule.span 𝕜 (Set.range f)).topologicalClosure) : Set X) := by
        rw [htop]
        trivial
      exact hcl_sub hx
    have hdens_le : dens X ≤ #E := dens_le_of_dense hE_dense
    have hE_le : #E ≤ #(List (D × ι)) := Cardinal.mk_range_le
    have hD_le : #D ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hD_count
    have hι_inf : ℵ₀ ≤ #ι := Cardinal.aleph0_le_mk ι
    have hprod_le : #(D × ι) ≤ #ι := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      calc #D * #ι ≤ ℵ₀ * #ι := by gcongr
        _ ≤ #ι * #ι := by gcongr
        _ = #ι := Cardinal.mul_eq_self hι_inf
    have hlist_le : #(List (D × ι)) ≤ #ι := by
      calc #(List (D × ι)) ≤ max ℵ₀ #(D × ι) := Cardinal.mk_list_le_max _
        _ ≤ max ℵ₀ #ι := max_le_max_left ℵ₀ hprod_le
        _ = #ι := max_eq_right hι_inf
    exact not_lt_of_ge (hdens_le.trans (hE_le.trans hlist_le)) hι

private lemma exists_notMem_of_ne_top {𝕜 : Type} [Ring 𝕜] {X : Type} [AddCommGroup X] [Module 𝕜 X]
    {W : Submodule 𝕜 X} (hW : W ≠ ⊤) : ∃ y : X, y ∉ W := by
  by_contra h
  apply hW
  ext x
  exact ⟨fun _ => trivial, fun _ => Classical.byContradiction fun hx => h ⟨x, hx⟩⟩

private lemma mk_Iio_toType_lt {κ : Cardinal} (α : κ.ord.ToType) : #(Set.Iio α) < κ := by
  simpa using Cardinal.mk_Iio_lt α (by simp)

private def weakAnnihilator {𝕜 : Type} [RCLike 𝕜] {X : Type}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) :
    Submodule 𝕜 (WeakDual 𝕜 X) where
  carrier := {φ : WeakDual 𝕜 X | ∀ v ∈ W, φ v = 0}
  add_mem' {φ ψ} hφ hψ v hv := by
    change φ v + ψ v = 0
    rw [hφ v hv, hψ v hv, add_zero]
  zero_mem' v _ := rfl
  smul_mem' c {φ} hφ v hv := by
    change c • φ v = 0
    rw [hφ v hv, smul_zero]

private lemma isClosed_weakAnnihilator {𝕜 : Type} [RCLike 𝕜] {X : Type}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) :
    IsClosed ((weakAnnihilator W) : Set (WeakDual 𝕜 X)) := by
  have heq : ((weakAnnihilator W) : Set (WeakDual 𝕜 X)) =
      ⋂ v ∈ (W : Set X), (fun φ : WeakDual 𝕜 X => φ v) ⁻¹' {0} := by
    ext φ
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  rw [heq]
  exact isClosed_biInter fun v _ => isClosed_singleton.preimage (WeakDual.eval_continuous v)

end OMA.P_mo_470722

theorem OMA.solution : type_of% @OMA.S_mo_470722.main := by
  intro 𝕜 _ X _ _ _ hinf
  open OMA.S_mo_470722 OMA.P_mo_470722 in
  let κ : Cardinal := dens X
  let I : Type := κ.ord.ToType
  let step : ∀ α : I, (∀ β : I, β < α → X) → X := fun α rec =>
    let f : Set.Iio α → X := fun β => rec β.1 β.2
    have hlt : #(Set.Iio α) < dens X := mk_Iio_toType_lt α
    have hne : (Submodule.span 𝕜 (Set.range f)).topologicalClosure ≠ ⊤ :=
      topologicalClosure_span_ne_top hinf hlt f
    Classical.choose (exists_notMem_of_ne_top hne)
  let x : I → X := WellFounded.fix wellFounded_lt step
  let W : I → Submodule 𝕜 X := fun α =>
    (Submodule.span 𝕜 (Set.range (fun β : Set.Iio α => x β.1))).topologicalClosure
  have hx_notMem : ∀ α : I, x α ∉ W α := by
    intro α
    have hfix : x α = step α (fun β _ => x β) := WellFounded.fix_eq wellFounded_lt step α
    rw [hfix]
    exact Classical.choose_spec (exists_notMem_of_ne_top
      (topologicalClosure_span_ne_top hinf (mk_Iio_toType_lt α)
        (fun β : Set.Iio α => x β.1)))
  have hx_mem_of_lt : ∀ {α β : I}, α < β → x α ∈ W β := by
    intro α β hαβ
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨α, hαβ⟩, rfl⟩)
  have hW_mono : Monotone W := by
    intro α β hαβ
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨γ, hγα⟩, rfl⟩
    exact ⟨⟨γ, lt_of_lt_of_le hγα hαβ⟩, rfl⟩
  let A : I → Submodule 𝕜 (WeakDual 𝕜 X) := fun α => weakAnnihilator (W α)
  have hA_anti : Antitone A := by
    intro α β hαβ φ hφ v hv
    exact hφ v (hW_mono hαβ hv)
  have hA_inj : Function.Injective A := by
    intro α β hEq
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exfalso
      obtain ⟨φ, hφW, hφx⟩ := exists_dual_vanishing_of_isClosed_notMem
        (W α) (Submodule.isClosed_topologicalClosure _) (hx_notMem α)
      let ψ : WeakDual 𝕜 X := StrongDual.toWeakDual φ
      have hψA : ψ ∈ A α := fun v hv => hφW v hv
      rw [hEq] at hψA
      exact hφx (hψA (x α) (hx_mem_of_lt hlt))
    · rfl
    · exfalso
      obtain ⟨φ, hφW, hφx⟩ := exists_dual_vanishing_of_isClosed_notMem
        (W β) (Submodule.isClosed_topologicalClosure _) (hx_notMem β)
      let ψ : WeakDual 𝕜 X := StrongDual.toWeakDual φ
      have hψA : ψ ∈ A β := fun v hv => hφW v hv
      rw [← hEq] at hψA
      exact hφx (hψA (x β) (hx_mem_of_lt hgt))
  refine ⟨Set.range A, ?_, ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ _
    rcases le_total α β with h | h
    · exact Or.inr (hA_anti h)
    · exact Or.inl (hA_anti h)
  · rintro _ ⟨α, rfl⟩
    exact isClosed_weakAnnihilator (W α)
  · rw [Cardinal.mk_range_eq A hA_inj]
    change #κ.ord.ToType = κ
    rw [Cardinal.mk_toType, Cardinal.card_ord]
