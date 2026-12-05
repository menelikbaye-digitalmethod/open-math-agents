import OMAStatements.S_mo_364408
import Mathlib

section Helpers

private noncomputable def aug {k G : Type*} [Field k] [Group G] : MonoidAlgebra k G →+ k :=
  MonoidAlgebra.liftNC (AddMonoidHom.id k) (fun _ => (1 : k))

private lemma aug_single {k G : Type*} [Field k] [Group G] (g : G) (c : k) :
    aug (MonoidAlgebra.single g c) = c := by
  simp [aug, MonoidAlgebra.liftNC_single]

private lemma asAlgebraHom_apply_of_mem_invariants
    {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) {v : M} (hv : v ∈ ρ.invariants) (r : MonoidAlgebra k G) :
    ρ.asAlgebraHom r v = aug r • v := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, h₁, h₂, map_add, add_smul]
  | single g c =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
      (Representation.mem_invariants ρ v).mp hv g, aug_single]

private lemma asModuleEquiv_smul_of_mem_invariants
    {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) {x : ρ.asModule} (hx : ρ.asModuleEquiv x ∈ ρ.invariants)
    (r : MonoidAlgebra k G) :
    ρ.asModuleEquiv (r • x) = aug r • ρ.asModuleEquiv x := by
  rw [Representation.asModuleEquiv_map_smul, asAlgebraHom_apply_of_mem_invariants ρ hx]

private def invSubmodule
    {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) (W : Submodule k M) (hW : W ≤ ρ.invariants) :
    Submodule (MonoidAlgebra k G) ρ.asModule where
  carrier := ρ.asModuleEquiv ⁻¹' (W : Set M)
  add_mem' {a b} ha hb := by
    change ρ.asModuleEquiv (a + b) ∈ W
    rw [map_add]
    exact W.add_mem ha hb
  zero_mem' := by
    change ρ.asModuleEquiv 0 ∈ W
    rw [map_zero]
    exact W.zero_mem
  smul_mem' r x hx := by
    change ρ.asModuleEquiv (r • x) ∈ W
    rw [asModuleEquiv_smul_of_mem_invariants ρ (hW hx)]
    exact W.smul_mem _ hx

private lemma trivial_asModule_isSimple
    (k G : Type*) [Field k] [Group G] :
    IsSimpleModule (MonoidAlgebra k G) (Representation.trivial k G k).asModule := by
  let τ := Representation.trivial k G k
  have hinv : ∀ x : τ.asModule, τ.asModuleEquiv x ∈ τ.invariants := by
    intro x
    rw [Representation.mem_invariants]
    intro g
    rfl
  have : IsSimpleOrder (Submodule (MonoidAlgebra k G) τ.asModule) :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h => by
        have h1 : τ.asModuleEquiv.symm (1 : k) ∈ (⊤ : Submodule (MonoidAlgebra k G) τ.asModule) :=
          Submodule.mem_top
        rw [← h, Submodule.mem_bot] at h1
        have h1' : (1 : k) = 0 := by
          simpa using congrArg τ.asModuleEquiv h1
        exact one_ne_zero h1'⟩
      eq_bot_or_eq_top := fun p => by
        by_cases hp : p = ⊥
        · exact Or.inl hp
        · right
          rw [eq_top_iff]
          have hne : ∃ x ∈ p, x ≠ 0 := by
            by_contra h
            push Not at h
            apply hp
            ext x
            simp only [Submodule.mem_bot]
            exact ⟨h x, fun hx => hx ▸ p.zero_mem⟩
          rcases hne with ⟨x, hxp, hx0⟩
          have hc0 : τ.asModuleEquiv x ≠ 0 := fun hc =>
            hx0 (τ.asModuleEquiv.injective (by simpa using hc))
          intro y _
          let d := τ.asModuleEquiv y
          let c := τ.asModuleEquiv x
          have hy : MonoidAlgebra.single (1 : G) (d * c⁻¹) • x = y := by
            apply τ.asModuleEquiv.injective
            rw [asModuleEquiv_smul_of_mem_invariants τ (hinv x), aug_single, smul_eq_mul]
            exact inv_mul_cancel_right₀ hc0 d
          rw [← hy]
          exact p.smul_mem _ hxp }
  exact ⟨⟩

private lemma mem_span_monoidAlgebra_iff
    {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) {v : M} (hv : v ∈ ρ.invariants) (w : M) :
    ρ.asModuleEquiv.symm w ∈ Submodule.span (MonoidAlgebra k G) {ρ.asModuleEquiv.symm v} ↔
      w ∈ Submodule.span k {v} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨aug r, ?_⟩
    have h := congrArg ρ.asModuleEquiv hr
    rw [asModuleEquiv_smul_of_mem_invariants ρ (by simpa using hv),
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    exact h
  · rintro ⟨c, rfl⟩
    refine ⟨MonoidAlgebra.single (1 : G) c, ?_⟩
    apply ρ.asModuleEquiv.injective
    rw [asModuleEquiv_smul_of_mem_invariants ρ (by simpa using hv),
      aug_single, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private noncomputable def spanEquivTrivial
    {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) {v : M} (hv : v ∈ ρ.invariants) (hv0 : v ≠ 0) :
    Submodule.span (MonoidAlgebra k G) {ρ.asModuleEquiv.symm v} ≃ₗ[MonoidAlgebra k G]
      (Representation.trivial k G k).asModule := by
  let τ := Representation.trivial k G k
  let N := Submodule.span (MonoidAlgebra k G) {ρ.asModuleEquiv.symm v}
  have hinv_t : ∀ t : τ.asModule, τ.asModuleEquiv t ∈ τ.invariants := by
    intro t
    rw [Representation.mem_invariants]
    intro g
    rfl
  let f : τ.asModule →ₗ[MonoidAlgebra k G] N :=
    { toFun := fun t =>
        ⟨ρ.asModuleEquiv.symm (τ.asModuleEquiv t • v),
          (mem_span_monoidAlgebra_iff ρ hv _).mpr
            (Submodule.mem_span_singleton.mpr ⟨τ.asModuleEquiv t, rfl⟩)⟩
      map_add' := fun t₁ t₂ => by
        ext
        simp [add_smul]
      map_smul' := fun r t => by
        ext
        change ρ.asModuleEquiv.symm (τ.asModuleEquiv (r • t) • v) =
          r • ρ.asModuleEquiv.symm (τ.asModuleEquiv t • v)
        apply ρ.asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply,
          asModuleEquiv_smul_of_mem_invariants ρ
            (by simpa using ρ.invariants.smul_mem (τ.asModuleEquiv t) hv),
          LinearEquiv.apply_symm_apply,
          asModuleEquiv_smul_of_mem_invariants τ (hinv_t t),
          smul_eq_mul, mul_smul] }
  have hbij : Function.Bijective f := by
    constructor
    · intro t₁ t₂ h
      have h' : τ.asModuleEquiv t₁ • v = τ.asModuleEquiv t₂ • v := by
        have h1 := congrArg (fun x : N => ρ.asModuleEquiv x.1) h
        simpa [f] using h1
      have hsub : (τ.asModuleEquiv t₁ - τ.asModuleEquiv t₂) • v = 0 := by
        rw [sub_smul, h', sub_self]
      have hdiff : τ.asModuleEquiv t₁ - τ.asModuleEquiv t₂ = 0 :=
        (smul_eq_zero.mp hsub).resolve_right hv0
      exact τ.asModuleEquiv.injective (sub_eq_zero.mp hdiff)
    · rintro ⟨x, hx⟩
      have hx' : ρ.asModuleEquiv x ∈ Submodule.span k {v} :=
        (mem_span_monoidAlgebra_iff ρ hv (ρ.asModuleEquiv x)).mp (by simpa using hx)
      rcases Submodule.mem_span_singleton.mp hx' with ⟨c, hc⟩
      refine ⟨τ.asModuleEquiv.symm c, ?_⟩
      ext
      change ρ.asModuleEquiv.symm (τ.asModuleEquiv (τ.asModuleEquiv.symm c) • v) = x
      rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.symm_apply_apply]
  exact (LinearEquiv.ofBijective f hbij).symm

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_364408.main := by
  intro k G M ι _ _ _ _ ρ b
  let τ := Representation.trivial k G k
  let T := τ.asModule
  let iso := isotypicComponent (MonoidAlgebra k G) ρ.asModule T
  let L : ι → Submodule (MonoidAlgebra k G) ρ.asModule :=
    fun i => Submodule.span (MonoidAlgebra k G) {ρ.asModuleEquiv.symm (b i : M)}
  have : IsSimpleModule (MonoidAlgebra k G) T := trivial_asModule_isSimple k G
  have h_iso_iff : ∀ v : M, ρ.asModuleEquiv.symm v ∈ iso ↔ v ∈ ρ.invariants := by
    intro v
    constructor
    · intro hv
      have hle : iso ≤ invSubmodule ρ ρ.invariants le_rfl := by
        apply sSup_le
        rintro N ⟨e⟩ x hx
        change ρ.asModuleEquiv x ∈ ρ.invariants
        rw [Representation.mem_invariants]
        intro g
        have he_smul : e (MonoidAlgebra.of k G g • (⟨x, hx⟩ : N)) = e ⟨x, hx⟩ := by
          rw [map_smul]
          apply τ.asModuleEquiv.injective
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
          rfl
        have hx_smul : MonoidAlgebra.of k G g • x = x :=
          congrArg Subtype.val (e.injective he_smul)
        have h := congrArg ρ.asModuleEquiv hx_smul
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of] at h
        exact h
      have hv' := hle hv
      simpa [invSubmodule] using hv'
    · intro hv
      by_cases hv0 : v = 0
      · subst hv0
        simp
      · let N := Submodule.span (MonoidAlgebra k G) {ρ.asModuleEquiv.symm v}
        have e : N ≃ₗ[MonoidAlgebra k G] T := spanEquivTrivial ρ hv hv0
        have hN_le : N ≤ iso := by
          calc
            N ≤ isotypicComponent (MonoidAlgebra k G) ρ.asModule N :=
              Submodule.le_isotypicComponent N
            _ = iso := e.isotypicComponent_eq
        exact hN_le (Submodule.subset_span (Set.mem_singleton _))
  have h_basis_props : ∀ i : ι,
      (∀ v : M, ρ.asModuleEquiv.symm v ∈ L i ↔ v ∈ Submodule.span k {(b i : M)}) ∧
      IsSimpleModule (MonoidAlgebra k G) (L i) ∧
      Nonempty (L i ≃ₗ[MonoidAlgebra k G] T) := by
    intro i
    have hbi_inv : (b i : M) ∈ ρ.invariants := (b i).2
    have hbi_ne : (b i : M) ≠ 0 := by
      intro h0
      exact b.ne_zero i (Subtype.ext h0)
    have e : L i ≃ₗ[MonoidAlgebra k G] T := spanEquivTrivial ρ hbi_inv hbi_ne
    refine ⟨fun v => mem_span_monoidAlgebra_iff ρ hbi_inv v, ?_, ⟨e⟩⟩
    exact IsSimpleModule.congr e
  have h_indep : iSupIndep L := by
    let S : ι → Submodule k M := fun i => Submodule.span k {(b i : M)}
    have hS_le : ∀ i, S i ≤ ρ.invariants := fun i =>
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b i).2)
    have hli : LinearIndependent k (fun i => (b i : M)) :=
      b.linearIndependent.map' ρ.invariants.subtype (Submodule.ker_subtype _)
    have hS_indep : iSupIndep S := hli.iSupIndep_span_singleton
    rw [iSupIndep_def] at hS_indep ⊢
    intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxj
    have hxi' : ρ.asModuleEquiv x ∈ S i :=
      ((h_basis_props i).1 (ρ.asModuleEquiv x)).mp (by simpa using hxi)
    have hSup_le : (⨆ (j) (_ : j ≠ i), S j) ≤ ρ.invariants := by
      refine iSup₂_le fun j _ => hS_le j
    have hL_le : (⨆ (j) (_ : j ≠ i), L j) ≤ invSubmodule ρ (⨆ (j) (_ : j ≠ i), S j) hSup_le := by
      refine iSup₂_le fun j hji y hy => ?_
      change ρ.asModuleEquiv y ∈ ⨆ (j) (_ : j ≠ i), S j
      have hy' : ρ.asModuleEquiv y ∈ S j :=
        ((h_basis_props j).1 (ρ.asModuleEquiv y)).mp (by simpa using hy)
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji hy')
    have hxj' : ρ.asModuleEquiv x ∈ ⨆ (j) (_ : j ≠ i), S j := hL_le hxj
    have h0 : ρ.asModuleEquiv x = 0 :=
      Submodule.disjoint_def.mp (hS_indep i) _ hxi' hxj'
    exact ρ.asModuleEquiv.injective (by simpa using h0)
  have h_sup : ⨆ i : ι, L i = iso := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rcases (h_basis_props i).2.2 with ⟨e⟩
      calc
        L i ≤ isotypicComponent (MonoidAlgebra k G) ρ.asModule (L i) :=
          Submodule.le_isotypicComponent (L i)
        _ = iso := e.isotypicComponent_eq
    · intro x hx
      have hv : ρ.asModuleEquiv x ∈ ρ.invariants :=
        (h_iso_iff (ρ.asModuleEquiv x)).mp (by simpa using hx)
      let y : ρ.invariants := ⟨ρ.asModuleEquiv x, hv⟩
      have hy_eq : (∑ i ∈ (b.repr y).support, (b.repr y i) • (b i : M)) = ρ.asModuleEquiv x := by
        have h := congrArg Subtype.val (b.linearCombination_repr y)
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
        simpa [y] using h
      have hx_eq : x = ∑ i ∈ (b.repr y).support,
          MonoidAlgebra.single (1 : G) (b.repr y i) • ρ.asModuleEquiv.symm (b i : M) := by
        apply ρ.asModuleEquiv.injective
        rw [map_sum, ← hy_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [asModuleEquiv_smul_of_mem_invariants ρ (by simp [(b i).2]),
          aug_single, LinearEquiv.apply_symm_apply]
      rw [hx_eq]
      refine Submodule.sum_mem _ fun i _ => ?_
      refine Submodule.mem_iSup_of_mem i ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact ⟨h_iso_iff, h_basis_props, h_indep, h_sup⟩
