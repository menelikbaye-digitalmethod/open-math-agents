import OMAStatements.S_mo_58611

namespace OMA.S_mo_58611_proof

open OMA.S_mo_58611

section Part1

private lemma lie_jacobi_left {M : Type} [LieRing M] (x y z : M) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h := lie_jacobi x y z
  rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
  calc -⁅z, ⁅x, y⁆⁆ + -⁅x, ⁅y, z⁆⁆ + -⁅y, ⁅z, x⁆⁆
      = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
    _ = -0 := by rw [h]
    _ = 0 := neg_zero

private lemma lieCohomology2_equiv_dual
    (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] :
    Nonempty (LieCohomology2 k L ≃ₗ[k] Module.Dual k (LieHomology2 k L)) := by
  let d₂ := ceBoundary2 k L
  let d₃ := ceBoundary3 k L
  let K₂ := LinearMap.ker d₂
  let B₂ := LinearMap.range d₃
  let Z₂ := LinearMap.ker d₃.dualMap
  let C₂ := LinearMap.range d₂.dualMap
  have hZ₂ : Z₂ = B₂.dualAnnihilator := LinearMap.ker_dualMap_eq_dualAnnihilator_range d₃
  have hC₂ : C₂ = K₂.dualAnnihilator := LinearMap.range_dualMap_eq_dualAnnihilator_ker d₂
  let H₂Sub : Submodule k (Ext2 k L ⧸ B₂) := K₂.map B₂.mkQ
  let H2CSub : Submodule k (Module.Dual k (Ext2 k L) ⧸ C₂) := Z₂.map C₂.mkQ
  let restrictK₂ : (Module.Dual k (Ext2 k L) ⧸ C₂) →ₗ[k] Module.Dual k K₂ :=
    Submodule.liftQ C₂
      { toFun := fun f => f.comp K₂.subtype
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        intro f hf
        rw [LinearMap.mem_ker]
        rw [hC₂, Submodule.mem_dualAnnihilator] at hf
        ext ⟨x, hx⟩
        exact hf x hx)
  let qK : K₂ →ₗ[k] H₂Sub :=
    { toFun := fun x => ⟨B₂.mkQ x.1, x.1, x.2, rfl⟩
      map_add' := fun x y => by apply Subtype.ext; exact map_add B₂.mkQ x.1 y.1
      map_smul' := fun c x => by apply Subtype.ext; exact map_smul B₂.mkQ c x.1 }
  have hqK_surj : Function.Surjective qK := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let eH₂ : (K₂ ⧸ LinearMap.ker qK) ≃ₗ[k] H₂Sub := qK.quotKerEquivOfSurjective hqK_surj
  have hker_qK : ∀ x : K₂, x ∈ LinearMap.ker qK ↔ x.1 ∈ B₂ := by
    intro x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    exact Submodule.Quotient.mk_eq_zero B₂
  let F : H2CSub →ₗ[k] Module.Dual k H₂Sub :=
    { toFun := fun ξ =>
        (Submodule.liftQ (LinearMap.ker qK) (restrictK₂ ξ.1) (by
          intro x hx
          rw [LinearMap.mem_ker]
          have hxB : x.1 ∈ B₂ := (hker_qK x).mp hx
          rcases ξ.2 with ⟨f, hfZ, hfξ⟩
          rw [← hfξ]
          have hfA : f ∈ B₂.dualAnnihilator := hZ₂ ▸ hfZ
          exact (Submodule.mem_dualAnnihilator f).mp hfA x.1 hxB)).comp eH₂.symm.toLinearMap
      map_add' := fun ξ₁ ξ₂ => by
        ext η
        obtain ⟨x, rfl⟩ := hqK_surj η
        have hsymm : eH₂.symm (qK x) = (LinearMap.ker qK).mkQ x := by
          apply eH₂.injective
          simp [eH₂]
        simp [hsymm, map_add]
      map_smul' := fun c ξ => by
        ext η
        obtain ⟨x, rfl⟩ := hqK_surj η
        have hsymm : eH₂.symm (qK x) = (LinearMap.ker qK).mkQ x := by
          apply eH₂.injective
          simp [eH₂]
        simp [hsymm, map_smul] }
  have hF_apply : ∀ (f : Module.Dual k (Ext2 k L)) (hf : f ∈ Z₂) (x : K₂),
      F ⟨C₂.mkQ f, f, hf, rfl⟩ (qK x) = f x.1 := by
    intro f hf x
    have hsymm : eH₂.symm (qK x) = (LinearMap.ker qK).mkQ x := by
      apply eH₂.injective
      simp [eH₂]
    simp [F, hsymm, restrictK₂]
  obtain ⟨Q, hQ⟩ := exists_isCompl H₂Sub
  let proj : (Ext2 k L ⧸ B₂) →ₗ[k] H₂Sub := Submodule.projectionOnto H₂Sub Q hQ
  let G : Module.Dual k H₂Sub →ₗ[k] H2CSub :=
    { toFun := fun ψ =>
        ⟨C₂.mkQ ((ψ.comp proj).comp B₂.mkQ),
          (ψ.comp proj).comp B₂.mkQ,
          by
            rw [SetLike.mem_coe, hZ₂, Submodule.mem_dualAnnihilator]
            intro w hw
            simp [LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero B₂).mpr hw],
          rfl⟩
      map_add' := fun ψ₁ ψ₂ => by
        apply Subtype.ext
        change C₂.mkQ (((ψ₁ + ψ₂).comp proj).comp B₂.mkQ) =
          C₂.mkQ ((ψ₁.comp proj).comp B₂.mkQ) + C₂.mkQ ((ψ₂.comp proj).comp B₂.mkQ)
        rw [← map_add]
        congr 1
      map_smul' := fun c ψ => by
        apply Subtype.ext
        change C₂.mkQ (((c • ψ).comp proj).comp B₂.mkQ) =
          c • C₂.mkQ ((ψ.comp proj).comp B₂.mkQ)
        rw [← map_smul]
        congr 1 }
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_⟩
  · ext ψ η
    obtain ⟨x, rfl⟩ := hqK_surj η
    change F (G ψ) (qK x) = ψ (qK x)
    have hfψ : (ψ.comp proj).comp B₂.mkQ ∈ Z₂ := by
      rw [hZ₂, Submodule.mem_dualAnnihilator]
      intro w hw
      simp [LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero B₂).mpr hw]
    have hG : G ψ = ⟨C₂.mkQ ((ψ.comp proj).comp B₂.mkQ), (ψ.comp proj).comp B₂.mkQ, hfψ, rfl⟩ :=
      rfl
    rw [hG, hF_apply ((ψ.comp proj).comp B₂.mkQ) hfψ x]
    have hproj : proj (B₂.mkQ x.1) = qK x :=
      Submodule.projectionOnto_apply_left hQ (qK x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj]
  · ext ξ
    rcases ξ with ⟨y, f, hfZ, rfl⟩
    have hmem : C₂.mkQ f ∈ H2CSub := ⟨f, hfZ, rfl⟩
    let ξ₀ : H2CSub := ⟨C₂.mkQ f, hmem⟩
    change C₂.mkQ (((F ξ₀).comp proj).comp B₂.mkQ) = C₂.mkQ f
    have hsubA : ((F ξ₀).comp proj).comp B₂.mkQ - f ∈ K₂.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      have hproj : proj (B₂.mkQ x) = qK ⟨x, hx⟩ :=
        Submodule.projectionOnto_apply_left hQ (qK ⟨x, hx⟩)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hproj, ξ₀,
        hF_apply f hfZ ⟨x, hx⟩, sub_self]
    have hsub : ((F ξ₀).comp proj).comp B₂.mkQ - f ∈ C₂ :=
      Eq.mp (congrArg (fun S : Submodule k (Module.Dual k (Ext2 k L)) =>
        ((F ξ₀).comp proj).comp B₂.mkQ - f ∈ S) hC₂.symm) hsubA
    exact (Submodule.Quotient.eq C₂).mpr hsub

end Part1

section Part2

private structure Cocycle2 (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] where
  toFun : L → L → k
  add_left : ∀ x₁ x₂ y, toFun (x₁ + x₂) y = toFun x₁ y + toFun x₂ y
  add_right : ∀ x y₁ y₂, toFun x (y₁ + y₂) = toFun x y₁ + toFun x y₂
  smul_left : ∀ (c : k) x y, toFun (c • x) y = c * toFun x y
  smul_right : ∀ (c : k) x y, toFun x (c • y) = c * toFun x y
  self_zero : ∀ x, toFun x x = 0
  jacobi : ∀ x y z, toFun ⁅x, y⁆ z + toFun ⁅y, z⁆ x + toFun ⁅z, x⁆ y = 0

private lemma Cocycle2.skew {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (ω : Cocycle2 k L) (x y : L) : ω.toFun y x = -ω.toFun x y := by
  have h := ω.self_zero (x + y)
  rw [ω.add_left, ω.add_right, ω.add_right, ω.self_zero, ω.self_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma Cocycle2.leibniz {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (ω : Cocycle2 k L) (x y z : L) :
    ω.toFun x ⁅y, z⁆ = ω.toFun ⁅x, y⁆ z + ω.toFun y ⁅x, z⁆ := by
  have h1 := ω.jacobi x y z
  have h2 : ω.toFun x ⁅y, z⁆ = -ω.toFun ⁅y, z⁆ x := ω.skew ⁅y, z⁆ x
  have h4 : ω.toFun ⁅z, x⁆ y = ω.toFun y ⁅x, z⁆ := by
    have hneg : ∀ a b : L, ω.toFun (-a) b = -ω.toFun a b := fun a b => by
      have := ω.smul_left (-1) a b
      simpa using this
    calc ω.toFun ⁅z, x⁆ y = ω.toFun (-⁅x, z⁆) y := by rw [lie_skew z x]
      _ = -ω.toFun ⁅x, z⁆ y := hneg ⁅x, z⁆ y
      _ = -(-ω.toFun y ⁅x, z⁆) := by rw [← ω.skew y ⁅x, z⁆]
      _ = ω.toFun y ⁅x, z⁆ := neg_neg _
  have h5 : ω.toFun ⁅x, y⁆ z + ω.toFun y ⁅x, z⁆ - ω.toFun x ⁅y, z⁆ = 0 := by
    rw [h2, ← h4]
    calc ω.toFun ⁅x, y⁆ z + ω.toFun ⁅z, x⁆ y - -ω.toFun ⁅y, z⁆ x
        = ω.toFun ⁅x, y⁆ z + ω.toFun ⁅y, z⁆ x + ω.toFun ⁅z, x⁆ y := by ring
      _ = 0 := h1
  exact (sub_eq_zero.mp h5).symm

private def CentralExt1D (k L : Type) [Field k] [LieRing L] [LieAlgebra k L]
    (_ω : Cocycle2 k L) : Type := L × k

private instance {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (ω : Cocycle2 k L) :
    AddCommGroup (CentralExt1D k L ω) :=
  inferInstanceAs (AddCommGroup (L × k))

private instance {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (ω : Cocycle2 k L) :
    Module k (CentralExt1D k L ω) :=
  inferInstanceAs (Module k (L × k))

private instance {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (ω : Cocycle2 k L) :
    LieRing (CentralExt1D k L ω) where
  bracket p q := (⁅p.1, q.1⁆, ω.toFun p.1 q.1)
  add_lie p q r := Prod.ext (add_lie p.1 q.1 r.1) (ω.add_left p.1 q.1 r.1)
  lie_add p q r := Prod.ext (lie_add p.1 q.1 r.1) (ω.add_right p.1 q.1 r.1)
  lie_self p := Prod.ext (lie_self p.1) (ω.self_zero p.1)
  leibniz_lie p q r := Prod.ext (leibniz_lie p.1 q.1 r.1) (ω.leibniz p.1 q.1 r.1)

private instance {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] (ω : Cocycle2 k L) :
    LieAlgebra k (CentralExt1D k L ω) where
  lie_smul c p q := Prod.ext (lie_smul c p.1 q.1) (ω.smul_right c p.1 q.1)

private def centralExt1DProj {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (ω : Cocycle2 k L) : CentralExt1D k L ω →ₗ⁅k⁆ L where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private lemma centralExt1DProj_isCentral {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (ω : Cocycle2 k L) : IsCentralExtension (centralExt1DProj ω) := by
  refine ⟨fun x => ⟨(x, 0), rfl⟩, ?_⟩
  intro z hz u
  have hz1 : z.1 = 0 := hz
  have h0 : ω.toFun 0 u.1 = 0 := by
    have := ω.smul_left 0 0 u.1
    simpa using this
  exact Prod.ext (by change ⁅z.1, u.1⁆ = 0; rw [hz1, zero_lie])
    (by change ω.toFun z.1 u.1 = 0; rw [hz1, h0])

private lemma centralExt1DProj_finrank_ker {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (ω : Cocycle2 k L) :
    Module.finrank k (LinearMap.ker (centralExt1DProj ω).toLinearMap) = 1 := by
  let e : LinearMap.ker (centralExt1DProj ω).toLinearMap ≃ₗ[k] k :=
    { toFun := fun p => p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ⟨(0, c), rfl⟩
      left_inv := fun ⟨⟨x, c⟩, hx⟩ => by
        have hx0 : x = 0 := hx
        subst hx0
        rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

private def zeroCocycle (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] : Cocycle2 k L where
  toFun _ _ := 0
  add_left _ _ _ := by simp
  add_right _ _ _ := by simp
  smul_left _ _ _ := by simp
  smul_right _ _ _ := by simp
  self_zero _ := rfl
  jacobi _ _ _ := by simp

private lemma universal_of_oneDim_universal
    (k L Ltilde : Type) [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing Ltilde] [LieAlgebra k Ltilde] (α : Ltilde →ₗ⁅k⁆ L)
    (_hα : IsCentralExtension α)
    (h1D : ∀ (L₁ : Type) [LieRing L₁] [LieAlgebra k L₁] (β₁ : L₁ →ₗ⁅k⁆ L),
      IsCentralExtension β₁ →
      Module.finrank k (LinearMap.ker β₁.toLinearMap) = 1 →
      ∃! γ : Ltilde →ₗ⁅k⁆ L₁, β₁.comp γ = α)
    (L' : Type) [LieRing L'] [LieAlgebra k L'] (β : L' →ₗ⁅k⁆ L)
    (hβ : IsCentralExtension β) :
    ∃! γ : Ltilde →ₗ⁅k⁆ L', β.comp γ = α := by
  let D : Submodule k Ltilde := Submodule.span k {w : Ltilde | ∃ u v : Ltilde, ⁅u, v⁆ = w}
  have hD_top : D = ⊤ := by
    by_contra hne
    have hlt : D < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨φ, hφ_ne, hφ_bot⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    have hφ_bracket : ∀ u v : Ltilde, φ ⁅u, v⁆ = 0 := by
      intro u v
      have hmem : ⁅u, v⁆ ∈ D := Submodule.subset_span ⟨u, v, rfl⟩
      have hmap : φ ⁅u, v⁆ ∈ Submodule.map φ D := ⟨⁅u, v⁆, hmem, rfl⟩
      rw [hφ_bot, Submodule.mem_bot] at hmap
      exact hmap
    let ω₀ := zeroCocycle k L
    let γ₀ : Ltilde →ₗ⁅k⁆ CentralExt1D k L ω₀ :=
      { toFun := fun u => (α u, 0)
        map_add' := fun u v => Prod.ext (map_add α u v) (by change (0 : k) = 0 + 0; simp)
        map_smul' := fun c u => Prod.ext (map_smul α c u) (by change (0 : k) = c * 0; simp)
        map_lie' := fun {u v} => Prod.ext (LieHom.map_lie α u v) rfl }
    let γ₁ : Ltilde →ₗ⁅k⁆ CentralExt1D k L ω₀ :=
      { toFun := fun u => (α u, φ u)
        map_add' := fun u v => Prod.ext (map_add α u v) (map_add φ u v)
        map_smul' := fun c u => Prod.ext (map_smul α c u) (map_smul φ c u)
        map_lie' := fun {u v} => Prod.ext (LieHom.map_lie α u v) (hφ_bracket u v) }
    have hcomp₀ : (centralExt1DProj ω₀).comp γ₀ = α := by ext u; rfl
    have hcomp₁ : (centralExt1DProj ω₀).comp γ₁ = α := by ext u; rfl
    obtain ⟨γu, _, hγu⟩ := h1D (CentralExt1D k L ω₀) (centralExt1DProj ω₀)
      (centralExt1DProj_isCentral ω₀) (centralExt1DProj_finrank_ker ω₀)
    have heq : γ₁ = γ₀ := (hγu γ₁ hcomp₁).trans (hγu γ₀ hcomp₀).symm
    apply hφ_ne
    ext u
    exact congr_arg Prod.snd (LieHom.congr_fun heq u)
  have huniq : ∀ γ₁ γ₂ : Ltilde →ₗ⁅k⁆ L', β.comp γ₁ = α → β.comp γ₂ = α → γ₁ = γ₂ := by
    intro γ₁ γ₂ h₁ h₂
    have hker : D ≤ LinearMap.ker (γ₁.toLinearMap - γ₂.toLinearMap) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      change γ₁ ⁅u, v⁆ = γ₂ ⁅u, v⁆
      rw [LieHom.map_lie, LieHom.map_lie]
      have hdu : β (γ₁ u - γ₂ u) = 0 := by
        rw [map_sub]
        have hu1 := LieHom.congr_fun h₁ u
        have hu2 := LieHom.congr_fun h₂ u
        simp only [LieHom.comp_apply] at hu1 hu2
        rw [hu1, hu2, sub_self]
      have hdv : β (γ₁ v - γ₂ v) = 0 := by
        rw [map_sub]
        have hv1 := LieHom.congr_fun h₁ v
        have hv2 := LieHom.congr_fun h₂ v
        simp only [LieHom.comp_apply] at hv1 hv2
        rw [hv1, hv2, sub_self]
      have h1u : γ₁ u = γ₂ u + (γ₁ u - γ₂ u) := by abel
      have h1v : γ₁ v = γ₂ v + (γ₁ v - γ₂ v) := by abel
      rw [h1u, h1v, add_lie, lie_add, lie_add]
      have hc1 : ⁅γ₁ u - γ₂ u, γ₂ v⁆ = 0 := hβ.2 _ hdu _
      have hc2 : ⁅γ₁ u - γ₂ u, γ₁ v - γ₂ v⁆ = 0 := hβ.2 _ hdu _
      have hc3 : ⁅γ₂ u, γ₁ v - γ₂ v⁆ = 0 := by
        rw [← lie_skew, hβ.2 _ hdv _, neg_zero]
      rw [hc1, hc2, hc3, add_zero, add_zero, add_zero]
    ext u
    have hu : u ∈ LinearMap.ker (γ₁.toLinearMap - γ₂.toLinearMap) := hker (hD_top ▸ trivial)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hu
    exact hu
  let Z : Submodule k L' := LinearMap.ker β.toLinearMap
  let bL := Module.Basis.ofVectorSpace k L
  let s : L →ₗ[k] L' := bL.constr k fun i => Classical.choose (hβ.1 (bL i))
  have hs_sec : ∀ x : L, β (s x) = x := by
    have hcomp : β.toLinearMap.comp s = LinearMap.id := by
      apply bL.ext
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
      exact Classical.choose_spec (hβ.1 (bL i))
    intro x
    exact LinearMap.congr_fun hcomp x
  let ωZ : L → L → Z := fun x y =>
    ⟨⁅s x, s y⁆ - s ⁅x, y⁆, by
      rw [LinearMap.mem_ker]
      change β (⁅s x, s y⁆ - s ⁅x, y⁆) = 0
      rw [map_sub, LieHom.map_lie, hs_sec, hs_sec, hs_sec, sub_self]⟩
  have hωZ_jacobi : ∀ x y z : L, ωZ ⁅x, y⁆ z + ωZ ⁅y, z⁆ x + ωZ ⁅z, x⁆ y = 0 := by
    intro x y z
    apply Subtype.ext
    change (⁅s ⁅x, y⁆, s z⁆ - s ⁅⁅x, y⁆, z⁆) +
        (⁅s ⁅y, z⁆, s x⁆ - s ⁅⁅y, z⁆, x⁆) +
        (⁅s ⁅z, x⁆, s y⁆ - s ⁅⁅z, x⁆, y⁆) = 0
    have hstep : ∀ a b c : L, ⁅s ⁅a, b⁆, s c⁆ = ⁅⁅s a, s b⁆, s c⁆ := by
      intro a b c
      have hdiff : β (s ⁅a, b⁆ - ⁅s a, s b⁆) = 0 := by
        rw [map_sub, LieHom.map_lie, hs_sec, hs_sec, hs_sec, sub_self]
      have h0 : ⁅s ⁅a, b⁆ - ⁅s a, s b⁆, s c⁆ = 0 := hβ.2 _ hdiff _
      rw [sub_lie, sub_eq_zero] at h0
      exact h0
    rw [hstep x y z, hstep y z x, hstep z x y]
    have hjL' : ⁅⁅s x, s y⁆, s z⁆ + ⁅⁅s y, s z⁆, s x⁆ + ⁅⁅s z, s x⁆, s y⁆ = 0 :=
      lie_jacobi_left (s x) (s y) (s z)
    have hjL : s ⁅⁅x, y⁆, z⁆ + s ⁅⁅y, z⁆, x⁆ + s ⁅⁅z, x⁆, y⁆ = 0 := by
      rw [← map_add, ← map_add, lie_jacobi_left x y z, map_zero]
    calc (⁅⁅s x, s y⁆, s z⁆ - s ⁅⁅x, y⁆, z⁆) +
          (⁅⁅s y, s z⁆, s x⁆ - s ⁅⁅y, z⁆, x⁆) +
          (⁅⁅s z, s x⁆, s y⁆ - s ⁅⁅z, x⁆, y⁆)
        = (⁅⁅s x, s y⁆, s z⁆ + ⁅⁅s y, s z⁆, s x⁆ + ⁅⁅s z, s x⁆, s y⁆) -
          (s ⁅⁅x, y⁆, z⁆ + s ⁅⁅y, z⁆, x⁆ + s ⁅⁅z, x⁆, y⁆) := by abel
      _ = 0 - 0 := by rw [hjL', hjL]
      _ = 0 := sub_self 0
  let cocOfDual : Module.Dual k Z → Cocycle2 k L := fun lam =>
    { toFun := fun x y => lam (ωZ x y)
      add_left := fun x₁ x₂ y => by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change ⁅s (x₁ + x₂), s y⁆ - s ⁅x₁ + x₂, y⁆ =
          (⁅s x₁, s y⁆ - s ⁅x₁, y⁆) + (⁅s x₂, s y⁆ - s ⁅x₂, y⁆)
        simp only [map_add, add_lie]
        abel
      add_right := fun x y₁ y₂ => by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change ⁅s x, s (y₁ + y₂)⁆ - s ⁅x, y₁ + y₂⁆ =
          (⁅s x, s y₁⁆ - s ⁅x, y₁⁆) + (⁅s x, s y₂⁆ - s ⁅x, y₂⁆)
        simp only [map_add, lie_add]
        abel
      smul_left := fun c x y => by
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        apply Subtype.ext
        change ⁅s (c • x), s y⁆ - s ⁅c • x, y⁆ = c • (⁅s x, s y⁆ - s ⁅x, y⁆)
        simp only [map_smul, smul_lie, smul_sub]
      smul_right := fun c x y => by
        rw [← smul_eq_mul, ← map_smul]
        congr 1
        apply Subtype.ext
        change ⁅s x, s (c • y)⁆ - s ⁅x, c • y⁆ = c • (⁅s x, s y⁆ - s ⁅x, y⁆)
        simp only [map_smul, lie_smul, smul_sub]
      self_zero := fun x => by
        have h0 : ωZ x x = 0 := by
          apply Subtype.ext
          change ⁅s x, s x⁆ - s ⁅x, x⁆ = 0
          simp
        rw [h0, map_zero]
      jacobi := fun x y z => by
        rw [← map_add, ← map_add, hωZ_jacobi x y z, map_zero] }
  let liftLam : ∀ lam : Module.Dual k Z, Ltilde →ₗ⁅k⁆ CentralExt1D k L (cocOfDual lam) :=
    fun lam => Classical.choose
      (h1D (CentralExt1D k L (cocOfDual lam)) (centralExt1DProj (cocOfDual lam))
        (centralExt1DProj_isCentral _) (centralExt1DProj_finrank_ker _))
  have hliftLam : ∀ lam : Module.Dual k Z,
      (centralExt1DProj (cocOfDual lam)).comp (liftLam lam) = α :=
    fun lam => (Classical.choose_spec
      (h1D (CentralExt1D k L (cocOfDual lam)) (centralExt1DProj (cocOfDual lam))
        (centralExt1DProj_isCentral _) (centralExt1DProj_finrank_ker _))).1
  let ψLam : Module.Dual k Z → Ltilde →ₗ[k] k := fun lam =>
    { toFun := fun u => (liftLam lam u).2
      map_add' := fun u v => congr_arg Prod.snd (map_add (liftLam lam) u v)
      map_smul' := fun c u => congr_arg Prod.snd (map_smul (liftLam lam) c u) }
  have hψLam_lie : ∀ (lam : Module.Dual k Z) (u v : Ltilde),
      ψLam lam ⁅u, v⁆ = lam (ωZ (α u) (α v)) := by
    intro lam u v
    have h1 := congr_arg Prod.snd (LieHom.map_lie (liftLam lam) u v)
    have hu : (liftLam lam u).1 = α u := LieHom.congr_fun (hliftLam lam) u
    have hv : (liftLam lam v).1 = α v := LieHom.congr_fun (hliftLam lam) v
    change (liftLam lam ⁅u, v⁆).2 = lam (ωZ (α u) (α v))
    rw [h1]
    change lam (ωZ (liftLam lam u).1 (liftLam lam v).1) = lam (ωZ (α u) (α v))
    rw [hu, hv]
  let S : Submodule k Ltilde :=
    { carrier := {u : Ltilde | ∃ z : Z, ∀ lam : Module.Dual k Z, lam z = ψLam lam u}
      zero_mem' := ⟨0, fun lam => by simp⟩
      add_mem' := by
        rintro u₁ u₂ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
        exact ⟨z₁ + z₂, fun lam => by rw [map_add, map_add, hz₁ lam, hz₂ lam]⟩
      smul_mem' := by
        rintro c u ⟨z, hz⟩
        exact ⟨c • z, fun lam => by rw [map_smul, map_smul, hz lam]⟩ }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hD_top]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, rfl⟩
    exact ⟨ωZ (α u) (α v), fun lam => (hψLam_lie lam u v).symm⟩
  have hS_all : ∀ u : Ltilde, ∃ z : Z, ∀ lam : Module.Dual k Z, lam z = ψLam lam u := by
    intro u
    have hu : u ∈ S := by rw [hS_top]; trivial
    exact hu
  have hZ_sep : ∀ z₁ z₂ : Z, (∀ lam : Module.Dual k Z, lam z₁ = lam z₂) → z₁ = z₂ := by
    intro z₁ z₂ h
    have h0 : ∀ lam : Module.Dual k Z, lam (z₁ - z₂) = 0 := fun lam => by
      rw [map_sub, h lam, sub_self]
    exact sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k (z₁ - z₂)).mp h0)
  let Ψ : Ltilde → Z := fun u => Classical.choose (hS_all u)
  have hΨ_spec : ∀ (u : Ltilde) (lam : Module.Dual k Z), lam (Ψ u) = ψLam lam u :=
    fun u => Classical.choose_spec (hS_all u)
  have hΨ_add : ∀ u v : Ltilde, Ψ (u + v) = Ψ u + Ψ v := fun u v =>
    hZ_sep _ _ fun lam => by rw [hΨ_spec, map_add, map_add, hΨ_spec, hΨ_spec]
  have hΨ_smul : ∀ (c : k) (u : Ltilde), Ψ (c • u) = c • Ψ u := fun c u =>
    hZ_sep _ _ fun lam => by rw [hΨ_spec, map_smul, map_smul, hΨ_spec]
  have hΨ_lie : ∀ u v : Ltilde, Ψ ⁅u, v⁆ = ωZ (α u) (α v) := fun u v =>
    hZ_sep _ _ fun lam => by rw [hΨ_spec, hψLam_lie]
  let γ : Ltilde →ₗ⁅k⁆ L' :=
    { toFun := fun u => s (α u) + (Ψ u).1
      map_add' := fun u v => by
        rw [map_add, map_add, hΨ_add, Submodule.coe_add]
        abel
      map_smul' := fun c u => by
        rw [map_smul, map_smul, hΨ_smul, SetLike.val_smul, RingHom.id_apply, smul_add]
      map_lie' := fun {u v} => by
        rw [LieHom.map_lie, hΨ_lie]
        have h1 : s ⁅α u, α v⁆ + (ωZ (α u) (α v)).1 = ⁅s (α u), s (α v)⁆ := by
          change s ⁅α u, α v⁆ + (⁅s (α u), s (α v)⁆ - s ⁅α u, α v⁆) = ⁅s (α u), s (α v)⁆
          abel
        rw [h1]
        have hz1 : β (Ψ u).1 = 0 := (Ψ u).2
        have hz2 : β (Ψ v).1 = 0 := (Ψ v).2
        rw [add_lie, lie_add, lie_add]
        have hc1 : ⁅(Ψ u).1, s (α v)⁆ = 0 := hβ.2 _ hz1 _
        have hc2 : ⁅(Ψ u).1, (Ψ v).1⁆ = 0 := hβ.2 _ hz1 _
        have hc3 : ⁅s (α u), (Ψ v).1⁆ = 0 := by
          rw [← lie_skew, hβ.2 _ hz2 _, neg_zero]
        rw [hc1, hc2, hc3, add_zero, add_zero, add_zero] }
  refine ⟨γ, ?_, fun γ' hγ' => huniq γ' γ hγ' ?_⟩
  · ext u
    change β (s (α u) + (Ψ u).1) = α u
    rw [map_add, hs_sec, show β (Ψ u).1 = 0 from (Ψ u).2, add_zero]
  · ext u
    change β (s (α u) + (Ψ u).1) = α u
    rw [map_add, hs_sec, show β (Ψ u).1 = 0 from (Ψ u).2, add_zero]

end Part2

end OMA.S_mo_58611_proof

theorem OMA.solution : type_of% @OMA.S_mo_58611.main :=
  ⟨OMA.S_mo_58611_proof.lieCohomology2_equiv_dual,
   OMA.S_mo_58611_proof.universal_of_oneDim_universal⟩
