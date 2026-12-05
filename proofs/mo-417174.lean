import OMAStatements.S_mo_417174
import Mathlib

namespace OMA.Mo417174

noncomputable section

open CategoryTheory CategoryTheory.Abelian

abbrev S := Polynomial ℚ
abbrev K := FractionRing S
abbrev R := DualNumber S

lemma dual_decomp (r : R) : r = r.fst • (1 : R) + r.snd • DualNumber.eps := by
  refine TrivSqZeroExt.ext (by simp) (by simp)

def rEquivProd : R ≃ₗ[S] S × S where
  toFun r := (r.fst, r.snd)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  left_inv r := TrivSqZeroExt.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)
  map_add' r₁ r₂ := Prod.ext (by simp) (by simp)
  map_smul' s r := Prod.ext (by simp) (by simp)

instance isNoetherianRing_R : IsNoetherianRing R := by
  have hNS : IsNoetherian S R := isNoetherian_of_linearEquiv rEquivProd.symm
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  obtain ⟨s, hs⟩ := hNS.noetherian (J.restrictScalars S)
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have : x ∈ J.restrictScalars S := hs ▸ Submodule.subset_span hx
    exact this
  · intro x hx
    have hx' : x ∈ Submodule.span S (s : Set R) := hs.symm ▸ hx
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun a y _ hy => ?_) hx'
    · intro y hy
      exact Submodule.subset_span hy
    · have hsmul : a • y = (TrivSqZeroExt.inl a : R) • y := by
        change a • y = (TrivSqZeroExt.inl a : R) * y
        exact TrivSqZeroExt.ext (by simp) (by simp)
      rw [hsmul]
      exact Submodule.smul_mem _ _ hy

lemma injective_of_divisible_S {M : Type} [AddCommGroup M] [Module S M]
    (hdiv : ∀ a : S, a ≠ 0 → ∀ m : M, ∃ y : M, a • y = m) : Module.Injective S M := by
  refine Module.Baer.injective fun J φ => ?_
  let a : S := Submodule.IsPrincipal.generator J
  by_cases ha : a = 0
  · refine ⟨0, fun x hx => ?_⟩
    obtain ⟨s, rfl⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator J).1 hx
    have hx0 : s • a = 0 := by rw [ha, smul_zero]
    have hsub : (⟨s • a, hx⟩ : J) = 0 := Subtype.ext hx0
    rw [hsub, map_zero, LinearMap.zero_apply]
  · obtain ⟨y, hy⟩ := hdiv a ha (φ ⟨a, Submodule.IsPrincipal.generator_mem J⟩)
    refine ⟨LinearMap.toSpanSingleton S M y, fun x hx => ?_⟩
    obtain ⟨s, rfl⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator J).1 hx
    change (s • a) • y = φ ⟨s • a, hx⟩
    have hsub : (⟨s • a, hx⟩ : J) = s • ⟨a, Submodule.IsPrincipal.generator_mem J⟩ :=
      Subtype.ext rfl
    rw [hsub, map_smul, ← hy, ← mul_smul, ← smul_eq_mul]

abbrev iota : S →ₗ[S] K := Algebra.linearMap S K
abbrev Q := K ⧸ LinearMap.range iota
abbrev piQ : K →ₗ[S] Q := Submodule.mkQ (LinearMap.range iota)

lemma injective_K : Module.Injective S K := by
  refine injective_of_divisible_S fun a ha m => ?_
  have haK : algebraMap S K a ≠ 0 := by
    intro h
    exact ha (IsFractionRing.injective S K (h.trans (map_zero _).symm))
  refine ⟨(algebraMap S K a)⁻¹ * m, ?_⟩
  rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ haK, one_mul]

lemma injective_Q : Module.Injective S Q := by
  refine injective_of_divisible_S fun a ha m => ?_
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have haK : algebraMap S K a ≠ 0 := by
    intro h
    exact ha (IsFractionRing.injective S K (h.trans (map_zero _).symm))
  refine ⟨Submodule.Quotient.mk ((algebraMap S K a)⁻¹ * k), ?_⟩
  rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ haK, one_mul]

structure Coind (M : Type) [AddCommGroup M] [Module S M] where
  toLin : R →ₗ[S] M

namespace Coind

variable {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

lemma ext {f g : Coind M} (h : ∀ r : R, f.toLin r = g.toLin r) : f = g := by
  cases f; cases g; congr; ext r; exact h r

instance : Zero (Coind M) := ⟨⟨0⟩⟩
instance : Add (Coind M) := ⟨fun f g => ⟨f.toLin + g.toLin⟩⟩
instance : Neg (Coind M) := ⟨fun f => ⟨-f.toLin⟩⟩
instance : Sub (Coind M) := ⟨fun f g => ⟨f.toLin - g.toLin⟩⟩
instance : SMul ℕ (Coind M) := ⟨fun n f => ⟨n • f.toLin⟩⟩
instance : SMul ℤ (Coind M) := ⟨fun n f => ⟨n • f.toLin⟩⟩

instance : AddCommGroup (Coind M) :=
  Function.Injective.addCommGroup Coind.toLin (fun _ _ h => Coind.ext (LinearMap.congr_fun h))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module R (Coind M) where
  smul r f := ⟨{
    toFun := fun x => f.toLin (r * x)
    map_add' := fun x y => by rw [mul_add, map_add]
    map_smul' := fun s x => by
      change f.toLin (r * (s • x)) = s • f.toLin (r * x)
      rw [mul_smul_comm, map_smul] }⟩
  one_smul f := Coind.ext fun x => by change f.toLin (1 * x) = f.toLin x; rw [one_mul]
  mul_smul r₁ r₂ f := Coind.ext fun x => by
    change f.toLin ((r₁ * r₂) * x) = f.toLin (r₂ * (r₁ * x))
    rw [mul_comm r₁ r₂, mul_assoc]
  smul_zero _ := Coind.ext fun _ => rfl
  smul_add _ _ _ := Coind.ext fun _ => rfl
  add_smul r₁ r₂ f := Coind.ext fun x => by
    change f.toLin ((r₁ + r₂) * x) = f.toLin (r₁ * x) + f.toLin (r₂ * x)
    rw [add_mul, map_add]
  zero_smul f := Coind.ext fun x => by
    change f.toLin (0 * x) = 0
    rw [zero_mul, map_zero]

@[simp] lemma smul_toLin (r : R) (f : Coind M) (x : R) : (r • f).toLin x = f.toLin (r * x) := rfl

lemma injective_of_S [inj : Module.Injective S M] : Module.Injective R (Coind M) := by
  refine Module.Baer.injective fun J g => ?_
  let g0 : J →ₗ[S] M := {
    toFun := fun x => (g x).toLin 1
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun s x => by
      have hsm : s • x = (TrivSqZeroExt.inl s : R) • x := by
        apply Subtype.ext
        change s • (x : R) = (TrivSqZeroExt.inl s : R) * (x : R)
        exact TrivSqZeroExt.ext (by simp) (by simp)
      rw [hsm, map_smul, smul_toLin, mul_one]
      have h1 : TrivSqZeroExt.inl s = s • (1 : R) := TrivSqZeroExt.ext (by simp) (by simp)
      rw [h1, map_smul]; rfl }
  obtain ⟨h0, hh0⟩ := inj.out (J.subtype.restrictScalars S) Subtype.val_injective g0
  refine ⟨LinearMap.toSpanSingleton R (Coind M) ⟨h0⟩, fun x hx => ?_⟩
  refine Coind.ext fun y => ?_
  change h0 (x * y) = (g ⟨x, hx⟩).toLin y
  have hyx : y * x ∈ J := J.mul_mem_left y hx
  have h1 : h0 (y * x) = (g ⟨y * x, hyx⟩).toLin 1 := hh0 ⟨y * x, hyx⟩
  have h2 : (⟨y * x, hyx⟩ : J) = y • ⟨x, hx⟩ := Subtype.ext rfl
  rw [mul_comm, h1, h2, map_smul, smul_toLin, mul_one]

def map (φ : M →ₗ[S] N) : Coind M →ₗ[R] Coind N where
  toFun f := ⟨φ.comp f.toLin⟩
  map_add' _ _ := Coind.ext fun _ => map_add φ _ _
  map_smul' _ _ := Coind.ext fun _ => rfl

end Coind

def rEquivCoindS : R ≃ₗ[R] Coind S where
  toFun r := ⟨{
    toFun := fun x => (r * x).snd
    map_add' := fun x y => by rw [mul_add]; simp
    map_smul' := fun s x => by
      change (r * (s • x)).snd = s * (r * x).snd
      rw [mul_smul_comm]; simp }⟩
  invFun f := TrivSqZeroExt.inl (f.toLin DualNumber.eps) + TrivSqZeroExt.inr (f.toLin 1)
  left_inv r := TrivSqZeroExt.ext (by simp) (by simp)
  right_inv f := Coind.ext fun x => by
    change ((TrivSqZeroExt.inl (f.toLin DualNumber.eps) + TrivSqZeroExt.inr (f.toLin 1)) * x).snd =
      f.toLin x
    have hx := dual_decomp x
    conv_rhs => rw [hx, map_add, map_smul, map_smul]
    simp [smul_eq_mul, add_comm, mul_comm]
  map_add' r₁ r₂ := Coind.ext fun x => by
    change ((r₁ + r₂) * x).snd = (r₁ * x).snd + (r₂ * x).snd; rw [add_mul]; simp
  map_smul' r₁ r₂ := Coind.ext fun x => by
    change ((r₁ * r₂) * x).snd = (r₂ * (r₁ * x)).snd
    rw [mul_comm r₁ r₂, mul_assoc]

lemma hasInjectiveDimensionLE_R_one : HasInjectiveDimensionLE (ModuleCat.of R R) 1 := by
  have : Module.Injective S K := injective_K
  have : Module.Injective S Q := injective_Q
  have : Module.Injective R (Coind K) := Coind.injective_of_S
  have : Module.Injective R (Coind Q) := Coind.injective_of_S
  have : CategoryTheory.Injective (ModuleCat.of R (Coind K)) :=
    Module.injective_object_of_injective_module R (Coind K)
  have : CategoryTheory.Injective (ModuleCat.of R (Coind Q)) :=
    Module.injective_object_of_injective_module R (Coind Q)
  let f : Coind S →ₗ[R] Coind K := Coind.map iota
  let g : Coind K →ₗ[R] Coind Q := Coind.map piQ
  have hfg : g.comp f = 0 := by
    ext u
    refine Coind.ext fun r => ?_
    change piQ (iota (u.toLin r)) = 0
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range iota)).2 ⟨u.toLin r, rfl⟩
  have h_inj : Function.Injective f := by
    intro u₁ u₂ h
    refine Coind.ext fun r => ?_
    exact IsFractionRing.injective S K (congrArg (fun v => v.toLin r) h)
  have h_surj : Function.Surjective g := by
    intro h
    obtain ⟨k1, hk1⟩ := Submodule.Quotient.mk_surjective _ (h.toLin 1)
    obtain ⟨k2, hk2⟩ := Submodule.Quotient.mk_surjective _ (h.toLin DualNumber.eps)
    refine ⟨⟨{
      toFun := fun r => r.fst • k1 + r.snd • k2
      map_add' := fun r₁ r₂ => by simp [add_smul]; abel
      map_smul' := fun s r => by simp [smul_add, mul_smul] }⟩, ?_⟩
    refine Coind.ext fun r => ?_
    change piQ (r.fst • k1 + r.snd • k2) = h.toLin r
    rw [map_add, map_smul, map_smul]
    change r.fst • Submodule.Quotient.mk k1 + r.snd • Submodule.Quotient.mk k2 = h.toLin r
    rw [hk1, hk2]
    conv_rhs => rw [dual_decomp r, map_add, map_smul, map_smul]
  have h_exact : Function.Exact f g := by
    intro v
    constructor
    · intro hv
      have hv1 : v.toLin 1 ∈ LinearMap.range iota :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range iota)).1 (congrArg (fun w => w.toLin 1) hv)
      have hv2 : v.toLin DualNumber.eps ∈ LinearMap.range iota :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range iota)).1 (congrArg (fun w => w.toLin DualNumber.eps) hv)
      obtain ⟨s1, hs1⟩ := hv1
      obtain ⟨s2, hs2⟩ := hv2
      refine ⟨⟨{
        toFun := fun r => r.fst * s1 + r.snd * s2
        map_add' := fun r₁ r₂ => by simp; ring
        map_smul' := fun s r => by simp [smul_eq_mul]; ring }⟩, ?_⟩
      refine Coind.ext fun r => ?_
      change iota (r.fst * s1 + r.snd * s2) = v.toLin r
      rw [map_add, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul, hs1, hs2]
      conv_rhs => rw [dual_decomp r, map_add, map_smul, map_smul]
    · rintro ⟨u, rfl⟩
      exact LinearMap.congr_fun hfg u
  let sc := ShortComplex.moduleCatMk f g hfg
  have hsc : sc.ShortExact := ModuleCat.shortComplex_shortExact sc h_exact h_inj h_surj
  have h3 : HasInjectiveDimensionLT sc.X₃ 1 :=
    inferInstanceAs (HasInjectiveDimensionLT (ModuleCat.of R (Coind Q)) 1)
  have h2 : HasInjectiveDimensionLT sc.X₂ (1 + 1) :=
    inferInstanceAs (HasInjectiveDimensionLT (ModuleCat.of R (Coind K)) (1 + 1))
  have hdim_coind : HasInjectiveDimensionLE (ModuleCat.of R (Coind S)) 1 :=
    hsc.hasInjectiveDimensionLT_X₁ 1 h3 h2
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv rEquivCoindS 1).2 hdim_coind

def idealI : Ideal R := Ideal.span {TrivSqZeroExt.inr Polynomial.X}

lemma mem_idealI_iff (z : R) : z ∈ idealI ↔ z.fst = 0 ∧ Polynomial.X ∣ z.snd := by
  rw [idealI, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨by simp, ⟨r.fst, by simp [mul_comm]⟩⟩
  · rintro ⟨h1, a, h2⟩
    refine ⟨TrivSqZeroExt.inl a, ?_⟩
    exact TrivSqZeroExt.ext (by simp [h1]) (by simp [h2, mul_comm])

lemma idealI_ne_top : idealI ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ idealI := h.symm ▸ Submodule.mem_top
  have h0 : (1 : R).fst = 0 := ((mem_idealI_iff 1).1 h1).1
  simp at h0

lemma nontrivial_ext_zero :
    Nontrivial (Ext (ModuleCat.of R (R ⧸ idealI)) (ModuleCat.of R R) 0) := by
  let mEps : R →ₗ[R] R := LinearMap.mulLeft R DualNumber.eps
  have hker : idealI ≤ LinearMap.ker mEps := by
    intro z hz
    obtain ⟨h1, _⟩ := (mem_idealI_iff z).1 hz
    change DualNumber.eps * z = 0
    exact TrivSqZeroExt.ext (by simp) (by simp [h1])
  let φ : R ⧸ idealI →ₗ[R] R := idealI.liftQ mEps hker
  have hφ : φ ≠ 0 := by
    intro h0
    have h1 : φ (Submodule.Quotient.mk (1 : R)) = 0 := by rw [h0]; rfl
    have h2 : DualNumber.eps = (0 : R) := by
      rw [Submodule.liftQ_apply] at h1
      simpa [mEps] using h1
    have h3 : (DualNumber.eps : R).snd = (0 : R).snd := congrArg TrivSqZeroExt.snd h2
    simp at h3
  have hhom : ModuleCat.ofHom φ ≠ (0 : ModuleCat.of R (R ⧸ idealI) ⟶ ModuleCat.of R R) := by
    intro h0
    exact hφ (congrArg ModuleCat.Hom.hom h0)
  have he : Ext.mk₀ (ModuleCat.ofHom φ) ≠ 0 := by
    intro h0
    apply hhom
    apply Ext.homEquiv₀.symm.injective
    simpa [Ext.homEquiv₀_symm_apply] using h0
  exact ⟨⟨Ext.mk₀ (ModuleCat.ofHom φ), 0, he⟩⟩

lemma divX_X_mul (p : S) : Polynomial.divX (Polynomial.X * p) = p := by
  ext n
  rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

lemma divX_add_eq (p q : S) : Polynomial.divX (p + q) = Polynomial.divX p + Polynomial.divX q := by
  ext n
  simp [Polynomial.coeff_divX]

lemma nontrivial_ext_one :
    Nontrivial (Ext (ModuleCat.of R (R ⧸ idealI)) (ModuleCat.of R R) 1) := by
  by_contra hnot
  have hsub : Subsingleton (Ext (ModuleCat.of R (R ⧸ idealI)) (ModuleCat.of R R) 1) :=
    not_nontrivial_iff_subsingleton.1 hnot
  let ψ : idealI →ₗ[R] R := {
    toFun := fun z => TrivSqZeroExt.inr (Polynomial.divX z.1.snd)
    map_add' := fun z₁ z₂ => by
      change TrivSqZeroExt.inr (Polynomial.divX (z₁.1.snd + z₂.1.snd)) =
        TrivSqZeroExt.inr (Polynomial.divX z₁.1.snd) + TrivSqZeroExt.inr (Polynomial.divX z₂.1.snd)
      rw [divX_add_eq, TrivSqZeroExt.inr_add]
    map_smul' := fun r z => by
      obtain ⟨h1, a, h2⟩ := (mem_idealI_iff z.1).1 z.2
      change TrivSqZeroExt.inr (Polynomial.divX (r * z.1).snd) =
        r * TrivSqZeroExt.inr (Polynomial.divX z.1.snd)
      have hsnd : (r * z.1).snd = Polynomial.X * (r.fst * a) := by
        simp [h1, h2]; ring
      rw [hsnd, h2, divX_X_mul, divX_X_mul]
      exact TrivSqZeroExt.ext (by simp) (by simp [mul_comm]) }
  have hcomp : idealI.mkQ.comp idealI.subtype = 0 := by
    ext z
    exact (Submodule.Quotient.mk_eq_zero idealI).2 z.2
  have hex : Function.Exact idealI.subtype idealI.mkQ := by
    intro r
    constructor
    · intro hr
      exact ⟨⟨r, (Submodule.Quotient.mk_eq_zero idealI).1 hr⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero idealI).2 z.2
  let sc := ShortComplex.moduleCatMk idealI.subtype idealI.mkQ hcomp
  have hsc : sc.ShortExact :=
    ModuleCat.shortComplex_shortExact sc hex Subtype.val_injective (Submodule.mkQ_surjective idealI)
  let ψHom : sc.X₁ ⟶ ModuleCat.of R R := ModuleCat.ofHom ψ
  have hzero : hsc.extClass.comp (Ext.mk₀ ψHom) (zero_add 1) = 0 :=
    @Subsingleton.elim (Ext (ModuleCat.of R (R ⧸ idealI)) (ModuleCat.of R R) 1) hsub _ _
  obtain ⟨x2, hx2⟩ :=
    Ext.contravariant_sequence_exact₁ hsc (ModuleCat.of R R) (Ext.mk₀ ψHom)
      (zero_add 1) hzero
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective x2
  rw [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] at hx2
  have hfeq : sc.f ≫ f = ψHom :=
    Ext.homEquiv₀.symm.injective (by simpa [Ext.homEquiv₀_symm_apply] using hx2)
  let fLin : R →ₗ[R] R := f.hom
  have hXmem : TrivSqZeroExt.inr Polynomial.X ∈ idealI := Ideal.subset_span rfl
  have hval : fLin (TrivSqZeroExt.inr Polynomial.X) = ψ ⟨TrivSqZeroExt.inr Polynomial.X, hXmem⟩ := by
    have h1 := congrArg (fun m => m.hom ⟨TrivSqZeroExt.inr Polynomial.X, hXmem⟩) hfeq
    exact h1
  have hψX : ψ ⟨TrivSqZeroExt.inr Polynomial.X, hXmem⟩ = DualNumber.eps := by
    change TrivSqZeroExt.inr (Polynomial.divX (Polynomial.X : S)) = TrivSqZeroExt.inr 1
    have hdiv : Polynomial.divX (Polynomial.X : S) = 1 := by
      simpa using divX_X_mul (1 : S)
    rw [hdiv]
  have hfX : fLin (TrivSqZeroExt.inr Polynomial.X) =
      (TrivSqZeroExt.inr Polynomial.X : R) * fLin 1 := by
    have hsm : (TrivSqZeroExt.inr Polynomial.X : R) =
        (TrivSqZeroExt.inr Polynomial.X : R) • (1 : R) := (mul_one _).symm
    conv_lhs => rw [hsm, map_smul]
    rfl
  rw [hfX, hψX] at hval
  have hsnd : (Polynomial.X : S) * (fLin 1).fst = 1 := by
    have := congrArg TrivSqZeroExt.snd hval
    simpa [mul_comm] using this
  have hev := congrArg (Polynomial.eval (0 : ℚ)) hsnd
  simp at hev

end

end OMA.Mo417174

theorem OMA.solution : type_of% @OMA.S_mo_417174.main := by
  open CategoryTheory CategoryTheory.Abelian in
  refine ⟨OMA.Mo417174.R, inferInstance, OMA.Mo417174.isNoetherianRing_R,
    OMA.Mo417174.idealI, OMA.Mo417174.idealI_ne_top, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, 1, by decide, OMA.Mo417174.nontrivial_ext_zero, OMA.Mo417174.nontrivial_ext_one⟩
  · have : HasInjectiveDimensionLE (ModuleCat.of OMA.Mo417174.R OMA.Mo417174.R) 1 :=
      OMA.Mo417174.hasInjectiveDimensionLE_R_one
    refine ((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset ?_
    intro i hi
    by_contra hnot
    have hi2 : 2 ≤ i := by
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
      omega
    have : Subsingleton (Ext (ModuleCat.of OMA.Mo417174.R (OMA.Mo417174.R ⧸ OMA.Mo417174.idealI))
        (ModuleCat.of OMA.Mo417174.R OMA.Mo417174.R) i) :=
      HasInjectiveDimensionLT.subsingleton _ 2 i hi2 _
    exact not_nontrivial_iff_subsingleton.2 inferInstance hi
  · have : HasInjectiveDimensionLE (ModuleCat.of OMA.Mo417174.R OMA.Mo417174.R) 1 :=
      OMA.Mo417174.hasInjectiveDimensionLE_R_one
    have hgrade_le : OMA.S_mo_417174.grade OMA.Mo417174.R OMA.Mo417174.idealI ≤ ((0 : ℕ) : WithBot ℕ∞) :=
      sInf_le ⟨0, rfl, OMA.Mo417174.nontrivial_ext_zero⟩
    have hinj_ge : ((1 : ℕ) : WithBot ℕ∞) ≤
        injectiveDimension (ModuleCat.of OMA.Mo417174.R OMA.Mo417174.R) := by
      rw [injectiveDimension_ge_iff]
      intro hlt
      have : HasInjectiveDimensionLT (ModuleCat.of OMA.Mo417174.R OMA.Mo417174.R) 1 := hlt
      have : Subsingleton (Ext (ModuleCat.of OMA.Mo417174.R (OMA.Mo417174.R ⧸ OMA.Mo417174.idealI))
          (ModuleCat.of OMA.Mo417174.R OMA.Mo417174.R) 1) :=
        HasInjectiveDimensionLT.subsingleton _ 1 1 le_rfl _
      exact not_nontrivial_iff_subsingleton.2 inferInstance OMA.Mo417174.nontrivial_ext_one
    have hlt : ((0 : ℕ) : WithBot ℕ∞) < ((1 : ℕ) : WithBot ℕ∞) := by decide
    exact ne_of_lt (lt_of_le_of_lt hgrade_le (lt_of_lt_of_le hlt hinj_ge))
  · have : HasInjectiveDimensionLE (ModuleCat.of OMA.Mo417174.R OMA.Mo417174.R) 1 :=
      OMA.Mo417174.hasInjectiveDimensionLE_R_one
    exact (injectiveDimension_ne_top_iff _).2 ⟨1, inferInstance⟩
