import OMAStatements.S_mo_456246

namespace OMA.P_mo_456246

open OMA.S_mo_456246

noncomputable section

universe u v

/-! ### Basic `castV`, `ChainMap`, and `ChainIso` helpers -/

@[simp]
private lemma castV_refl {k : Type u} [Field k] (C : ChainComplexData.{u, v} k) {a : ℤ}
    (x : C.V a) : castV C (rfl : a = a) x = x :=
  rfl

private lemma castV_trans {k : Type u} [Field k] (C : ChainComplexData.{u, v} k) {a b c : ℤ}
    (hab : a = b) (hbc : b = c) (x : C.V a) :
    castV C hbc (castV C hab x) = castV C (hab.trans hbc) x := by
  subst hab hbc
  rfl

private lemma castV_eq_of_eq {k : Type u} [Field k] (C : ChainComplexData.{u, v} k) {a b : ℤ}
    (h₁ h₂ : a = b) (x : C.V a) : castV C h₁ x = castV C h₂ x :=
  rfl

private lemma castV_chainMap {k : Type u} [Field k] {C₁ C₂ : ChainComplexData.{u, v} k}
    (φ : ChainMap C₁ C₂) {a b : ℤ} (hab : a = b) (x : C₁.V a) :
    castV C₂ hab (φ.f a x) = φ.f b (castV C₁ hab x) := by
  subst hab
  rfl

private lemma castV_d {k : Type u} [Field k] (C : ChainComplexData.{u, v} k)
    {a b : ℤ} (hab : a = b) (x : C.V a) :
    C.d b (castV C hab x) = castV C (congrArg (· - 1) hab) (C.d a x) := by
  subst hab
  rfl

private lemma castV_linear {k : Type u} [Field k] {C₁ C₂ : ChainComplexData.{u, v} k}
    {g : ℤ → ℤ} (L : ∀ n : ℤ, C₁.V n →ₗ[k] C₂.V (g n))
    {a b : ℤ} (hab : a = b) (x : C₁.V a) :
    castV C₂ (congrArg g hab) (L a x) = L b (castV C₁ hab x) := by
  subst hab
  rfl

private def ChainMap.zero {k : Type u} [Field k] (C₁ C₂ : ChainComplexData.{u, v} k) :
    ChainMap C₁ C₂ where
  f _ := 0
  comm _ _ := by simp

private def ChainMap.add {k : Type u} [Field k] {C₁ C₂ : ChainComplexData.{u, v} k}
    (φ ψ : ChainMap C₁ C₂) : ChainMap C₁ C₂ where
  f n := φ.f n + ψ.f n
  comm n x := by
    simp only [LinearMap.add_apply, map_add, φ.comm, ψ.comm]

private def ChainMap.neg {k : Type u} [Field k] {C₁ C₂ : ChainComplexData.{u, v} k}
    (φ : ChainMap C₁ C₂) : ChainMap C₁ C₂ where
  f n := -φ.f n
  comm n x := by
    simp only [LinearMap.neg_apply, map_neg, φ.comm]

private def ChainMap.sub {k : Type u} [Field k] {C₁ C₂ : ChainComplexData.{u, v} k}
    (φ ψ : ChainMap C₁ C₂) : ChainMap C₁ C₂ where
  f n := φ.f n - ψ.f n
  comm n x := by
    simp only [LinearMap.sub_apply, map_sub, φ.comm, ψ.comm]

private def ChainIso.refl {k : Type u} [Field k] (C : ChainComplexData.{u, v} k) :
    ChainIso C C where
  toMap := ChainMap.id C
  invMap := ChainMap.id C
  left_inv _ _ := rfl
  right_inv _ _ := rfl

private def ChainIso.symm {k : Type u} [Field k] {C₁ C₂ : ChainComplexData.{u, v} k}
    (e : ChainIso C₁ C₂) : ChainIso C₂ C₁ where
  toMap := e.invMap
  invMap := e.toMap
  left_inv := e.right_inv
  right_inv := e.left_inv

private def ChainIso.trans {k : Type u} [Field k] {C₁ C₂ C₃ : ChainComplexData.{u, v} k}
    (e₁ : ChainIso C₁ C₂) (e₂ : ChainIso C₂ C₃) : ChainIso C₁ C₃ where
  toMap := e₂.toMap.comp e₁.toMap
  invMap := e₁.invMap.comp e₂.invMap
  left_inv n x := by
    simp only [ChainMap.comp, LinearMap.coe_comp, Function.comp_apply]
    rw [e₂.left_inv, e₁.left_inv]
  right_inv n y := by
    simp only [ChainMap.comp, LinearMap.coe_comp, Function.comp_apply]
    rw [e₁.right_inv, e₂.right_inv]

/-- Chain map `d ∘ h + h ∘ d` induced by a homotopy `h`. -/
private def htpyDiff {k : Type u} [Field k] (C₁ C₂ : ChainComplexData.{u, v} k)
    (h : ∀ n : ℤ, C₁.V n →ₗ[k] C₂.V (n + 1)) : ChainMap C₁ C₂ where
  f n :=
    (castV C₂ (by omega : n + 1 - 1 = n)).toLinearMap.comp (C₂.d (n + 1) |>.comp (h n)) +
      (castV C₂ (by omega : n - 1 + 1 = n)).toLinearMap.comp ((h (n - 1)).comp (C₁.d n))
  comm n x := by
    simp only [LinearMap.add_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have hd1 : C₂.d n (castV C₂ (by omega : n + 1 - 1 = n) (C₂.d (n + 1) (h n x))) = 0 := by
      rw [castV_d]
      have hdd : C₂.d (n + 1 - 1) (C₂.d (n + 1) (h n x)) = 0 := C₂.d_sq (n + 1) (h n x)
      rw [hdd, map_zero]
    have hd2 : castV C₂ (by omega : n - 1 - 1 + 1 = n - 1)
        (h (n - 1 - 1) (C₁.d (n - 1) (C₁.d n x))) = 0 := by
      rw [C₁.d_sq n x, map_zero, map_zero]
    rw [map_add, hd1, zero_add, hd2, add_zero]
    rw [castV_d]

private lemma htpyDiff_def {k : Type u} [Field k] {C₁ C₂ : ChainComplexData.{u, v} k}
    (h : ∀ n : ℤ, C₁.V n →ₗ[k] C₂.V (n + 1)) (n : ℤ) (x : C₁.V n) :
    (htpyDiff C₁ C₂ h).f n x =
      castV C₂ (by omega : n + 1 - 1 = n) (C₂.d (n + 1) (h n x)) +
        castV C₂ (by omega : n - 1 + 1 = n) (h (n - 1) (C₁.d n x)) :=
  rfl

private lemma isChainHomotopy_iff_htpyDiff {k : Type u} [Field k]
    {C₁ C₂ : ChainComplexData.{u, v} k} (f g : ChainMap C₁ C₂)
    (h : ∀ n : ℤ, C₁.V n →ₗ[k] C₂.V (n + 1)) :
    IsChainHomotopy f g h ↔ ∀ n x, f.f n x - g.f n x = (htpyDiff C₁ C₂ h).f n x :=
  Iff.rfl

private lemma comp_htpyDiff_left {k : Type u} [Field k] {C₁ C₂ C₃ : ChainComplexData.{u, v} k}
    (φ : ChainMap C₂ C₃) (h : ∀ n : ℤ, C₁.V n →ₗ[k] C₂.V (n + 1)) (n : ℤ) (x : C₁.V n) :
    φ.f n ((htpyDiff C₁ C₂ h).f n x) =
      (htpyDiff C₁ C₃ (fun m => (φ.f (m + 1)).comp (h m))).f n x := by
  simp only [htpyDiff_def, map_add, LinearMap.coe_comp, Function.comp_apply]
  rw [← castV_chainMap φ, ← castV_chainMap φ, φ.comm]

private lemma comp_htpyDiff_right {k : Type u} [Field k] {C₁ C₂ C₃ : ChainComplexData.{u, v} k}
    (h : ∀ n : ℤ, C₂.V n →ₗ[k] C₃.V (n + 1)) (ψ : ChainMap C₁ C₂) (n : ℤ) (x : C₁.V n) :
    (htpyDiff C₂ C₃ h).f n (ψ.f n x) =
      (htpyDiff C₁ C₃ (fun m => (h m).comp (ψ.f m))).f n x := by
  simp only [htpyDiff_def, LinearMap.coe_comp, Function.comp_apply, ψ.comm]

private lemma transport_homotopy {k : Type u} [Field k]
    {A₁ A₂ B₁ B₂ : ChainComplexData.{u, v} k}
    (eA : ChainIso A₁ A₂) (eB : ChainIso B₁ B₂)
    {f g : ChainMap A₁ B₁} {h : ∀ n : ℤ, A₁.V n →ₗ[k] B₁.V (n + 1)}
    (hh : IsChainHomotopy f g h) :
    IsChainHomotopy
      ((eB.toMap.comp f).comp eA.invMap)
      ((eB.toMap.comp g).comp eA.invMap)
      (fun n => ((eB.toMap.f (n + 1)).comp (h n)).comp (eA.invMap.f n)) := by
  intro n y
  simp only [ChainMap.comp, LinearMap.coe_comp, Function.comp_apply]
  have hh' : f.f n (eA.invMap.f n y) - g.f n (eA.invMap.f n y) =
      (htpyDiff A₁ B₁ h).f n (eA.invMap.f n y) := hh n (eA.invMap.f n y)
  rw [← map_sub, hh']
  rw [comp_htpyDiff_left eB.toMap h n (eA.invMap.f n y)]
  exact comp_htpyDiff_right (fun m => (eB.toMap.f (m + 1)).comp (h m)) eA.invMap n y

private lemma isChainHomotopy_of_iso_id {k : Type u} [Field k]
    {A B : ChainComplexData.{u, v} k} (e : ChainIso A B)
    {f : ChainMap A A} {h : ∀ n : ℤ, A.V n →ₗ[k] A.V (n + 1)}
    (hh : IsChainHomotopy f (ChainMap.id A) h) :
    IsChainHomotopy ((e.toMap.comp f).comp e.invMap) (ChainMap.id B)
      (fun n => ((e.toMap.f (n + 1)).comp (h n)).comp (e.invMap.f n)) := by
  have ht := transport_homotopy e e hh
  intro n y
  have h1 := ht n y
  have hid : ((e.toMap.comp (ChainMap.id A)).comp e.invMap).f n y = y := by
    simp [ChainMap.comp, ChainMap.id, e.right_inv]
  rwa [hid] at h1

/-! ### Product / block-triangular chain complexes -/

/-- Block-triangular chain complex on `S.V n × Q.V n` with twist `τ`. -/
private def prodComplex {k : Type u} [Field k]
    (S Q : ChainComplexData.{u, v} k)
    (τ : ∀ n : ℤ, Q.V n →ₗ[k] S.V (n - 1))
    (hτ : ∀ (n : ℤ) (q : Q.V n), S.d (n - 1) (τ n q) + τ (n - 1) (Q.d n q) = 0) :
    ChainComplexData.{u, v} k where
  V n := S.V n × Q.V n
  d n :=
    { toFun := fun p => (S.d n p.1 + τ n p.2, Q.d n p.2)
      map_add' := fun p q => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (by simp only [Prod.snd_add, map_add])
      map_smul' := fun r p => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add])
        (by simp only [Prod.smul_snd, map_smul, RingHom.id_apply]) }
  d_sq n p := by
    ext
    · change S.d (n - 1) (S.d n p.1 + τ n p.2) + τ (n - 1) (Q.d n p.2) = 0
      rw [map_add, S.d_sq n p.1, zero_add, hτ n p.2]
    · exact Q.d_sq n p.2

/-- Canonical subcomplex `S × {0}` inside `prodComplex S Q τ hτ`. -/
private def prodSub {k : Type u} [Field k]
    (S Q : ChainComplexData.{u, v} k)
    (τ : ∀ n : ℤ, Q.V n →ₗ[k] S.V (n - 1))
    (hτ : ∀ (n : ℤ) (q : Q.V n), S.d (n - 1) (τ n q) + τ (n - 1) (Q.d n q) = 0) :
    Subcomplex (prodComplex S Q τ hτ) where
  S n := LinearMap.ker (LinearMap.snd k (S.V n) (Q.V n))
  closed n x hx := by
    change Q.d n x.2 = 0
    have hx0 : x.2 = 0 := hx
    rw [hx0, map_zero]

private def prodSubIso {k : Type u} [Field k]
    (S Q : ChainComplexData.{u, v} k)
    (τ : ∀ n : ℤ, Q.V n →ₗ[k] S.V (n - 1))
    (hτ : ∀ (n : ℤ) (q : Q.V n), S.d (n - 1) (τ n q) + τ (n - 1) (Q.d n q) = 0) :
    ChainIso S (prodSub S Q τ hτ).toComplex where
  toMap :=
    { f := fun n =>
        { toFun := fun s => ⟨(s, 0), rfl⟩
          map_add' := fun a b => Subtype.ext (Prod.ext rfl
            (by change (0 : Q.V n) = 0 + 0; rw [add_zero]))
          map_smul' := fun r a => Subtype.ext (Prod.ext rfl
            (by change (0 : Q.V n) = r • 0; rw [smul_zero])) }
      comm := fun n s => Subtype.ext <| by
        refine Prod.ext ?_ ?_
        · change S.d n s + τ n 0 = S.d n s
          rw [map_zero, add_zero]
        · change Q.d n 0 = 0
          exact map_zero _ }
  invMap :=
    { f := fun n =>
        { toFun := fun x => x.1.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun n x => by
        change S.d n x.1.1 = S.d n x.1.1 + τ n x.1.2
        have hx0 : x.1.2 = 0 := x.2
        rw [hx0, map_zero, add_zero] }
  left_inv _ _ := rfl
  right_inv _ x := Subtype.ext (Prod.ext rfl x.2.symm)

private def prodQuotIso {k : Type u} [Field k]
    (S Q : ChainComplexData.{u, v} k)
    (τ : ∀ n : ℤ, Q.V n →ₗ[k] S.V (n - 1))
    (hτ : ∀ (n : ℤ) (q : Q.V n), S.d (n - 1) (τ n q) + τ (n - 1) (Q.d n q) = 0) :
    ChainIso (prodSub S Q τ hτ).quot Q where
  toMap :=
    { f := fun n =>
        Submodule.liftQ _ (LinearMap.snd k (S.V n) (Q.V n)) (le_refl _)
      comm := fun n q => by
        obtain ⟨⟨s, q'⟩, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl }
  invMap :=
    { f := fun n =>
        (Submodule.mkQ ((prodSub S Q τ hτ).S n)).comp (LinearMap.inr k (S.V n) (Q.V n))
      comm := fun n q => by
        change Submodule.mkQ ((prodSub S Q τ hτ).S (n - 1)) (S.d n 0 + τ n q, Q.d n q) =
          Submodule.mkQ ((prodSub S Q τ hτ).S (n - 1)) (0, Q.d n q)
        refine (Submodule.Quotient.eq ((prodSub S Q τ hτ).S (n - 1))).mpr ?_
        change Q.d n q - Q.d n q = 0
        exact sub_self _ }
  left_inv n q := by
    obtain ⟨⟨s, q'⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    change Submodule.mkQ ((prodSub S Q τ hτ).S n) (0, q') =
      Submodule.mkQ ((prodSub S Q τ hτ).S n) (s, q')
    refine (Submodule.Quotient.eq ((prodSub S Q τ hτ).S n)).mpr ?_
    change q' - q' = 0
    exact sub_self _
  right_inv _ _ := rfl

/-! ### Splitting a subcomplex over a field -/

private structure SubcomplexSplit {k : Type u} [Field k]
    (C : ChainComplexData.{u, v} k) (S : Subcomplex C) where
  π : ∀ n : ℤ, C.V n →ₗ[k] S.toComplex.V n
  π_incl : ∀ (n : ℤ) (s : S.toComplex.V n), π n s.1 = s
  σ : ∀ n : ℤ, S.quot.V n →ₗ[k] C.V n
  proj_σ : ∀ (n : ℤ) (q : S.quot.V n), S.proj.f n (σ n q) = q
  π_σ : ∀ (n : ℤ) (q : S.quot.V n), π n (σ n q) = 0
  decomp : ∀ (n : ℤ) (x : C.V n), (π n x).1 + σ n (S.proj.f n x) = x
  τ : ∀ n : ℤ, S.quot.V n →ₗ[k] S.toComplex.V (n - 1)
  τ_def : ∀ (n : ℤ) (q : S.quot.V n), τ n q = π (n - 1) (C.d n (σ n q))
  hτ : ∀ (n : ℤ) (q : S.quot.V n),
    S.toComplex.d (n - 1) (τ n q) + τ (n - 1) (S.quot.d n q) = 0

private def makeSplit {k : Type u} [Field k]
    (C : ChainComplexData.{u, v} k) (S : Subcomplex C) : SubcomplexSplit C S := by
  let π : ∀ n : ℤ, C.V n →ₗ[k] S.toComplex.V n :=
    fun n => (S.S n).subtype.leftInverse
  have hπ : ∀ (n : ℤ) (s : S.toComplex.V n), π n s.1 = s :=
    fun n s => LinearMap.leftInverse_apply_of_inj (S.S n).ker_subtype s
  let raw : ∀ n : ℤ, C.V n →ₗ[k] C.V n :=
    fun n => LinearMap.id - (S.S n).subtype.comp (π n)
  have hker : ∀ n : ℤ, S.S n ≤ LinearMap.ker (raw n) := fun n x hx => by
    let s : S.toComplex.V n := ⟨x, hx⟩
    change x - (π n s.1).1 = 0
    rw [hπ n s, sub_self]
  let σ : ∀ n : ℤ, S.quot.V n →ₗ[k] C.V n :=
    fun n => (S.S n).liftQ (raw n) (hker n)
  have hσ_mkQ : ∀ (n : ℤ) (x : C.V n), σ n (S.proj.f n x) = x - (π n x).1 :=
    fun _ _ => rfl
  have hproj_σ : ∀ (n : ℤ) (q : S.quot.V n), S.proj.f n (σ n q) = q := fun n q => by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (S.S n) q
    have hxq : S.proj.f n x = q := hx
    rw [← hxq, hσ_mkQ]
    change S.proj.f n (x - (π n x).1) = S.proj.f n x
    refine (Submodule.Quotient.eq (S.S n)).mpr ?_
    change x - (π n x).1 - x ∈ S.S n
    rw [sub_sub_cancel_left, neg_mem_iff]
    exact (π n x).2
  have hπ_σ : ∀ (n : ℤ) (q : S.quot.V n), π n (σ n q) = 0 := fun n q => by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (S.S n) q
    have hxq : S.proj.f n x = q := hx
    rw [← hxq, hσ_mkQ, map_sub, hπ n (π n x), sub_self]
  have hdecomp : ∀ (n : ℤ) (x : C.V n), (π n x).1 + σ n (S.proj.f n x) = x := fun n x => by
    rw [hσ_mkQ, add_sub_cancel]
  let τ : ∀ n : ℤ, S.quot.V n →ₗ[k] S.toComplex.V (n - 1) :=
    fun n => (π (n - 1)).comp ((C.d n).comp (σ n))
  have hhτ : ∀ (n : ℤ) (q : S.quot.V n),
      S.toComplex.d (n - 1) (τ n q) + τ (n - 1) (S.quot.d n q) = 0 := fun n q => by
    have h1 : C.d n (σ n q) = (τ n q).1 + σ (n - 1) (S.quot.d n q) := by
      have hsub := (hdecomp (n - 1) (C.d n (σ n q))).symm
      rw [← S.proj.comm, hproj_σ] at hsub
      exact hsub
    have h2 : C.d (n - 1) (C.d n (σ n q)) = 0 := C.d_sq n (σ n q)
    rw [h1, map_add] at h2
    have h3 := congrArg (π (n - 1 - 1)) h2
    rw [map_zero, map_add] at h3
    change π (n - 1 - 1) (S.toComplex.d (n - 1) (τ n q)).1 + τ (n - 1) (S.quot.d n q) = 0 at h3
    rwa [hπ (n - 1 - 1)] at h3
  exact ⟨π, hπ, σ, hproj_σ, hπ_σ, hdecomp, τ, fun _ _ => rfl, hhτ⟩

private def splitIso {k : Type u} [Field k]
    {C : ChainComplexData.{u, v} k} {S : Subcomplex C} (sp : SubcomplexSplit C S) :
    ChainIso C (prodComplex S.toComplex S.quot sp.τ sp.hτ) where
  toMap :=
    { f := fun n => (sp.π n).prod (S.proj.f n)
      comm := fun n x => by
        have hx := sp.decomp n x
        refine Prod.ext ?_ ?_
        · change S.toComplex.d n (sp.π n x) + sp.τ n (S.proj.f n x) = sp.π (n - 1) (C.d n x)
          conv_rhs => rw [← hx]
          rw [map_add, map_add]
          have hd_incl : C.d n (sp.π n x).1 = (S.toComplex.d n (sp.π n x)).1 := rfl
          rw [hd_incl, sp.π_incl, sp.τ_def]
        · exact S.proj.comm n x }
  invMap :=
    { f := fun n =>
        { toFun := fun p => p.1.1 + sp.σ n p.2
          map_add' := fun a b => by
            have ha : (a.1 + b.1).1 = a.1.1 + b.1.1 := rfl
            change (a.1 + b.1).1 + sp.σ n (a.2 + b.2) =
              (a.1.1 + sp.σ n a.2) + (b.1.1 + sp.σ n b.2)
            rw [ha, map_add]
            abel
          map_smul' := fun r a => by
            have hs : (r • a.1).1 = r • a.1.1 := rfl
            change (r • a.1).1 + sp.σ n (r • a.2) = r • (a.1.1 + sp.σ n a.2)
            rw [hs, map_smul, smul_add] }
      comm := fun n p => by
        change C.d n (p.1.1 + sp.σ n p.2) =
          (S.toComplex.d n p.1 + sp.τ n p.2).1 + sp.σ (n - 1) (S.quot.d n p.2)
        have h1 : C.d n (sp.σ n p.2) = (sp.τ n p.2).1 + sp.σ (n - 1) (S.quot.d n p.2) := by
          have hd := (sp.decomp (n - 1) (C.d n (sp.σ n p.2))).symm
          rw [← S.proj.comm, sp.proj_σ, ← sp.τ_def] at hd
          exact hd
        rw [map_add, h1]
        have hd_incl : C.d n p.1.1 = (S.toComplex.d n p.1).1 := rfl
        rw [hd_incl]
        change (S.toComplex.d n p.1).1 + ((sp.τ n p.2).1 + sp.σ (n - 1) (S.quot.d n p.2)) =
          ((S.toComplex.d n p.1).1 + (sp.τ n p.2).1) + sp.σ (n - 1) (S.quot.d n p.2)
        rw [add_assoc] }
  left_inv n x := sp.decomp n x
  right_inv n p := by
    refine Prod.ext ?_ ?_
    · change sp.π n (p.1.1 + sp.σ n p.2) = p.1
      rw [map_add, sp.π_incl, sp.π_σ, add_zero]
    · change S.proj.f n (p.1.1 + sp.σ n p.2) = p.2
      rw [map_add, sp.proj_σ]
      have h0 : S.proj.f n p.1.1 = 0 := (Submodule.Quotient.mk_eq_zero (S.S n)).2 p.1.2
      rw [h0, zero_add]

/-! ### Part 1 on product complexes -/

private lemma part1_on_prod {k : Type u} [Field k]
    (S₁ Q₁ S₂ Q₂ : ChainComplexData.{u, v} k)
    (τ₁ : ∀ n : ℤ, Q₁.V n →ₗ[k] S₁.V (n - 1))
    (hτ₁ : ∀ (n : ℤ) (q : Q₁.V n), S₁.d (n - 1) (τ₁ n q) + τ₁ (n - 1) (Q₁.d n q) = 0)
    (f₁ : ChainMap S₁ S₂) (g₁ : ChainMap S₂ S₁)
    (h₁ : ∀ n : ℤ, S₁.V n →ₗ[k] S₁.V (n + 1))
    (k₁ : ∀ n : ℤ, S₂.V n →ₗ[k] S₂.V (n + 1))
    (f₂ : ChainMap Q₁ Q₂) (g₂ : ChainMap Q₂ Q₁)
    (h₂ : ∀ n : ℤ, Q₁.V n →ₗ[k] Q₁.V (n + 1))
    (k₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] Q₂.V (n + 1))
    (hf₁ : IsChainHomotopy (g₁.comp f₁) (ChainMap.id S₁) h₁)
    (hk₁ : IsChainHomotopy (f₁.comp g₁) (ChainMap.id S₂) k₁)
    (hf₂ : IsChainHomotopy (g₂.comp f₂) (ChainMap.id Q₁) h₂)
    (hk₂ : IsChainHomotopy (f₂.comp g₂) (ChainMap.id Q₂) k₂) :
    ∃ (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
      (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
      (f : ChainMap (prodComplex S₁ Q₁ τ₁ hτ₁) (prodComplex S₂ Q₂ τ₂ hτ₂))
      (g : ChainMap (prodComplex S₂ Q₂ τ₂ hτ₂) (prodComplex S₁ Q₁ τ₁ hτ₁))
      (H : ∀ n : ℤ, (S₁.V n × Q₁.V n) →ₗ[k] (S₁.V (n + 1) × Q₁.V (n + 1)))
      (K : ∀ n : ℤ, (S₂.V n × Q₂.V n) →ₗ[k] (S₂.V (n + 1) × Q₂.V (n + 1))),
      IsChainHomotopy (g.comp f) (ChainMap.id (prodComplex S₁ Q₁ τ₁ hτ₁)) H ∧
      IsChainHomotopy (f.comp g) (ChainMap.id (prodComplex S₂ Q₂ τ₂ hτ₂)) K ∧
      (∀ (n : ℤ) (s : S₁.V n), f.f n (s, 0) = (f₁.f n s, 0)) ∧
      (∀ (n : ℤ) (s : S₁.V n) (q : Q₁.V n), (f.f n (s, q)).2 = f₂.f n q) ∧
      (∀ (n : ℤ) (s' : S₂.V n), g.f n (s', 0) = (g₁.f n s', 0)) ∧
      (∀ (n : ℤ) (s' : S₂.V n) (q' : Q₂.V n), (g.f n (s', q')).2 = g₂.f n q') ∧
      (∀ (n : ℤ) (s : S₁.V n), (H n (s, 0)).2 = 0) ∧
      (∀ (n : ℤ) (s' : S₂.V n), (K n (s', 0)).2 = 0) ∧
      (∀ (n : ℤ) (s : S₁.V n), (H n (s, 0)).1 = h₁ n s) ∧
      (∀ (n : ℤ) (s' : S₂.V n),
        (K n (s', 0)).1 =
          f₁.f (n + 1) (-g₁.f (n + 1) (k₁ n s') + h₁ n (g₁.f n s')) + k₁ n s') := by
  let P₁ := prodComplex S₁ Q₁ τ₁ hτ₁
  let τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1) :=
    fun n => (f₁.f (n - 1)).comp ((τ₁ n).comp (g₂.f n))
  have hτ₂ : ∀ (n : ℤ) (q' : Q₂.V n),
      S₂.d (n - 1) (τ₂ n q') + τ₂ (n - 1) (Q₂.d n q') = 0 := fun n q' => by
    simp only [τ₂, LinearMap.coe_comp, Function.comp_apply]
    rw [f₁.comm, ← g₂.comm, ← map_add, hτ₁ n (g₂.f n q'), map_zero]
  let P₂ := prodComplex S₂ Q₂ τ₂ hτ₂
  -- Correction terms `δ` for `f` and `ε` for `g₀`
  let δ : ∀ n : ℤ, Q₁.V n →ₗ[k] S₂.V n :=
    fun n => (f₁.f n).comp ((castV S₁ (by omega : n + 1 - 1 = n)).toLinearMap.comp
      ((τ₁ (n + 1)).comp (h₂ n)))
  let ε : ∀ n : ℤ, Q₂.V n →ₗ[k] S₁.V n :=
    fun n => (castV S₁ (by omega : n - 1 + 1 = n)).toLinearMap.comp
      ((h₁ (n - 1)).comp ((τ₁ n).comp (g₂.f n)))
  -- Key cocycle / homotopy cancellations for `δ` and `ε`
  have hδ_comm : ∀ (n : ℤ) (q : Q₁.V n),
      S₂.d n (δ n q) + τ₂ n (f₂.f n q) = f₁.f (n - 1) (τ₁ n q) + δ (n - 1) (Q₁.d n q) := by
    intro n q
    have hf2q := hf₂ n q
    simp only [ChainMap.comp, ChainMap.id, LinearMap.coe_comp, LinearMap.id_coe,
      Function.comp_apply, _root_.id] at hf2q
    have hq_diff : g₂.f n (f₂.f n q) =
        q + castV Q₁ (by omega : n + 1 - 1 = n) (Q₁.d (n + 1) (h₂ n q)) +
          castV Q₁ (by omega : n - 1 + 1 = n) (h₂ (n - 1) (Q₁.d n q)) := by
      rw [add_assoc, ← hf2q]; abel
    have hτ2f2 : τ₂ n (f₂.f n q) =
        f₁.f (n - 1) (τ₁ n q) +
          f₁.f (n - 1) (τ₁ n (castV Q₁ (by omega : n + 1 - 1 = n) (Q₁.d (n + 1) (h₂ n q)))) +
          f₁.f (n - 1) (τ₁ n (castV Q₁ (by omega : n - 1 + 1 = n) (h₂ (n - 1) (Q₁.d n q)))) := by
      simp only [τ₂, LinearMap.coe_comp, Function.comp_apply]
      rw [hq_diff, map_add, map_add, map_add, map_add]
    have ht1 : f₁.f (n - 1) (τ₁ n (castV Q₁ (by omega : n + 1 - 1 = n) (Q₁.d (n + 1) (h₂ n q)))) =
        -S₂.d n (δ n q) := by
      have hcast1 : τ₁ n (castV Q₁ (by omega : n + 1 - 1 = n) (Q₁.d (n + 1) (h₂ n q))) =
          castV S₁ (by omega : n + 1 - 1 - 1 = n - 1) (τ₁ (n + 1 - 1) (Q₁.d (n + 1) (h₂ n q))) := by
        rw [← castV_linear τ₁ (by omega : n + 1 - 1 = n)]
      have hcoc : τ₁ (n + 1 - 1) (Q₁.d (n + 1) (h₂ n q)) =
          -S₁.d (n + 1 - 1) (τ₁ (n + 1) (h₂ n q)) :=
        eq_neg_of_add_eq_zero_right (hτ₁ (n + 1) (h₂ n q))
      rw [hcast1, hcoc, map_neg, map_neg]
      have hd1 : castV S₁ (by omega : n + 1 - 1 - 1 = n - 1) (S₁.d (n + 1 - 1) (τ₁ (n + 1) (h₂ n q))) =
          S₁.d n (castV S₁ (by omega : n + 1 - 1 = n) (τ₁ (n + 1) (h₂ n q))) := by
        rw [castV_d]
      rw [hd1, ← f₁.comm]
      rfl
    have ht2 : f₁.f (n - 1) (τ₁ n (castV Q₁ (by omega : n - 1 + 1 = n) (h₂ (n - 1) (Q₁.d n q)))) =
        δ (n - 1) (Q₁.d n q) := by
      have hcast2 : τ₁ n (castV Q₁ (by omega : n - 1 + 1 = n) (h₂ (n - 1) (Q₁.d n q))) =
          castV S₁ (by omega : n - 1 + 1 - 1 = n - 1) (τ₁ (n - 1 + 1) (h₂ (n - 1) (Q₁.d n q))) := by
        rw [← castV_linear τ₁ (by omega : n - 1 + 1 = n)]
      rw [hcast2]
      rfl
    rw [hτ2f2, ht1, ht2]
    abel
  have hε_comm : ∀ (n : ℤ) (q' : Q₂.V n),
      S₁.d n (ε n q') + τ₁ n (g₂.f n q') =
        g₁.f (n - 1) (τ₂ n q') + ε (n - 1) (Q₂.d n q') := by
    intro n q'
    have hg1 := hf₁ (n - 1) (τ₁ n (g₂.f n q'))
    simp only [ChainMap.comp, ChainMap.id, LinearMap.coe_comp, LinearMap.id_coe,
      Function.comp_apply, _root_.id] at hg1
    have hg2 : g₁.f (n - 1) (τ₂ n q') =
        τ₁ n (g₂.f n q') +
          castV S₁ (by omega : n - 1 + 1 - 1 = n - 1) (S₁.d (n - 1 + 1) (h₁ (n - 1) (τ₁ n (g₂.f n q')))) +
          castV S₁ (by omega : n - 1 - 1 + 1 = n - 1) (h₁ (n - 1 - 1) (S₁.d (n - 1) (τ₁ n (g₂.f n q')))) := by
      change g₁.f (n - 1) (f₁.f (n - 1) (τ₁ n (g₂.f n q'))) = _
      rw [add_assoc, ← hg1]; abel
    have hs1 : castV S₁ (by omega : n - 1 + 1 - 1 = n - 1) (S₁.d (n - 1 + 1) (h₁ (n - 1) (τ₁ n (g₂.f n q')))) =
        S₁.d n (ε n q') := by
      simp only [ε, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [castV_d]
    have hs2 : castV S₁ (by omega : n - 1 - 1 + 1 = n - 1) (h₁ (n - 1 - 1) (S₁.d (n - 1) (τ₁ n (g₂.f n q')))) =
        -ε (n - 1) (Q₂.d n q') := by
      have hcoc := eq_neg_of_add_eq_zero_left (hτ₁ n (g₂.f n q'))
      rw [hcoc, map_neg, map_neg, g₂.comm]
      rfl
    rw [hg2, hs1, hs2]
    abel
  -- Chain maps `f : P₁ → P₂` and `g₀ : P₂ → P₁`
  let f : ChainMap P₁ P₂ :=
    { f := fun n =>
        { toFun := fun p => (f₁.f n p.1 + δ n p.2, f₂.f n p.2)
          map_add' := fun a b => Prod.ext
            (by change f₁.f n (a.1 + b.1) + δ n (a.2 + b.2) =
                  (f₁.f n a.1 + δ n a.2) + (f₁.f n b.1 + δ n b.2)
                rw [map_add, map_add]; abel)
            (by change f₂.f n (a.2 + b.2) = f₂.f n a.2 + f₂.f n b.2
                exact map_add _ _ _)
          map_smul' := fun r a => Prod.ext
            (by change f₁.f n (r • a.1) + δ n (r • a.2) = r • (f₁.f n a.1 + δ n a.2)
                rw [map_smul, map_smul, smul_add])
            (by change f₂.f n (r • a.2) = r • f₂.f n a.2
                exact map_smul _ _ _) }
      comm := fun n p => by
        refine Prod.ext ?_ ?_
        · change S₂.d n (f₁.f n p.1 + δ n p.2) + τ₂ n (f₂.f n p.2) =
            f₁.f (n - 1) (S₁.d n p.1 + τ₁ n p.2) + δ (n - 1) (Q₁.d n p.2)
          rw [map_add, map_add, f₁.comm]
          have hd := hδ_comm n p.2
          rw [add_assoc, hd, ← add_assoc]
        · exact f₂.comm n p.2 }
  let g₀ : ChainMap P₂ P₁ :=
    { f := fun n =>
        { toFun := fun p => (g₁.f n p.1 + ε n p.2, g₂.f n p.2)
          map_add' := fun a b => Prod.ext
            (by change g₁.f n (a.1 + b.1) + ε n (a.2 + b.2) =
                  (g₁.f n a.1 + ε n a.2) + (g₁.f n b.1 + ε n b.2)
                rw [map_add, map_add]; abel)
            (by change g₂.f n (a.2 + b.2) = g₂.f n a.2 + g₂.f n b.2
                exact map_add _ _ _)
          map_smul' := fun r a => Prod.ext
            (by change g₁.f n (r • a.1) + ε n (r • a.2) = r • (g₁.f n a.1 + ε n a.2)
                rw [map_smul, map_smul, smul_add])
            (by change g₂.f n (r • a.2) = r • g₂.f n a.2
                exact map_smul _ _ _) }
      comm := fun n p => by
        refine Prod.ext ?_ ?_
        · change S₁.d n (g₁.f n p.1 + ε n p.2) + τ₁ n (g₂.f n p.2) =
            g₁.f (n - 1) (S₂.d n p.1 + τ₂ n p.2) + ε (n - 1) (Q₂.d n p.2)
          rw [map_add, map_add, g₁.comm]
          have he := hε_comm n p.2
          rw [add_assoc, he, ← add_assoc]
        · exact g₂.comm n p.2 }
  -- Diagonal homotopies `H₀` and `K₀`
  let H₀ : ∀ n : ℤ, P₁.V n →ₗ[k] P₁.V (n + 1) :=
    fun n => (h₁ n).prodMap (h₂ n)
  let K₀ : ∀ n : ℤ, P₂.V n →ₗ[k] P₂.V (n + 1) :=
    fun n => (k₁ n).prodMap (k₂ n)
  -- Helper lemmas for `castV P₁` and `castV P₂` on products
  have hcastP1 : ∀ {a b : ℤ} (hab : a = b) (p : P₁.V a),
      castV P₁ hab p = (castV S₁ hab p.1, castV Q₁ hab p.2) := by
    intro a b hab p; subst hab; rfl
  have hcastP2 : ∀ {a b : ℤ} (hab : a = b) (p : P₂.V a),
      castV P₂ hab p = (castV S₂ hab p.1, castV Q₂ hab p.2) := by
    intro a b hab p; subst hab; rfl
  -- `u := g₀ ∘ f - (d H₀ + H₀ d)` has form `(s, q) ↦ (s + α q, q)`
  let u : ChainMap P₁ P₁ := ChainMap.sub (g₀.comp f) (htpyDiff P₁ P₁ H₀)
  let α : ∀ n : ℤ, Q₁.V n →ₗ[k] S₁.V n :=
    fun n =>
      { toFun := fun q => (u.f n (0, q)).1 - 0
        map_add' := fun a b => by
          have h0 : ((0, a + b) : P₁.V n) = ((0, a) : P₁.V n) + ((0, b) : P₁.V n) :=
            Prod.ext (by change (0 : S₁.V n) = 0 + 0; rw [add_zero]) rfl
          have h1 : (u.f n ((0, a + b) : P₁.V n)).1 =
              (u.f n ((0, a) : P₁.V n)).1 + (u.f n ((0, b) : P₁.V n)).1 :=
            (congrArg (fun p : P₁.V n => (u.f n p).1) h0).trans <|
              congrArg Prod.fst ((u.f n).map_add ((0, a) : P₁.V n) ((0, b) : P₁.V n))
          change (u.f n ((0, a + b) : P₁.V n)).1 - 0 =
            ((u.f n (0, a)).1 - 0) + ((u.f n (0, b)).1 - 0)
          rw [h1]
          simp only [sub_zero]
        map_smul' := fun r a => by
          have h0 : ((0, r • a) : P₁.V n) = r • ((0, a) : P₁.V n) :=
            Prod.ext (by change (0 : S₁.V n) = r • 0; rw [smul_zero]) rfl
          have h1 : (u.f n ((0, r • a) : P₁.V n)).1 =
              r • (u.f n ((0, a) : P₁.V n)).1 :=
            (congrArg (fun p : P₁.V n => (u.f n p).1) h0).trans <|
              congrArg Prod.fst ((u.f n).map_smul r ((0, a) : P₁.V n))
          change (u.f n ((0, r • a) : P₁.V n)).1 - 0 = r • ((u.f n (0, a)).1 - 0)
          rw [h1]
          simp only [sub_zero] }
  have hu_form : ∀ (n : ℤ) (s : S₁.V n) (q : Q₁.V n),
      u.f n (s, q) = (s + α n q, q) := by
    intro n s q
    have hs : u.f n (s, 0) = (s, 0) := by
      have h1 := hf₁ n s
      simp only [ChainMap.comp, ChainMap.id, LinearMap.coe_comp, LinearMap.id_coe,
        Function.comp_apply, _root_.id] at h1
      refine Prod.ext ?_ ?_
      · have hc1 : (castV P₁ (by omega : n + 1 - 1 = n)
            (P₁.d (n + 1) ((h₁ n s, h₂ n 0) : P₁.V (n + 1)))).1 =
            castV S₁ (by omega : n + 1 - 1 = n) (S₁.d (n + 1) (h₁ n s) + τ₁ (n + 1) (h₂ n 0)) := by
          erw [hcastP1]; rfl
        have hc2 : (castV P₁ (by omega : n - 1 + 1 = n)
            ((h₁ (n - 1) (S₁.d n s + τ₁ n 0), h₂ (n - 1) (Q₁.d n 0)) : P₁.V (n - 1 + 1))).1 =
            castV S₁ (by omega : n - 1 + 1 = n) (h₁ (n - 1) (S₁.d n s + τ₁ n 0)) := by
          erw [hcastP1]
        change (g₁.f n (f₁.f n s + δ n 0) + ε n (f₂.f n 0)) -
            ((castV P₁ (by omega : n + 1 - 1 = n) (P₁.d (n + 1) (h₁ n s, h₂ n 0))).1 +
              (castV P₁ (by omega : n - 1 + 1 = n) (h₁ (n - 1) (S₁.d n s + τ₁ n 0), h₂ (n - 1) (Q₁.d n 0))).1) = s
        rw [hc1, hc2]
        simp only [map_zero, add_zero]
        rw [← h1]
        abel
      · have hc1 : (castV P₁ (by omega : n + 1 - 1 = n)
            (P₁.d (n + 1) ((h₁ n s, h₂ n 0) : P₁.V (n + 1)))).2 =
            castV Q₁ (by omega : n + 1 - 1 = n) (Q₁.d (n + 1) (h₂ n 0)) := by
          erw [hcastP1]; rfl
        have hc2 : (castV P₁ (by omega : n - 1 + 1 = n)
            ((h₁ (n - 1) (S₁.d n s + τ₁ n 0), h₂ (n - 1) (Q₁.d n 0)) : P₁.V (n - 1 + 1))).2 =
            castV Q₁ (by omega : n - 1 + 1 = n) (h₂ (n - 1) (Q₁.d n 0)) := by
          erw [hcastP1]
        change g₂.f n (f₂.f n 0) -
            ((castV P₁ (by omega : n + 1 - 1 = n) (P₁.d (n + 1) (h₁ n s, h₂ n 0))).2 +
              (castV P₁ (by omega : n - 1 + 1 = n) (h₁ (n - 1) (S₁.d n s + τ₁ n 0), h₂ (n - 1) (Q₁.d n 0))).2) = 0
        rw [hc1, hc2]
        simp
    have hq_snd : (u.f n (0, q)).2 = q := by
      have h2 := hf₂ n q
      simp only [ChainMap.comp, ChainMap.id, LinearMap.coe_comp, LinearMap.id_coe,
        Function.comp_apply, _root_.id] at h2
      have hc1 : (castV P₁ (by omega : n + 1 - 1 = n)
          (P₁.d (n + 1) ((h₁ n 0, h₂ n q) : P₁.V (n + 1)))).2 =
          castV Q₁ (by omega : n + 1 - 1 = n) (Q₁.d (n + 1) (h₂ n q)) := by
        erw [hcastP1]; rfl
      have hc2 : (castV P₁ (by omega : n - 1 + 1 = n)
          ((h₁ (n - 1) (S₁.d n 0 + τ₁ n q), h₂ (n - 1) (Q₁.d n q)) : P₁.V (n - 1 + 1))).2 =
          castV Q₁ (by omega : n - 1 + 1 = n) (h₂ (n - 1) (Q₁.d n q)) := by
        erw [hcastP1]
      change g₂.f n (f₂.f n q) -
          ((castV P₁ (by omega : n + 1 - 1 = n) (P₁.d (n + 1) (h₁ n 0, h₂ n q))).2 +
            (castV P₁ (by omega : n - 1 + 1 = n) (h₁ (n - 1) (S₁.d n 0 + τ₁ n q), h₂ (n - 1) (Q₁.d n q))).2) = q
      rw [hc1, hc2, ← h2]
      abel
    have hsplit : u.f n (s, q) = u.f n ((s, 0) : P₁.V n) + u.f n ((0, q) : P₁.V n) := by
      have hp : ((s, q) : P₁.V n) = ((s, 0) : P₁.V n) + ((0, q) : P₁.V n) :=
        Prod.ext (by change s = s + 0; rw [add_zero]) (by change q = 0 + q; rw [zero_add])
      conv_lhs => rw [hp]
      exact (u.f n).map_add ((s, 0) : P₁.V n) ((0, q) : P₁.V n)
    rw [hsplit, hs]
    refine Prod.ext ?_ ?_
    · change s + (u.f n (0, q)).1 = s + ((u.f n (0, q)).1 - 0)
      rw [sub_zero]
    · exact congrArg (0 + ·) hq_snd |>.trans (zero_add q) |>.trans rfl
  let u_inv_map : ∀ n : ℤ, P₁.V n →ₗ[k] P₁.V n := fun n =>
    { toFun := fun p => (p.1 - α n p.2, p.2)
      map_add' := fun a b => Prod.ext
        (by change a.1 + b.1 - α n (a.2 + b.2) = (a.1 - α n a.2) + (b.1 - α n b.2)
            rw [map_add]; abel)
        (by change a.2 + b.2 = a.2 + b.2; rfl)
      map_smul' := fun r a => Prod.ext
        (by change r • a.1 - α n (r • a.2) = r • (a.1 - α n a.2)
            rw [map_smul, smul_sub])
        (by change r • a.2 = r • a.2; rfl) }
  have hu_inv_left : ∀ n (p : P₁.V n), u_inv_map n (u.f n p) = p := fun n ⟨s, q⟩ => by
    rw [hu_form]
    refine Prod.ext (by change (s + α n q) - α n q = s; abel) rfl
  have hu_inv_right : ∀ n (p : P₁.V n), u.f n (u_inv_map n p) = p := fun n ⟨s, q⟩ => by
    change u.f n (s - α n q, q) = (s, q)
    rw [hu_form]
    refine Prod.ext (by change (s - α n q) + α n q = s; abel) rfl
  let u_inv : ChainMap P₁ P₁ :=
    { f := u_inv_map
      comm := fun n p => by
        have hinj : Function.Injective (u.f (n - 1)) := fun x y hxy => by
          have := congrArg (u_inv_map (n - 1)) hxy
          simpa [hu_inv_left] using this
        apply hinj
        rw [hu_inv_right, ← u.comm, hu_inv_right] }
  -- `v := f ∘ g₀ - (d K₀ + K₀ d)` has form `(s', q') ↦ (s' + β q', q')`
  let v : ChainMap P₂ P₂ := ChainMap.sub (f.comp g₀) (htpyDiff P₂ P₂ K₀)
  let β : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V n :=
    fun n =>
      { toFun := fun q' => (v.f n (0, q')).1
        map_add' := fun a b => by
          have h0 : ((0, a + b) : P₂.V n) = ((0, a) : P₂.V n) + ((0, b) : P₂.V n) :=
            Prod.ext (by change (0 : S₂.V n) = 0 + 0; rw [add_zero]) rfl
          exact (congrArg (fun p : P₂.V n => (v.f n p).1) h0).trans <|
            congrArg Prod.fst ((v.f n).map_add ((0, a) : P₂.V n) ((0, b) : P₂.V n))
        map_smul' := fun r a => by
          have h0 : ((0, r • a) : P₂.V n) = r • ((0, a) : P₂.V n) :=
            Prod.ext (by change (0 : S₂.V n) = r • 0; rw [smul_zero]) rfl
          exact (congrArg (fun p : P₂.V n => (v.f n p).1) h0).trans <|
            congrArg Prod.fst ((v.f n).map_smul r ((0, a) : P₂.V n)) }
  have hv_form : ∀ (n : ℤ) (s' : S₂.V n) (q' : Q₂.V n),
      v.f n (s', q') = (s' + β n q', q') := by
    intro n s' q'
    have hs : v.f n (s', 0) = (s', 0) := by
      have h1 := hk₁ n s'
      simp only [ChainMap.comp, ChainMap.id, LinearMap.coe_comp, LinearMap.id_coe,
        Function.comp_apply, _root_.id] at h1
      refine Prod.ext ?_ ?_
      · have hc1 : (castV P₂ (by omega : n + 1 - 1 = n)
            (P₂.d (n + 1) ((k₁ n s', k₂ n 0) : P₂.V (n + 1)))).1 =
            castV S₂ (by omega : n + 1 - 1 = n) (S₂.d (n + 1) (k₁ n s') + τ₂ (n + 1) (k₂ n 0)) := by
          erw [hcastP2]; rfl
        have hc2 : (castV P₂ (by omega : n - 1 + 1 = n)
            ((k₁ (n - 1) (S₂.d n s' + τ₂ n 0), k₂ (n - 1) (Q₂.d n 0)) : P₂.V (n - 1 + 1))).1 =
            castV S₂ (by omega : n - 1 + 1 = n) (k₁ (n - 1) (S₂.d n s' + τ₂ n 0)) := by
          erw [hcastP2]
        change (f₁.f n (g₁.f n s' + ε n 0) + δ n (g₂.f n 0)) -
            ((castV P₂ (by omega : n + 1 - 1 = n) (P₂.d (n + 1) (k₁ n s', k₂ n 0))).1 +
              (castV P₂ (by omega : n - 1 + 1 = n) (k₁ (n - 1) (S₂.d n s' + τ₂ n 0), k₂ (n - 1) (Q₂.d n 0))).1) = s'
        rw [hc1, hc2]
        simp only [map_zero, add_zero]
        rw [← h1]
        abel
      · have hc1 : (castV P₂ (by omega : n + 1 - 1 = n)
            (P₂.d (n + 1) ((k₁ n s', k₂ n 0) : P₂.V (n + 1)))).2 =
            castV Q₂ (by omega : n + 1 - 1 = n) (Q₂.d (n + 1) (k₂ n 0)) := by
          erw [hcastP2]; rfl
        have hc2 : (castV P₂ (by omega : n - 1 + 1 = n)
            ((k₁ (n - 1) (S₂.d n s' + τ₂ n 0), k₂ (n - 1) (Q₂.d n 0)) : P₂.V (n - 1 + 1))).2 =
            castV Q₂ (by omega : n - 1 + 1 = n) (k₂ (n - 1) (Q₂.d n 0)) := by
          erw [hcastP2]
        change f₂.f n (g₂.f n 0) -
            ((castV P₂ (by omega : n + 1 - 1 = n) (P₂.d (n + 1) (k₁ n s', k₂ n 0))).2 +
              (castV P₂ (by omega : n - 1 + 1 = n) (k₁ (n - 1) (S₂.d n s' + τ₂ n 0), k₂ (n - 1) (Q₂.d n 0))).2) = 0
        rw [hc1, hc2]
        simp
    have hq_snd : (v.f n (0, q')).2 = q' := by
      have h2 := hk₂ n q'
      simp only [ChainMap.comp, ChainMap.id, LinearMap.coe_comp, LinearMap.id_coe,
        Function.comp_apply, _root_.id] at h2
      have hc1 : (castV P₂ (by omega : n + 1 - 1 = n)
          (P₂.d (n + 1) ((k₁ n 0, k₂ n q') : P₂.V (n + 1)))).2 =
          castV Q₂ (by omega : n + 1 - 1 = n) (Q₂.d (n + 1) (k₂ n q')) := by
        erw [hcastP2]; rfl
      have hc2 : (castV P₂ (by omega : n - 1 + 1 = n)
          ((k₁ (n - 1) (S₂.d n 0 + τ₂ n q'), k₂ (n - 1) (Q₂.d n q')) : P₂.V (n - 1 + 1))).2 =
          castV Q₂ (by omega : n - 1 + 1 = n) (k₂ (n - 1) (Q₂.d n q')) := by
        erw [hcastP2]
      change f₂.f n (g₂.f n q') -
          ((castV P₂ (by omega : n + 1 - 1 = n) (P₂.d (n + 1) (k₁ n 0, k₂ n q'))).2 +
            (castV P₂ (by omega : n - 1 + 1 = n) (k₁ (n - 1) (S₂.d n 0 + τ₂ n q'), k₂ (n - 1) (Q₂.d n q'))).2) = q'
      rw [hc1, hc2, ← h2]
      abel
    have hsplit : v.f n (s', q') = v.f n ((s', 0) : P₂.V n) + v.f n ((0, q') : P₂.V n) := by
      have hp : ((s', q') : P₂.V n) = ((s', 0) : P₂.V n) + ((0, q') : P₂.V n) :=
        Prod.ext (by change s' = s' + 0; rw [add_zero]) (by change q' = 0 + q'; rw [zero_add])
      conv_lhs => rw [hp]
      exact (v.f n).map_add ((s', 0) : P₂.V n) ((0, q') : P₂.V n)
    rw [hsplit, hs]
    refine Prod.ext ?_ ?_
    · rfl
    · exact congrArg (0 + ·) hq_snd |>.trans (zero_add q') |>.trans rfl
  let v_inv_map : ∀ n : ℤ, P₂.V n →ₗ[k] P₂.V n := fun n =>
    { toFun := fun p => (p.1 - β n p.2, p.2)
      map_add' := fun a b => Prod.ext
        (by change a.1 + b.1 - β n (a.2 + b.2) = (a.1 - β n a.2) + (b.1 - β n b.2)
            rw [map_add]; abel)
        (by change a.2 + b.2 = a.2 + b.2; rfl)
      map_smul' := fun r a => Prod.ext
        (by change r • a.1 - β n (r • a.2) = r • (a.1 - β n a.2)
            rw [map_smul, smul_sub])
        (by change r • a.2 = r • a.2; rfl) }
  have hv_inv_left : ∀ n (p : P₂.V n), v_inv_map n (v.f n p) = p := fun n ⟨s', q'⟩ => by
    rw [hv_form]
    refine Prod.ext (by change (s' + β n q') - β n q' = s'; abel) rfl
  have hv_inv_right : ∀ n (p : P₂.V n), v.f n (v_inv_map n p) = p := fun n ⟨s', q'⟩ => by
    change v.f n (s' - β n q', q') = (s', q')
    rw [hv_form]
    refine Prod.ext (by change (s' - β n q') + β n q' = s'; abel) rfl
  let v_inv : ChainMap P₂ P₂ :=
    { f := v_inv_map
      comm := fun n p => by
        have hinj : Function.Injective (v.f (n - 1)) := fun x y hxy => by
          have := congrArg (v_inv_map (n - 1)) hxy
          simpa [hv_inv_left] using this
        apply hinj
        rw [hv_inv_right, ← v.comm, hv_inv_right] }
  -- Combine into `g := g_L`, `H := H_L`, `g_R`, `K_R`, `K := K_L`
  let g := u_inv.comp g₀
  let H : ∀ n : ℤ, P₁.V n →ₗ[k] P₁.V (n + 1) :=
    fun n => (u_inv.f (n + 1)).comp (H₀ n)
  let gR := g₀.comp v_inv
  let KR : ∀ n : ℤ, P₂.V n →ₗ[k] P₂.V (n + 1) :=
    fun n => (K₀ n).comp (v_inv.f n)
  let K : ∀ n : ℤ, P₂.V n →ₗ[k] P₂.V (n + 1) :=
    fun n => (f.f (n + 1)).comp (-(g.f (n + 1)).comp (KR n) + (H n).comp (gR.f n)) + KR n
  have hHL : IsChainHomotopy (g.comp f) (ChainMap.id P₁) H := by
    intro n x
    change u_inv.f n (g₀.f n (f.f n x)) - x = (htpyDiff P₁ P₁ H).f n x
    have hu1 : g₀.f n (f.f n x) = u.f n x + (htpyDiff P₁ P₁ H₀).f n x := by
      change g₀.f n (f.f n x) = (g₀.f n (f.f n x) - (htpyDiff P₁ P₁ H₀).f n x) + (htpyDiff P₁ P₁ H₀).f n x
      abel
    rw [hu1, map_add, hu_inv_left, comp_htpyDiff_left u_inv H₀ n x]
    abel
  have hKR : IsChainHomotopy (f.comp gR) (ChainMap.id P₂) KR := by
    intro n y
    change f.f n (g₀.f n (v_inv.f n y)) - y = (htpyDiff P₂ P₂ KR).f n y
    have hv1 : f.f n (g₀.f n (v_inv.f n y)) =
        v.f n (v_inv.f n y) + (htpyDiff P₂ P₂ K₀).f n (v_inv.f n y) := by
      change f.f n (g₀.f n (v_inv.f n y)) =
        (f.f n (g₀.f n (v_inv.f n y)) - (htpyDiff P₂ P₂ K₀).f n (v_inv.f n y)) +
          (htpyDiff P₂ P₂ K₀).f n (v_inv.f n y)
      abel
    rw [hv1, hv_inv_right, comp_htpyDiff_right K₀ v_inv n y]
    abel
  have hKL : IsChainHomotopy (f.comp g) (ChainMap.id P₂) K := by
    intro n y
    have hgdiff : g.f n y - gR.f n y =
        (htpyDiff P₂ P₁ (fun m => -(g.f (m + 1)).comp (KR m) + (H m).comp (gR.f m))).f n y := by
      have h1 : g.f n y - g.f n (f.f n (gR.f n y)) =
          -(htpyDiff P₂ P₁ (fun m => (g.f (m + 1)).comp (KR m))).f n y := by
        have hKRy : f.f n (gR.f n y) - y = (htpyDiff P₂ P₂ KR).f n y := hKR n y
        rw [← comp_htpyDiff_left g KR n y, ← hKRy, map_sub]
        abel
      have h2 : g.f n (f.f n (gR.f n y)) - gR.f n y =
          (htpyDiff P₂ P₁ (fun m => (H m).comp (gR.f m))).f n y := by
        rw [← comp_htpyDiff_right H gR n y]
        exact hHL n (gR.f n y)
      have hsum : g.f n y - gR.f n y =
          -(htpyDiff P₂ P₁ (fun m => (g.f (m + 1)).comp (KR m))).f n y +
            (htpyDiff P₂ P₁ (fun m => (H m).comp (gR.f m))).f n y := by
        rw [← sub_add_sub_cancel (g.f n y) (g.f n (f.f n (gR.f n y))) (gR.f n y), h1, h2]
      rw [hsum]
      simp only [htpyDiff_def, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.coe_comp, Function.comp_apply, map_add, map_neg]
      abel
    have hfdiff : f.f n (g.f n y) - y =
        (f.f n (g.f n y) - f.f n (gR.f n y)) + (f.f n (gR.f n y) - y) := by abel
    have hKR' : f.f n (gR.f n y) - y = (htpyDiff P₂ P₂ KR).f n y := hKR n y
    rw [show (f.comp g).f n y - (ChainMap.id P₂).f n y = f.f n (g.f n y) - y from rfl]
    rw [hfdiff, ← map_sub, hgdiff, comp_htpyDiff_left f _ n y, hKR']
    change (htpyDiff P₂ P₂ (fun m => (f.f (m + 1)).comp (-(g.f (m + 1)).comp (KR m) +
        (H m).comp (gR.f m)))).f n y + (htpyDiff P₂ P₂ KR).f n y =
      (htpyDiff P₂ P₂ K).f n y
    simp only [K, htpyDiff_def, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      map_add]
    abel
  refine ⟨τ₂, hτ₂, f, g, H, K, hHL, hKL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n s
    change (f₁.f n s + δ n 0, f₂.f n 0) = (f₁.f n s, 0)
    simp
  · intro n s q
    rfl
  · intro n s'
    change (g₁.f n s' + ε n 0 - α n (g₂.f n 0), g₂.f n 0) = (g₁.f n s', 0)
    simp
  · intro n s' q'
    rfl
  · intro n s
    change h₂ n 0 = 0
    simp
  · intro n s'
    change (f.f (n + 1) (-(g.f (n + 1) (KR n (s', 0))) + H n (gR.f n (s', 0))) +
      KR n (s', 0)).2 = 0
    have hv0 : v_inv.f n (s', 0) = (s', 0) := by
      change (s' - β n 0, (0 : Q₂.V n)) = _
      simp
    have hKR0 : KR n (s', 0) = (k₁ n s', 0) := by
      change K₀ n (v_inv.f n (s', 0)) = (k₁ n s', 0)
      rw [hv0]
      change (k₁ n s', k₂ n 0) = _
      simp
    have hgR0 : gR.f n (s', 0) = (g₁.f n s', 0) := by
      change g₀.f n (v_inv.f n (s', 0)) = (g₁.f n s', 0)
      rw [hv0]
      change (g₁.f n s' + ε n 0, g₂.f n 0) = _
      simp
    have hg0 : g.f (n + 1) (k₁ n s', 0) = (g₁.f (n + 1) (k₁ n s'), 0) := by
      change (g₁.f (n + 1) (k₁ n s') + ε (n + 1) 0 - α (n + 1) (g₂.f (n + 1) 0),
        g₂.f (n + 1) 0) = _
      simp
    have hH0 : H n (g₁.f n s', 0) = (h₁ n (g₁.f n s'), 0) := by
      change (h₁ n (g₁.f n s') - α (n + 1) (h₂ n 0), h₂ n 0) = _
      simp
    rw [hKR0, hgR0, hg0, hH0]
    change f₂.f (n + 1) (-(0 : Q₁.V (n + 1)) + 0) + 0 = 0
    simp
  · intro n s
    change h₁ n s - α (n + 1) (h₂ n 0) = h₁ n s
    simp
  · intro n s'
    have hv0 : v_inv.f n (s', 0) = (s', 0) := by
      change (s' - β n 0, (0 : Q₂.V n)) = _
      simp
    have hKR0 : KR n (s', 0) = (k₁ n s', 0) := by
      change K₀ n (v_inv.f n (s', 0)) = (k₁ n s', 0)
      rw [hv0]
      change (k₁ n s', k₂ n 0) = _
      simp
    have hgR0 : gR.f n (s', 0) = (g₁.f n s', 0) := by
      change g₀.f n (v_inv.f n (s', 0)) = (g₁.f n s', 0)
      rw [hv0]
      change (g₁.f n s' + ε n 0, g₂.f n 0) = _
      simp
    have hg0 : g.f (n + 1) (k₁ n s', 0) = (g₁.f (n + 1) (k₁ n s'), 0) := by
      change (g₁.f (n + 1) (k₁ n s') + ε (n + 1) 0 - α (n + 1) (g₂.f (n + 1) 0),
        g₂.f (n + 1) 0) = _
      simp
    have hH0 : H n (g₁.f n s', 0) = (h₁ n (g₁.f n s'), 0) := by
      change (h₁ n (g₁.f n s') - α (n + 1) (h₂ n 0), h₂ n 0) = _
      simp
    change (f.f (n + 1) (-(g.f (n + 1) (KR n (s', 0))) + H n (gR.f n (s', 0))) +
      KR n (s', 0)).1 = _
    have h1 : -(g.f (n + 1) (KR n (s', 0))) + H n (gR.f n (s', 0)) =
        (-g₁.f (n + 1) (k₁ n s') + h₁ n (g₁.f n s'), 0) := by
      rw [hKR0, hgR0, hg0, hH0]
      exact Prod.ext rfl (by change -(0 : Q₁.V (n + 1)) + 0 = 0; simp)
    have h2 : f.f (n + 1) (-g₁.f (n + 1) (k₁ n s') + h₁ n (g₁.f n s'), 0) =
        (f₁.f (n + 1) (-g₁.f (n + 1) (k₁ n s') + h₁ n (g₁.f n s')), 0) := by
      change (f₁.f (n + 1) _ + δ (n + 1) 0, f₂.f (n + 1) 0) = _
      simp
    have h3 : f.f (n + 1) (-(g.f (n + 1) (KR n (s', 0))) + H n (gR.f n (s', 0))) + KR n (s', 0) =
        (f₁.f (n + 1) (-g₁.f (n + 1) (k₁ n s') + h₁ n (g₁.f n s')) + k₁ n s', 0) := by
      rw [h1, h2, hKR0]
      exact Prod.ext rfl (by change (0 : Q₂.V (n + 1)) + 0 = 0; simp)
    exact congrArg Prod.fst h3

/-! ### Part 1 of `main` -/

private lemma part1 {k : Type u} [Field k]
    (C₁ : ChainComplexData.{u, v} k) (S₁ : Subcomplex C₁)
    (S₂ Q₂ : ChainComplexData.{u, v} k)
    (f₁ : ChainMap S₁.toComplex S₂) (g₁ : ChainMap S₂ S₁.toComplex)
    (h₁ : ∀ n : ℤ, S₁.toComplex.V n →ₗ[k] S₁.toComplex.V (n + 1))
    (k₁ : ∀ n : ℤ, S₂.V n →ₗ[k] S₂.V (n + 1))
    (f₂ : ChainMap S₁.quot Q₂) (g₂ : ChainMap Q₂ S₁.quot)
    (h₂ : ∀ n : ℤ, S₁.quot.V n →ₗ[k] S₁.quot.V (n + 1))
    (k₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] Q₂.V (n + 1))
    (hf₁ : IsChainHomotopy (g₁.comp f₁) (ChainMap.id S₁.toComplex) h₁)
    (hk₁ : IsChainHomotopy (f₁.comp g₁) (ChainMap.id S₂) k₁)
    (hf₂ : IsChainHomotopy (g₂.comp f₂) (ChainMap.id S₁.quot) h₂)
    (hk₂ : IsChainHomotopy (f₂.comp g₂) (ChainMap.id Q₂) k₂) :
    ∃ (C₂ : ChainComplexData.{u, v} k) (S₂_sub : Subcomplex C₂)
      (eS : ChainIso S₂ S₂_sub.toComplex) (eQ : ChainIso S₂_sub.quot Q₂)
      (f : ChainMap C₁ C₂) (g : ChainMap C₂ C₁)
      (H : ∀ n : ℤ, C₁.V n →ₗ[k] C₁.V (n + 1))
      (K : ∀ n : ℤ, C₂.V n →ₗ[k] C₂.V (n + 1)),
      IsChainHomotopy (g.comp f) (ChainMap.id C₁) H ∧
      IsChainHomotopy (f.comp g) (ChainMap.id C₂) K ∧
      (∀ (n : ℤ) (s : S₁.toComplex.V n),
        f.f n (S₁.incl.f n s) = S₂_sub.incl.f n (eS.toMap.f n (f₁.f n s))) ∧
      (∀ (n : ℤ) (x : C₁.V n),
        eQ.toMap.f n (S₂_sub.proj.f n (f.f n x)) = f₂.f n (S₁.proj.f n x)) ∧
      (∀ (n : ℤ) (s' : S₂.V n),
        g.f n (S₂_sub.incl.f n (eS.toMap.f n s')) = S₁.incl.f n (g₁.f n s')) ∧
      (∀ (n : ℤ) (y : C₂.V n),
        S₁.proj.f n (g.f n y) = g₂.f n (eQ.toMap.f n (S₂_sub.proj.f n y))) := by
  let sp := makeSplit C₁ S₁
  let e₁ := splitIso sp
  obtain ⟨τ₂, hτ₂, fp, gp, Hp, Kp, hHp, hKp, hfp_sub, hfp_quot, hgp_sub, hgp_quot, _⟩ :=
    part1_on_prod S₁.toComplex S₁.quot S₂ Q₂ sp.τ sp.hτ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ hf₁ hk₁ hf₂ hk₂
  let C₂ := prodComplex S₂ Q₂ τ₂ hτ₂
  let S₂_sub := prodSub S₂ Q₂ τ₂ hτ₂
  let eS := prodSubIso S₂ Q₂ τ₂ hτ₂
  let eQ := prodQuotIso S₂ Q₂ τ₂ hτ₂
  let f := fp.comp e₁.toMap
  let g := e₁.invMap.comp gp
  let H : ∀ n : ℤ, C₁.V n →ₗ[k] C₁.V (n + 1) :=
    fun n => ((e₁.invMap.f (n + 1)).comp (Hp n)).comp (e₁.toMap.f n)
  have hH : IsChainHomotopy (g.comp f) (ChainMap.id C₁) H := by
    have ht := transport_homotopy (ChainIso.symm e₁) (ChainIso.symm e₁) hHp
    intro n x
    have h1 := ht n x
    have hcomp1 : (((ChainIso.symm e₁).toMap.comp (gp.comp fp)).comp
        (ChainIso.symm e₁).invMap).f n x = (g.comp f).f n x := rfl
    have hcomp2 : (((ChainIso.symm e₁).toMap.comp (ChainMap.id _)).comp
        (ChainIso.symm e₁).invMap).f n x = x := by
      simp [ChainMap.comp, ChainMap.id, ChainIso.symm, e₁.left_inv]
    rw [hcomp1, hcomp2] at h1
    exact h1
  have hK : IsChainHomotopy (f.comp g) (ChainMap.id C₂) Kp := by
    intro n y
    have hcomp : (f.comp g).f n y = (fp.comp gp).f n y := by
      simp only [f, g, ChainMap.comp, LinearMap.coe_comp, Function.comp_apply]
      rw [e₁.right_inv]
    rw [hcomp]
    exact hKp n y
  refine ⟨C₂, S₂_sub, eS, eQ, f, g, H, Kp, hH, hK, ?_, ?_, ?_, ?_⟩
  · intro n s
    have he1s : e₁.toMap.f n (S₁.incl.f n s) = (s, 0) := by
      refine Prod.ext ?_ ?_
      · exact sp.π_incl n s
      · change Submodule.mkQ (S₁.S n) s.1 = 0
        exact (Submodule.Quotient.mk_eq_zero (S₁.S n)).2 s.2
    have hsub : S₂_sub.incl.f n (eS.toMap.f n (f₁.f n s)) = ((f₁.f n s, 0) : C₂.V n) := rfl
    rw [hsub]
    change fp.f n (e₁.toMap.f n (S₁.incl.f n s)) = ((f₁.f n s, 0) : C₂.V n)
    rw [he1s]
    exact hfp_sub n s
  · intro n x
    have heQ_eq : ∀ y : C₂.V n, eQ.toMap.f n (S₂_sub.proj.f n y) = y.2 := fun _ => rfl
    rw [heQ_eq]
    exact hfp_quot n (sp.π n x) (S₁.proj.f n x)
  · intro n s'
    have hsub : S₂_sub.incl.f n (eS.toMap.f n s') = ((s', 0) : C₂.V n) := rfl
    change e₁.invMap.f n (gp.f n (S₂_sub.incl.f n (eS.toMap.f n s'))) = (g₁.f n s').1
    rw [hsub, hgp_sub n s']
    change (g₁.f n s').1 + sp.σ n 0 = (g₁.f n s').1
    rw [map_zero, add_zero]
  · intro n y
    have heQ_eq : eQ.toMap.f n (S₂_sub.proj.f n y) = y.2 := rfl
    rw [heQ_eq]
    have hy : g.f n y = e₁.invMap.f n (gp.f n y) := rfl
    have he1_snd : ∀ z : (prodComplex S₁.toComplex S₁.quot sp.τ sp.hτ).V n,
        S₁.proj.f n (e₁.invMap.f n z) = z.2 := fun z => by
      change S₁.proj.f n z.1.1 + S₁.proj.f n (sp.σ n z.2) = z.2
      rw [sp.proj_σ]
      have h0 : S₁.proj.f n z.1.1 = 0 := (Submodule.Quotient.mk_eq_zero (S₁.S n)).2 z.1.2
      rw [h0, zero_add]
    rw [hy, he1_snd]
    exact hgp_quot n y.1 y.2

/-! ### Filtration restriction and graded comparison helpers for Part 2 -/

/-- Restrict a filtration `fil` of length `m + 1` to the subcomplex `F_m`. -/
private lemma fil_mono_le {k : Type u} [Field k] {C : ChainComplexData.{u, v} k} {m : ℕ}
    (fil : FiniteFiltration C m) {a b : Fin (m + 1)} (hab : a ≤ b) (n : ℤ) :
    (fil.F a).S n ≤ (fil.F b).S n := by
  induction b using Fin.inductionOn with
  | zero =>
    have ha : a = 0 := le_antisymm hab (Fin.zero_le a)
    subst ha
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (fil.mono b n)

/-- Restrict a filtration `fil` of length `m + 1` to the subcomplex `F_m`. -/
private def restrictFil {k : Type u} [Field k] {C : ChainComplexData.{u, v} k} {m : ℕ}
    (fil : FiniteFiltration C (m + 1)) :
    FiniteFiltration (fil.F (Fin.castSucc ⟨m, Nat.lt_succ_self m⟩)).toComplex m where
  F j :=
    { S := fun n => ((fil.F j.castSucc).S n).comap
        ((fil.F (Fin.castSucc ⟨m, Nat.lt_succ_self m⟩)).S n).subtype
      closed := fun n _ hx => (fil.F j.castSucc).closed n hx }
  bot_eq n := by
    ext x
    change x.1 ∈ (fil.F 0).S n ↔ x = 0
    rw [fil.bot_eq n, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  top_eq n := by
    ext x
    exact ⟨fun _ => trivial, fun _ => x.2⟩
  mono j n x hx := fil.mono j.castSucc n hx

private def restrictGrIso {k : Type u} [Field k] {C : ChainComplexData.{u, v} k} {m : ℕ}
    (fil : FiniteFiltration C (m + 1)) (j : Fin m) :
    ChainIso ((restrictFil fil).gr j) (fil.gr j.castSucc) := by
  have hj_idx : j.succ.castSucc = j.castSucc.succ := (Fin.castSucc_succ j).symm
  have hj_le : j.castSucc.succ ≤ Fin.castSucc ⟨m, Nat.lt_succ_self m⟩ :=
    Fin.mk_le_mk.mpr (Nat.succ_le_of_lt j.isLt)
  refine
    { toMap :=
        { f := fun n =>
            Submodule.mapQ _ _
              { toFun := fun x => ⟨x.1.1, Eq.mp (congrArg (fun t => x.1.1 ∈ (fil.F t).S n) hj_idx) x.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
              (fun _ hx => hx)
          comm := fun _ q => by
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
            rfl }
      invMap :=
        { f := fun n =>
            Submodule.mapQ _ _
              { toFun := fun x =>
                  ⟨⟨x.1, fil_mono_le fil hj_le n x.2⟩,
                    Eq.mp (congrArg (fun t => x.1 ∈ (fil.F t).S n) hj_idx.symm) x.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
              (fun _ hx => hx)
          comm := fun _ q => by
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
            rfl }
      left_inv := fun n q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl
      right_inv := fun n q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl }

private def topGrIso {k : Type u} [Field k] {C : ChainComplexData.{u, v} k} {m : ℕ}
    (fil : FiniteFiltration C (m + 1)) :
    ChainIso (fil.F (Fin.castSucc ⟨m, Nat.lt_succ_self m⟩)).quot
      (fil.gr ⟨m, Nat.lt_succ_self m⟩) where
  toMap :=
    { f := fun n =>
        Submodule.mapQ _ _
          { toFun := fun x => ⟨x, (fil.top_eq n).symm ▸ trivial⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          (fun _ hx => hx)
      comm := fun _ q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl }
  invMap :=
    { f := fun n =>
        Submodule.mapQ _ _
          ((fil.F ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).S n).subtype
          (fun _ hx => hx)
      comm := fun _ q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl }
  left_inv n q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  right_inv n q := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl

private def extendFil {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) :
    FiniteFiltration (prodComplex S₂ Q₂ τ₂ hτ₂) (m + 1) where
  F j :=
    { S := fun n =>
        { carrier := {p : (prodComplex S₂ Q₂ τ₂ hτ₂).V n |
            ∀ h : j.1 < m + 1, p.1 ∈ (filS₂.F ⟨j.1, h⟩).S n ∧ p.2 = 0}
          add_mem' := fun {a b} ha hb h =>
            ⟨(filS₂.F ⟨j.1, h⟩).S n |>.add_mem (ha h).1 (hb h).1, by
              change a.2 + b.2 = 0
              rw [(ha h).2, (hb h).2, add_zero]⟩
          zero_mem' := fun h => ⟨(filS₂.F ⟨j.1, h⟩).S n |>.zero_mem, rfl⟩
          smul_mem' := fun r {x} hx h =>
            ⟨(filS₂.F ⟨j.1, h⟩).S n |>.smul_mem r (hx h).1, by
              change r • x.2 = 0
              rw [(hx h).2, smul_zero]⟩ }
      closed := fun n x hx h => by
        rcases hx h with ⟨hx1, hx2⟩
        refine ⟨?_, ?_⟩
        · change S₂.d n x.1 + τ₂ n x.2 ∈ (filS₂.F ⟨j.1, h⟩).S (n - 1)
          rw [hx2, map_zero, add_zero]
          exact (filS₂.F ⟨j.1, h⟩).closed n hx1
        · change Q₂.d n x.2 = 0
          rw [hx2, map_zero] }
  bot_eq n := by
    have h0 : (0 : Fin (m + 2)).1 < m + 1 := Nat.zero_lt_succ m
    ext x
    change (∀ h : (0 : Fin (m + 2)).1 < m + 1, x.1 ∈ (filS₂.F ⟨0, h⟩).S n ∧ x.2 = 0) ↔ x = 0
    have hbot : (⟨0, h0⟩ : Fin (m + 1)) = 0 := rfl
    constructor
    · intro hx
      have h1 := (hx h0).1
      rw [hbot, filS₂.bot_eq n, Submodule.mem_bot] at h1
      exact Prod.ext h1 (hx h0).2
    · rintro rfl _
      exact ⟨(filS₂.F _).S n |>.zero_mem, rfl⟩
  top_eq n := by
    ext x
    exact ⟨fun _ => trivial, fun _ h => absurd h (Nat.lt_irrefl (m + 1))⟩
  mono j n x hx h :=
    ⟨filS₂.mono ⟨j.1, Nat.lt_of_succ_lt_succ h⟩ n (hx j.isLt).1, (hx j.isLt).2⟩

private lemma mem_extendFil_lt {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) {j : Fin (m + 2)} (hj : j.1 < m + 1)
    (n : ℤ) (p : (prodComplex S₂ Q₂ τ₂ hτ₂).V n) :
    p ∈ ((extendFil Q₂ τ₂ hτ₂ filS₂).F j).S n ↔ p.1 ∈ (filS₂.F ⟨j.1, hj⟩).S n ∧ p.2 = 0 :=
  ⟨fun h => h hj, fun h _ => h⟩

private lemma mem_extendFil_last {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m)
    (n : ℤ) (p : (prodComplex S₂ Q₂ τ₂ hτ₂).V n) :
    p ∈ ((extendFil Q₂ τ₂ hτ₂ filS₂).F ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).S n :=
  fun h => absurd h (Nat.lt_irrefl (m + 1))

private def extendGrCastIso {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) (j : Fin m) :
    ChainIso (filS₂.gr j) ((extendFil Q₂ τ₂ hτ₂ filS₂).gr j.castSucc) where
  toMap :=
    { f := fun n =>
        Submodule.mapQ _ _
          { toFun := fun s =>
              ⟨(s.1, 0), (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.succ_lt_succ j.isLt) n (s.1, 0)).2
                ⟨s.2, rfl⟩⟩
            map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
            map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
          (fun s hs =>
            (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.lt_succ_of_lt j.isLt) _ (s.1, 0)).2 ⟨hs, rfl⟩)
      comm := fun _ q => by
        obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ q
        refine congrArg (Submodule.mkQ _) (Subtype.ext (Prod.ext ?_ ?_))
        · change S₂.d _ s.1 + τ₂ _ 0 = S₂.d _ s.1
          rw [map_zero, add_zero]
        · change Q₂.d _ 0 = (0 : Q₂.V _)
          rw [map_zero] }
  invMap :=
    { f := fun n =>
        Submodule.mapQ _ _
          { toFun := fun p =>
              ⟨p.1.1, ((mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.succ_lt_succ j.isLt) n p.1).1 p.2).1⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          (fun p hp =>
            ((mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.lt_succ_of_lt j.isLt) _ p.1).1 hp).1)
      comm := fun _ q => by
        obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
        have hp2 : p.1.2 = 0 :=
          ((mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.succ_lt_succ j.isLt) _ p.1).1 p.2).2
        refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
        change S₂.d _ p.1.1 = S₂.d _ p.1.1 + τ₂ _ p.1.2
        rw [hp2, map_zero, add_zero] }
  left_inv n q := by
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  right_inv n q := by
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
    have hp2 : p.1.2 = 0 :=
      ((mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.succ_lt_succ j.isLt) n p.1).1 p.2).2
    refine congrArg (Submodule.mkQ _) (Subtype.ext (Prod.ext rfl hp2.symm))

private def extendLastIncl {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) (n : ℤ) :
    Q₂.V n →ₗ[k]
      ((extendFil Q₂ τ₂ hτ₂ filS₂).F (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ).toComplex.V n where
  toFun q' := ⟨(0, q'), mem_extendFil_last Q₂ τ₂ hτ₂ filS₂ n (0, q')⟩
  map_add' a b := Subtype.ext <| by
    change ((0 : S₂.V n), a + b) = ((0 : S₂.V n) + 0, a + b)
    rw [add_zero]
  map_smul' r a := Subtype.ext <| by
    change ((0 : S₂.V n), r • a) = (r • (0 : S₂.V n), r • a)
    rw [smul_zero]

private lemma proj_eq_iff {k : Type u} [Field k] {C : ChainComplexData.{u, v} k}
    (S : Subcomplex C) (n : ℤ) (x y : C.V n) :
    S.proj.f n x = S.proj.f n y ↔ x - y ∈ S.S n :=
  Submodule.Quotient.eq (p := S.S n)

private def extendGrLastIso {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) :
    ChainIso Q₂ ((extendFil Q₂ τ₂ hτ₂ filS₂).gr ⟨m, Nat.lt_succ_self m⟩) where
  toMap :=
    { f := fun n =>
        ((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).proj.f n |>.comp
          (extendLastIncl Q₂ τ₂ hτ₂ filS₂ n)
      comm := fun n q' => by
        change ((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).quot.d n
            (((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).proj.f n
              (extendLastIncl Q₂ τ₂ hτ₂ filS₂ n q')) =
          ((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).proj.f (n - 1)
            (extendLastIncl Q₂ τ₂ hτ₂ filS₂ (n - 1) (Q₂.d n q'))
        rw [((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).proj.comm]
        refine (proj_eq_iff _ (n - 1) _ _).mpr ?_
        change _ ∈ ((extendFil Q₂ τ₂ hτ₂ filS₂).F (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc).S (n - 1)
        refine (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.lt_succ_self m) (n - 1) _).2 ⟨?_, ?_⟩
        · change _ ∈ (filS₂.F ⟨m, Nat.lt_succ_self m⟩).S (n - 1)
          rw [filS₂.top_eq (n - 1)]; exact trivial
        · change Q₂.d n q' - Q₂.d n q' = 0
          exact sub_self _ }
  invMap :=
    { f := fun n =>
        Submodule.liftQ
          (((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).S n)
          { toFun := fun p => p.1.2
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          (fun p hp =>
            ((mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.lt_succ_self m) n p.1).1 hp).2)
      comm := fun _ q => by
        obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl }
  left_inv n q' := by
    dsimp only
    erw [LinearMap.comp_apply]
    exact Submodule.liftQ_apply _ _ _
  right_inv n q := by
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ q
    dsimp only
    erw [LinearMap.comp_apply, Submodule.liftQ_apply]
    dsimp only [extendLastIncl, LinearMap.coe_mk, AddHom.coe_mk]
    refine (proj_eq_iff _ n _ p).mpr ?_
    change _ ∈ ((extendFil Q₂ τ₂ hτ₂ filS₂).F (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc).S n
    refine (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.lt_succ_self m) n _).2 ⟨?_, ?_⟩
    · change _ ∈ (filS₂.F ⟨m, Nat.lt_succ_self m⟩).S n
      rw [filS₂.top_eq n]; exact trivial
    · change p.1.2 - p.1.2 = 0
      exact sub_self _

private lemma extendGrLastIso_toMap_apply {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) (n : ℤ) (q' : Q₂.V n) :
    (extendGrLastIso Q₂ τ₂ hτ₂ filS₂).toMap.f n q' =
      ((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).proj.f n
        ⟨(0, q'), mem_extendFil_last Q₂ τ₂ hτ₂ filS₂ n (0, q')⟩ :=
  rfl

private lemma extendGrLastIso_toMap_eq {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) (n : ℤ)
    (y : ((extendFil Q₂ τ₂ hτ₂ filS₂).F (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ).toComplex.V n)
    (q' : Q₂.V n) (hq' : y.1.2 = q') :
    ((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).proj.f n y =
      (extendGrLastIso Q₂ τ₂ hτ₂ filS₂).toMap.f n q' := by
  rw [extendGrLastIso_toMap_apply]
  refine (proj_eq_iff _ n y _).mpr ?_
  change _ ∈ ((extendFil Q₂ τ₂ hτ₂ filS₂).F (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc).S n
  refine (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.lt_succ_self m) n _).2 ⟨?_, ?_⟩
  · change _ ∈ (filS₂.F ⟨m, Nat.lt_succ_self m⟩).S n
    rw [filS₂.top_eq n]; exact trivial
  · change y.1.2 - q' = 0
    rw [hq', sub_self]

private lemma extendGrLastIso_invMap_apply {k : Type u} [Field k]
    {S₂ : ChainComplexData.{u, v} k} (Q₂ : ChainComplexData.{u, v} k)
    (τ₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] S₂.V (n - 1))
    (hτ₂ : ∀ (n : ℤ) (q : Q₂.V n), S₂.d (n - 1) (τ₂ n q) + τ₂ (n - 1) (Q₂.d n q) = 0)
    {m : ℕ} (filS₂ : FiniteFiltration S₂ m) (n : ℤ)
    (y : ((extendFil Q₂ τ₂ hτ₂ filS₂).F (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ).toComplex.V n) :
    (extendGrLastIso Q₂ τ₂ hτ₂ filS₂).invMap.f n
      (((extendFil Q₂ τ₂ hτ₂ filS₂).stepSub ⟨m, Nat.lt_succ_self m⟩).proj.f n y) = y.1.2 :=
  Submodule.liftQ_apply _ _ _

/-! ### Part 2 of `main` (induction on filtration length `m`) -/

private lemma part2 {k : Type u} [Field k] {m : ℕ}
    (C₁ : ChainComplexData.{u, v} k) (fil₁ : FiniteFiltration C₁ m)
    (G : Fin m → ChainComplexData.{u, v} k)
    (f_gr : ∀ j : Fin m, ChainMap (fil₁.gr j) (G j))
    (g_gr : ∀ j : Fin m, ChainMap (G j) (fil₁.gr j))
    (h_gr : ∀ (j : Fin m) (n : ℤ), (fil₁.gr j).V n →ₗ[k] (fil₁.gr j).V (n + 1))
    (k_gr : ∀ (j : Fin m) (n : ℤ), (G j).V n →ₗ[k] (G j).V (n + 1))
    (hf_gr : ∀ j : Fin m, IsChainHomotopy ((g_gr j).comp (f_gr j)) (ChainMap.id (fil₁.gr j)) (h_gr j))
    (hk_gr : ∀ j : Fin m, IsChainHomotopy ((f_gr j).comp (g_gr j)) (ChainMap.id (G j)) (k_gr j)) :
    ∃ (C₂ : ChainComplexData.{u, v} k) (fil₂ : FiniteFiltration C₂ m)
      (eGr : ∀ j : Fin m, ChainIso (G j) (fil₂.gr j))
      (f : ChainMap C₁ C₂) (g : ChainMap C₂ C₁)
      (H : ∀ n : ℤ, C₁.V n →ₗ[k] C₁.V (n + 1))
      (K : ∀ n : ℤ, C₂.V n →ₗ[k] C₂.V (n + 1)),
      IsChainHomotopy (g.comp f) (ChainMap.id C₁) H ∧
      IsChainHomotopy (f.comp g) (ChainMap.id C₂) K ∧
      (∀ (j : Fin (m + 1)) (n : ℤ) (x : C₁.V n),
        x ∈ (fil₁.F j).S n → f.f n x ∈ (fil₂.F j).S n) ∧
      (∀ (j : Fin (m + 1)) (n : ℤ) (y : C₂.V n),
        y ∈ (fil₂.F j).S n → g.f n y ∈ (fil₁.F j).S n) ∧
      (∀ (j : Fin (m + 1)) (n : ℤ) (x : C₁.V n),
        x ∈ (fil₁.F j).S n → H n x ∈ (fil₁.F j).S (n + 1)) ∧
      (∀ (j : Fin (m + 1)) (n : ℤ) (y : C₂.V n),
        y ∈ (fil₂.F j).S n → K n y ∈ (fil₂.F j).S (n + 1)) ∧
      (∀ (j : Fin m) (n : ℤ) (x : (fil₁.F j.succ).toComplex.V n)
        (hx : f.f n x.1 ∈ (fil₂.F j.succ).S n),
        (fil₂.stepSub j).proj.f n ⟨f.f n x.1, hx⟩ =
          (eGr j).toMap.f n ((f_gr j).f n ((fil₁.stepSub j).proj.f n x))) ∧
      (∀ (j : Fin m) (n : ℤ) (y : (fil₂.F j.succ).toComplex.V n)
        (hy : g.f n y.1 ∈ (fil₁.F j.succ).S n),
        (fil₁.stepSub j).proj.f n ⟨g.f n y.1, hy⟩ =
          (g_gr j).f n ((eGr j).invMap.f n ((fil₂.stepSub j).proj.f n y))) := by
  induction m generalizing C₁ with
  | zero =>
    have hzero : ∀ (n : ℤ) (x : C₁.V n), x = 0 := fun n x => by
      have h01 : (0 : Fin 1) = ⟨0, Nat.lt_succ_self 0⟩ := rfl
      have hx_top : x ∈ (fil₁.F ⟨0, Nat.lt_succ_self 0⟩).S n := by
        rw [fil₁.top_eq n]; trivial
      rw [← h01, fil₁.bot_eq n] at hx_top
      exact hx_top
    refine ⟨C₁, fil₁, fun j => j.elim0, ChainMap.id C₁, ChainMap.id C₁, fun _ => 0, fun _ => 0,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n x; simp [ChainMap.comp, ChainMap.id]
    · intro n y; simp [ChainMap.comp, ChainMap.id]
    · intro _ _ _ hx; exact hx
    · intro _ _ _ hy; exact hy
    · intro j n _ _; exact (fil₁.F j).S (n + 1) |>.zero_mem
    · intro j n _ _; exact (fil₁.F j).S (n + 1) |>.zero_mem
    · intro j; exact j.elim0
    · intro j; exact j.elim0
  | succ m ih =>
    let S₁ := fil₁.F (Fin.castSucc ⟨m, Nat.lt_succ_self m⟩)
    let filS₁ := restrictFil fil₁
    let GS : Fin m → ChainComplexData.{u, v} k := fun j => G j.castSucc
    let f_S : ∀ j : Fin m, ChainMap (filS₁.gr j) (GS j) :=
      fun j => (f_gr j.castSucc).comp (restrictGrIso fil₁ j).toMap
    let g_S : ∀ j : Fin m, ChainMap (GS j) (filS₁.gr j) :=
      fun j => (restrictGrIso fil₁ j).invMap.comp (g_gr j.castSucc)
    let h_S : ∀ (j : Fin m) (n : ℤ), (filS₁.gr j).V n →ₗ[k] (filS₁.gr j).V (n + 1) :=
      fun j n =>
        (((restrictGrIso fil₁ j).invMap.f (n + 1)).comp (h_gr j.castSucc n)).comp
          ((restrictGrIso fil₁ j).toMap.f n)
    let k_S : ∀ (j : Fin m) (n : ℤ), (GS j).V n →ₗ[k] (GS j).V (n + 1) :=
      fun j n => k_gr j.castSucc n
    have hf_S : ∀ j : Fin m, IsChainHomotopy ((g_S j).comp (f_S j)) (ChainMap.id (filS₁.gr j)) (h_S j) := by
      intro j
      have ht := transport_homotopy (ChainIso.symm (restrictGrIso fil₁ j))
        (ChainIso.symm (restrictGrIso fil₁ j)) (hf_gr j.castSucc)
      intro n q
      have h1 := ht n q
      have hc1 : (((ChainIso.symm (restrictGrIso fil₁ j)).toMap.comp
          ((g_gr j.castSucc).comp (f_gr j.castSucc))).comp
          (ChainIso.symm (restrictGrIso fil₁ j)).invMap).f n q =
          ((g_S j).comp (f_S j)).f n q := rfl
      have hc2 : (((ChainIso.symm (restrictGrIso fil₁ j)).toMap.comp
          (ChainMap.id (fil₁.gr j.castSucc))).comp
          (ChainIso.symm (restrictGrIso fil₁ j)).invMap).f n q = q := by
        simp [ChainMap.comp, ChainMap.id, ChainIso.symm, (restrictGrIso fil₁ j).left_inv]
      rwa [hc1, hc2] at h1
    have hk_S : ∀ j : Fin m, IsChainHomotopy ((f_S j).comp (g_S j)) (ChainMap.id (GS j)) (k_S j) := by
      intro j n q
      have h1 := hk_gr j.castSucc n q
      have hc : ((f_S j).comp (g_S j)).f n q = ((f_gr j.castSucc).comp (g_gr j.castSucc)).f n q := by
        simp [f_S, g_S, ChainMap.comp, (restrictGrIso fil₁ j).right_inv]
      rwa [hc]
    obtain ⟨S₂, filS₂, eGrS, f₁, g₁, h₁, k₁, hf₁, hk₁,
        hfS_mem, hgS_mem, hhS_mem, hkS_mem, hgrS_f, hgrS_g⟩ :=
      ih S₁.toComplex filS₁ GS f_S g_S h_S k_S hf_S hk_S
    -- Top quotient data `S₁.quot ≃ Q₂ := G ⟨m, _⟩`
    let Q₂ := G ⟨m, Nat.lt_succ_self m⟩
    let topIso := topGrIso fil₁
    let f₂ : ChainMap S₁.quot Q₂ := (f_gr ⟨m, Nat.lt_succ_self m⟩).comp topIso.toMap
    let g₂ : ChainMap Q₂ S₁.quot := topIso.invMap.comp (g_gr ⟨m, Nat.lt_succ_self m⟩)
    let h₂ : ∀ n : ℤ, S₁.quot.V n →ₗ[k] S₁.quot.V (n + 1) :=
      fun n => ((topIso.invMap.f (n + 1)).comp (h_gr ⟨m, Nat.lt_succ_self m⟩ n)).comp (topIso.toMap.f n)
    let k₂ : ∀ n : ℤ, Q₂.V n →ₗ[k] Q₂.V (n + 1) :=
      k_gr ⟨m, Nat.lt_succ_self m⟩
    have hf₂ : IsChainHomotopy (g₂.comp f₂) (ChainMap.id S₁.quot) h₂ := by
      have ht := transport_homotopy (ChainIso.symm topIso) (ChainIso.symm topIso)
        (hf_gr ⟨m, Nat.lt_succ_self m⟩)
      intro n q
      have h1 := ht n q
      have hc1 : (((ChainIso.symm topIso).toMap.comp ((g_gr ⟨m, Nat.lt_succ_self m⟩).comp
          (f_gr ⟨m, Nat.lt_succ_self m⟩))).comp (ChainIso.symm topIso).invMap).f n q =
          (g₂.comp f₂).f n q := rfl
      have hc2 : (((ChainIso.symm topIso).toMap.comp (ChainMap.id _)).comp
          (ChainIso.symm topIso).invMap).f n q = q := by
        simp [ChainMap.comp, ChainMap.id, ChainIso.symm, topIso.left_inv]
      rwa [hc1, hc2] at h1
    have hk₂ : IsChainHomotopy (f₂.comp g₂) (ChainMap.id Q₂) k₂ := by
      intro n q'
      have h1 := hk_gr ⟨m, Nat.lt_succ_self m⟩ n q'
      have hc : (f₂.comp g₂).f n q' =
          ((f_gr ⟨m, Nat.lt_succ_self m⟩).comp (g_gr ⟨m, Nat.lt_succ_self m⟩)).f n q' := by
        simp [f₂, g₂, ChainMap.comp, topIso.right_inv]
      rwa [hc]
    -- Split `C₁` along `S₁` and glue with `part1_on_prod`
    let sp := makeSplit C₁ S₁
    let e₁ := splitIso sp
    obtain ⟨τ₂, hτ₂, fp, gp, Hp, Kp, hHp, hKp,
        hfp_sub, hfp_quot, hgp_sub, hgp_quot, hHp_sub, hKp_sub, hHp_fst, hKp_fst⟩ :=
      part1_on_prod S₁.toComplex S₁.quot S₂ Q₂ sp.τ sp.hτ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ hf₁ hk₁ hf₂ hk₂
    let C₂ := prodComplex S₂ Q₂ τ₂ hτ₂
    let fil₂ := extendFil Q₂ τ₂ hτ₂ filS₂
    let eGr : ∀ j : Fin (m + 1), ChainIso (G j) (fil₂.gr j) := fun j =>
      if hj : j.1 < m then
        let j' : Fin m := ⟨j.1, hj⟩
        have hj_eq : j'.castSucc = j := Fin.ext rfl
        hj_eq ▸ ChainIso.trans (eGrS j') (extendGrCastIso Q₂ τ₂ hτ₂ filS₂ j')
      else
        have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
        hjm ▸ extendGrLastIso Q₂ τ₂ hτ₂ filS₂
    let f := fp.comp e₁.toMap
    let g := e₁.invMap.comp gp
    let H : ∀ n : ℤ, C₁.V n →ₗ[k] C₁.V (n + 1) :=
      fun n => ((e₁.invMap.f (n + 1)).comp (Hp n)).comp (e₁.toMap.f n)
    have hH : IsChainHomotopy (g.comp f) (ChainMap.id C₁) H := by
      have ht := transport_homotopy (ChainIso.symm e₁) (ChainIso.symm e₁) hHp
      intro n x
      have h1 := ht n x
      have hc1 : (((ChainIso.symm e₁).toMap.comp (gp.comp fp)).comp
          (ChainIso.symm e₁).invMap).f n x = (g.comp f).f n x := rfl
      have hc2 : (((ChainIso.symm e₁).toMap.comp (ChainMap.id _)).comp
          (ChainIso.symm e₁).invMap).f n x = x := by
        simp [ChainMap.comp, ChainMap.id, ChainIso.symm, e₁.left_inv]
      rwa [hc1, hc2] at h1
    have hK : IsChainHomotopy (f.comp g) (ChainMap.id C₂) Kp := by
      intro n y
      have hcomp : (f.comp g).f n y = (fp.comp gp).f n y := by
        simp only [f, g, ChainMap.comp, LinearMap.coe_comp, Function.comp_apply]
        rw [e₁.right_inv]
      rw [hcomp]
      exact hKp n y
    -- Helper: `e₁` on `x ∈ S₁.S n`
    have he1_sub : ∀ (n : ℤ) (x : C₁.V n) (hx : x ∈ S₁.S n),
        e₁.toMap.f n x = (⟨x, hx⟩, 0) := fun n x hx => by
      apply Prod.ext
      · exact sp.π_incl n ⟨x, hx⟩
      · change Submodule.mkQ (S₁.S n) x = 0
        exact (Submodule.Quotient.mk_eq_zero (S₁.S n)).2 hx
    have he1_inv_sub : ∀ (n : ℤ) (s : S₁.toComplex.V n),
        e₁.invMap.f n (s, 0) = s.1 := fun n s => by
      change s.1 + sp.σ n 0 = s.1
      rw [map_zero, add_zero]
    refine ⟨C₂, fil₂, eGr, f, g, H, Kp, hH, hK, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `f` preserves filtration
      intro j n x hx
      by_cases hj : j.1 < m + 1
      · have hxS1 : x ∈ S₁.S n :=
          fil_mono_le fil₁ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hj)) n hx
        have hxS : (⟨x, hxS1⟩ : S₁.toComplex.V n) ∈ (filS₁.F ⟨j.1, hj⟩).S n := hx
        have hf_eq : f.f n x = (f₁.f n ⟨x, hxS1⟩, 0) := by
          change fp.f n (e₁.toMap.f n x) = (f₁.f n ⟨x, hxS1⟩, 0)
          rw [he1_sub n x hxS1, hfp_sub n ⟨x, hxS1⟩]
        refine (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ hj n (f.f n x)).2 ?_
        rw [hf_eq]
        exact ⟨hfS_mem ⟨j.1, hj⟩ n ⟨x, hxS1⟩ hxS, rfl⟩
      · have hjm : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
        subst hjm
        exact mem_extendFil_last Q₂ τ₂ hτ₂ filS₂ n (f.f n x)
    · -- `g` preserves filtration
      intro j n y hy
      by_cases hj : j.1 < m + 1
      · obtain ⟨hy1, hy2⟩ := (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ hj n y).1 hy
        have hy_eq : y = (y.1, 0) := Prod.ext rfl hy2
        have hg_eq : g.f n y = (g₁.f n y.1).1 := by
          change e₁.invMap.f n (gp.f n y) = (g₁.f n y.1).1
          rw [hy_eq, hgp_sub n y.1, he1_inv_sub]
        rw [hg_eq]
        exact hgS_mem ⟨j.1, hj⟩ n y.1 hy1
      · have hjm : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
        subst hjm
        rw [fil₁.top_eq n]; trivial
    · -- `H` preserves filtration
      intro j n x hx
      by_cases hj : j.1 < m + 1
      · have hxS1 : x ∈ S₁.S n :=
          fil_mono_le fil₁ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hj)) n hx
        have hxS : (⟨x, hxS1⟩ : S₁.toComplex.V n) ∈ (filS₁.F ⟨j.1, hj⟩).S n := hx
        have hH_eq : H n x = (h₁ n ⟨x, hxS1⟩).1 := by
          change e₁.invMap.f (n + 1) (Hp n (e₁.toMap.f n x)) = (h₁ n ⟨x, hxS1⟩).1
          rw [he1_sub n x hxS1]
          have hp2 := hHp_sub n ⟨x, hxS1⟩
          have hp1 := hHp_fst n ⟨x, hxS1⟩
          have hpair : Hp n (⟨x, hxS1⟩, 0) = (h₁ n ⟨x, hxS1⟩, 0) := Prod.ext hp1 hp2
          rw [hpair, he1_inv_sub]
        rw [hH_eq]
        exact hhS_mem ⟨j.1, hj⟩ n ⟨x, hxS1⟩ hxS
      · have hjm : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
        subst hjm
        rw [fil₁.top_eq (n + 1)]; trivial
    · -- `K` preserves filtration
      intro j n y hy
      by_cases hj : j.1 < m + 1
      · obtain ⟨hy1, hy2⟩ := (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ hj n y).1 hy
        have hy_eq : y = (y.1, 0) := Prod.ext rfl hy2
        have hkp2 := hKp_sub n y.1
        have hkp1 := hKp_fst n y.1
        have hkmem : f₁.f (n + 1) (-g₁.f (n + 1) (k₁ n y.1) + h₁ n (g₁.f n y.1)) + k₁ n y.1 ∈
            (filS₂.F ⟨j.1, hj⟩).S (n + 1) := by
          have hk1m := hkS_mem ⟨j.1, hj⟩ n y.1 hy1
          have hg1k := hgS_mem ⟨j.1, hj⟩ (n + 1) (k₁ n y.1) hk1m
          have hgs := hgS_mem ⟨j.1, hj⟩ n y.1 hy1
          have hhgs := hhS_mem ⟨j.1, hj⟩ n (g₁.f n y.1) hgs
          have hcomb : -g₁.f (n + 1) (k₁ n y.1) + h₁ n (g₁.f n y.1) ∈
              (filS₁.F ⟨j.1, hj⟩).S (n + 1) :=
            Submodule.add_mem _ (Submodule.neg_mem _ hg1k) hhgs
          have hfcomb := hfS_mem ⟨j.1, hj⟩ (n + 1) _ hcomb
          exact Submodule.add_mem _ hfcomb hk1m
        refine (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ hj (n + 1) (Kp n y)).2 ?_
        rw [hy_eq, hkp1, hkp2]
        exact ⟨hkmem, rfl⟩
      · have hjm : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
        subst hjm
        exact mem_extendFil_last Q₂ τ₂ hτ₂ filS₂ (n + 1) (Kp n y)
    · -- `f` induces `f_gr` on `gr j`
      intro j n x hx
      by_cases hj : j.1 < m
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.castSucc := ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        have hxS1 : x.1 ∈ S₁.S n :=
          fil_mono_le fil₁ (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hj)) n x.2
        have hf_eq : f.f n x.1 = (f₁.f n ⟨x.1, hxS1⟩, 0) := by
          change fp.f n (e₁.toMap.f n x.1) = (f₁.f n ⟨x.1, hxS1⟩, 0)
          rw [he1_sub n x.1 hxS1, hfp_sub n ⟨x.1, hxS1⟩]
        have hxS_mem : f₁.f n ⟨x.1, hxS1⟩ ∈ (filS₂.F j'.succ).S n := by
          have hx' := (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.succ_lt_succ hj) n (f.f n x.1)).1 hx
          rw [hf_eq] at hx'
          exact hx'.1
        have hstepS := hgrS_f j' n ⟨⟨x.1, hxS1⟩, x.2⟩ hxS_mem
        have heGr_eq : eGr j'.castSucc =
            ChainIso.trans (eGrS j') (extendGrCastIso Q₂ τ₂ hτ₂ filS₂ j') := dif_pos hj
        rw [heGr_eq]
        change (fil₂.stepSub j'.castSucc).proj.f n ⟨f.f n x.1, hx⟩ =
          (extendGrCastIso Q₂ τ₂ hτ₂ filS₂ j').toMap.f n
            ((eGrS j').toMap.f n ((f_S j').f n ((filS₁.stepSub j').proj.f n ⟨⟨x.1, hxS1⟩, x.2⟩)))
        have hleft_gr : (fil₂.stepSub j'.castSucc).proj.f n ⟨f.f n x.1, hx⟩ =
            (extendGrCastIso Q₂ τ₂ hτ₂ filS₂ j').toMap.f n
              ((filS₂.stepSub j').proj.f n ⟨f₁.f n ⟨x.1, hxS1⟩, hxS_mem⟩) :=
          congrArg (Submodule.mkQ _) (Subtype.ext hf_eq)
        rw [hleft_gr, hstepS]
      · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
        subst hjm
        have heGr_eq : eGr ⟨m, Nat.lt_succ_self m⟩ =
            extendGrLastIso Q₂ τ₂ hτ₂ filS₂ := by
          have hnot : ¬ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).1 < m := Nat.lt_irrefl m
          exact dif_neg hnot
        rw [heGr_eq]
        refine extendGrLastIso_toMap_eq Q₂ τ₂ hτ₂ filS₂ n ⟨f.f n x.1, hx⟩ _ ?_
        exact hfp_quot n (sp.π n x.1) (S₁.proj.f n x.1)
    · -- `g` induces `g_gr` on `gr j`
      intro j n y hy
      by_cases hj : j.1 < m
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = j'.castSucc := ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        obtain ⟨hyS2, hy2⟩ :=
          (mem_extendFil_lt Q₂ τ₂ hτ₂ filS₂ (Nat.succ_lt_succ hj) n y.1).1 y.2
        have hy_eq : y.1 = (y.1.1, 0) := Prod.ext rfl hy2
        have hg_eq : g.f n y.1 = (g₁.f n y.1.1).1 := by
          change e₁.invMap.f n (gp.f n y.1) = (g₁.f n y.1.1).1
          rw [hy_eq, hgp_sub n y.1.1, he1_inv_sub]
        have hyS1 : g₁.f n y.1.1 ∈ (filS₁.F j'.succ).S n := by
          have hz : (fil₁.F j'.castSucc.succ).S n = (fil₁.F j'.succ.castSucc).S n :=
            congrArg (fun t => (fil₁.F t).S n) (Fin.castSucc_succ j')
          have hy' : g.f n y.1 ∈ (fil₁.F j'.succ.castSucc).S n :=
            Eq.mp (congrArg (g.f n y.1 ∈ ·) hz) hy
          change (g₁.f n y.1.1).1 ∈ (fil₁.F j'.succ.castSucc).S n
          exact Eq.mp (congrArg (· ∈ (fil₁.F j'.succ.castSucc).S n) hg_eq) hy'
        have hstepS := hgrS_g j' n ⟨y.1.1, hyS2⟩ hyS1
        have heGr_eq : eGr j'.castSucc =
            ChainIso.trans (eGrS j') (extendGrCastIso Q₂ τ₂ hτ₂ filS₂ j') := dif_pos hj
        rw [heGr_eq]
        change (fil₁.stepSub j'.castSucc).proj.f n ⟨g.f n y.1, hy⟩ =
          (g_gr j'.castSucc).f n ((eGrS j').invMap.f n
            ((extendGrCastIso Q₂ τ₂ hτ₂ filS₂ j').invMap.f n ((fil₂.stepSub j'.castSucc).proj.f n y)))
        have hinv_eq : (extendGrCastIso Q₂ τ₂ hτ₂ filS₂ j').invMap.f n ((fil₂.stepSub j'.castSucc).proj.f n y) =
            (filS₂.stepSub j').proj.f n ⟨y.1.1, hyS2⟩ := rfl
        rw [hinv_eq]
        have hleft_gr : (fil₁.stepSub j'.castSucc).proj.f n ⟨g.f n y.1, hy⟩ =
            (restrictGrIso fil₁ j').toMap.f n ((filS₁.stepSub j').proj.f n ⟨g₁.f n y.1.1, hyS1⟩) :=
          congrArg (Submodule.mkQ _) (Subtype.ext hg_eq)
        rw [hleft_gr, hstepS]
        change (restrictGrIso fil₁ j').toMap.f n ((restrictGrIso fil₁ j').invMap.f n _) = _
        rw [(restrictGrIso fil₁ j').right_inv]
      · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj))
        subst hjm
        have heGr_eq : eGr ⟨m, Nat.lt_succ_self m⟩ =
            extendGrLastIso Q₂ τ₂ hτ₂ filS₂ := by
          have hnot : ¬ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).1 < m := Nat.lt_irrefl m
          exact dif_neg hnot
        rw [heGr_eq]
        have hsnd : (extendGrLastIso Q₂ τ₂ hτ₂ filS₂).invMap.f n
            ((fil₂.stepSub ⟨m, Nat.lt_succ_self m⟩).proj.f n y) = y.1.2 :=
          extendGrLastIso_invMap_apply Q₂ τ₂ hτ₂ filS₂ n y
        rw [hsnd]
        have hproj : S₁.proj.f n (g.f n y.1) = g₂.f n y.1.2 := by
          change S₁.proj.f n (e₁.invMap.f n (gp.f n y.1)) = g₂.f n y.1.2
          have he1_snd : ∀ z : (prodComplex S₁.toComplex S₁.quot sp.τ sp.hτ).V n,
              S₁.proj.f n (e₁.invMap.f n z) = z.2 := fun z => by
            change S₁.proj.f n z.1.1 + S₁.proj.f n (sp.σ n z.2) = z.2
            rw [sp.proj_σ]
            have h0 : S₁.proj.f n z.1.1 = 0 := (Submodule.Quotient.mk_eq_zero (S₁.S n)).2 z.1.2
            rw [h0, zero_add]
          rw [he1_snd]
          exact hgp_quot n y.1.1 y.1.2
        change (topIso.toMap.f n) (S₁.proj.f n (g.f n y.1)) =
          (g_gr ⟨m, Nat.lt_succ_self m⟩).f n y.1.2
        rw [hproj]
        exact topIso.right_inv n _

end

end OMA.P_mo_456246

theorem OMA.solution : type_of% @OMA.S_mo_456246.main :=
  ⟨fun C₁ S₁ S₂ Q₂ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ hf₁ hk₁ hf₂ hk₂ =>
      OMA.P_mo_456246.part1 C₁ S₁ S₂ Q₂ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ hf₁ hk₁ hf₂ hk₂,
    fun C₁ fil₁ G f_gr g_gr h_gr k_gr hf_gr hk_gr =>
      OMA.P_mo_456246.part2 C₁ fil₁ G f_gr g_gr h_gr k_gr hf_gr hk_gr⟩

