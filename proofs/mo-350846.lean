import OMAStatements.S_mo_350846

/-!
SashaP's MathOverflow comment of 2020-01-21 suggests the local divisibility
obstruction. The Lean formalization is this submission's own. Here I glue two
affine lines by the Laurent substitution T ↦ T + ε/T. A coefficient map on
global sections detects the missing relation on the product.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace OMA.Mo350846
open TrivSqZeroExt
abbrev R := DualNumber ℂ
abbrev P := Polynomial R
abbrev L := LaurentPolynomial R
abbrev e : R := DualNumber.eps
abbrev C := LaurentPolynomial.C (R := R)
abbrev T := LaurentPolynomial.T (R := R)

private lemma t_mul (i j : ℤ) : T i * T j = T (i+j) := (LaurentPolynomial.T_add ..).symm

private lemma t_cancel : T (-1) * T 1 = 1 := by rw [t_mul]; norm_num [T]

private def unitT (a : R) (ha : a*a=0) : Lˣ where
  val := T 1 + C a * T (-1)
  inv := T (-1) - C a * T (-3)
  val_inv := by
    have hh : C a * C a = 0 := by rw [← map_mul, ha, map_zero]
    have h₁ : T 1 * T (-3) = T (-1) * T (-1) := by rw [t_mul, t_mul]; norm_num
    linear_combination (norm := ring_nf) t_cancel + (C a) * (-h₁) - (T (-1)*T (-3))*hh
  inv_val := by
    have hh : C a * C a = 0 := by rw [← map_mul, ha, map_zero]
    have h₁ : T 1 * T (-3) = T (-1) * T (-1) := by rw [t_mul, t_mul]; norm_num
    linear_combination (norm := ring_nf) t_cancel + (C a) * (-h₁) - (T (-1)*T (-3))*hh

private def twist (a : R) (ha : a*a=0) : L →+* L :=
  LaurentPolynomial.eval₂ (R := R) (S := L) C (unitT a ha)

private lemma twist_C (a : R) (ha) (r : R) : twist a ha (C r) = C r := by
  simp [twist, C]

private lemma twist_T (a : R) (ha) : twist a ha (T 1) = T 1 + C a * T (-1) := by
  simp [twist, LaurentPolynomial.eval₂_T, unitT]

private lemma twist_invT (a : R) (ha) : twist a ha (T (-1)) = T (-1) - C a * T (-3) := by
  simp [twist, LaurentPolynomial.eval₂_T, unitT]

private lemma twist_comp (a : R) (ha : a*a=0) :
    (twist (-a) (by simpa)).comp (twist a ha) = RingHom.id L := by
  apply IsLocalization.ringHom_ext (S := L) (P := L) (Submonoid.powers (Polynomial.X : P))
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, RingHom.id_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    exact (congrArg (twist (-a) _) (twist_C a ha r)).trans (twist_C (-a) _ r)
  · simp only [RingHom.comp_apply, RingHom.id_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    have hh : C a * C a = 0 := by rw [← map_mul, ha, map_zero]
    rw [twist_T, map_add, map_mul, twist_C, twist_T, twist_invT, map_neg]
    linear_combination (norm := ring_nf) T (-3) * hh

private def twistEquiv : L ≃+* L :=
  RingEquiv.ofRingHom (twist e DualNumber.eps_mul_eps)
    (twist (-e) (by simp)) (by simpa using twist_comp (-e) (by simp)) (twist_comp e _)

private def first : R →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

private lemma first_surj : Function.Surjective first := fun a => ⟨.inl a, rfl⟩

private lemma first_ker : RingHom.ker first = IsLocalRing.maximalIdeal R := by
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps]
  ext x
  exact DualNumber.fst_eq_zero_iff_eps_dvd.trans Ideal.mem_span_singleton.symm

private def residueEquiv : IsLocalRing.ResidueField R ≃+* ℂ :=
  (Ideal.quotEquivOfEq first_ker.symm).trans (RingHom.quotientKerEquivOfSurjective first_surj)

private instance : IsArtinianRing R := by
  let q := ((TrivSqZeroExt.inlAlgHom ℂ ℂ ℂ).toLinearMap).coprod (TrivSqZeroExt.inrHom ℂ ℂ)
  have : Module.Finite ℂ R := Module.Finite.of_surjective q fun x => ⟨(x.fst,x.snd), x.inl_fst_add_inr_snd_eq⟩
  exact IsArtinianRing.of_finite ℂ R

private instance : IsAlgClosed (IsLocalRing.ResidueField R) :=
  IsAlgClosed.of_ringEquiv ℂ _ residueEquiv.symm

private lemma evalT (p : P) : Polynomial.aeval (T 1) p = Polynomial.toLaurent p := by
  have h : Polynomial.aeval (R := R) (T 1) = Polynomial.toLaurentAlg := by
    apply Polynomial.algHom_ext
    simp [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
  exact DFunLike.congr_fun h p

private lemma compatible_coeff {p q : P}
    (h : Polynomial.toLaurent p = twist e DualNumber.eps_mul_eps (Polynomial.toLaurent q)) :
    (q.coeff 1).fst = 0 := by
  have hz : (C e * T (-1)) ^ 2 = 0 := by
    have H : C e * C e = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    linear_combination (norm := ring_nf) (T (-1) ^ 2) * H
  have he : twist e DualNumber.eps_mul_eps (Polynomial.toLaurent q) =
      Polynomial.aeval (T 1 + C e * T (-1)) q := by
    rw [twist, LaurentPolynomial.eval₂_toLaurent]
    rfl
  rw [he, Polynomial.aeval_add_of_sq_eq_zero (R := R) (S := L) q (T 1) (C e * T (-1)) hz, evalT, evalT] at h
  have hp : p * Polynomial.X = q * Polynomial.X + q.derivative * Polynomial.C e := by
    apply Polynomial.toLaurent_injective
    simp only [map_mul, map_add, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    rw [h]
    linear_combination (norm := ring_nf) (Polynomial.toLaurent q.derivative * C e) * t_cancel
  have hc := congrArg (fun z : P => (z.coeff 0).snd) hp
  simpa [Polynomial.coeff_derivative, DualNumber.snd_mul] using hc.symm

private def B : Subring P where
  carrier := {p | (p.coeff 1).fst = 0}
  zero_mem' := by simp
  one_mem' := by simp [Polynomial.coeff_one]
  add_mem' {a b} ha hb := by
    change ((a+b).coeff 1).fst = 0
    simp only [Polynomial.coeff_add, fst_add, show (a.coeff 1).fst=0 from ha,
      show (b.coeff 1).fst=0 from hb, add_zero]
  neg_mem' {a} ha := by
    change ((-a).coeff 1).fst = 0
    simp [show (a.coeff 1).fst=0 from ha]
  mul_mem' {a b} ha hb := by
    change ((a*b).coeff 1).fst = 0
    simp [Polynomial.mul_coeff_one, show (a.coeff 1).fst=0 from ha, show (b.coeff 1).fst=0 from hb]

private def detector : B →+* R where
  toFun p := ⟨(p.val.coeff 0).fst, (p.val.coeff 1).snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [Polynomial.coeff_one]
  map_add' p q := by ext <;> simp <;> rfl
  map_mul' p q := by
    have hp : (p.val.coeff 1).fst = 0 := p.property
    have hq : (q.val.coeff 1).fst = 0 := q.property
    ext <;> simp [Polynomial.mul_coeff_one, hp, hq] <;> rfl

private def other : R →+* DualNumber R :=
  (DualNumber.lift (R := ℂ) (A := ℂ) (B := DualNumber R)
    ⟨(Algebra.ofId _ _, DualNumber.eps), DualNumber.eps_mul_eps, fun _ => DualNumber.commute_eps_left _⟩).toRingHom

private abbrev line := Spec (CommRingCat.of P)
private abbrev punct := Spec (CommRingCat.of L)
private abbrev base := Spec (CommRingCat.of R)
private abbrev incl : P →+* L := Polynomial.toLaurent
private def inc (b : Bool) : P →+* L :=
  if b then twistEquiv.toRingHom.comp incl else incl

private abbrev j (b : Bool) : punct ⟶ line := Spec.map (CommRingCat.ofHom (inc b))

private instance jOpen (b : Bool) : IsOpenImmersion (j b) := by
  have h := IsOpenImmersion.of_isLocalization (R := P) (S := L) (Polynomial.X : P)
  cases b
  · exact h
  · let k : CommRingCat.of P ⟶ CommRingCat.of L := CommRingCat.ofHom (R := P) (S := L) (algebraMap P L)
    let g : CommRingCat.of L ⟶ CommRingCat.of L := (RingEquiv.toCommRingCatIso (R := L) (S := L) twistEquiv).hom
    have he : j true = Spec.map g ≫ Spec.map k := Spec.map_comp k g
    rw [he]
    exact IsOpenImmersion.comp (Spec.map g) (Spec.map k)

private abbrev D := WidePushoutShape.wideSpan punct (fun _ : Bool => line) j

private instance {a b : WidePushoutShape Bool} (f : a ⟶ b) : IsOpenImmersion (D.map f) := by
  change WidePushoutShape.Hom a b at f
  cases f with
  | id a => exact inferInstanceAs (IsOpenImmersion (𝟙 (D.obj a)))
  | init b => exact jOpen b

private abbrev X := colimit D
private abbrev i (b : Bool) : line ⟶ X := colimit.ι D (some b)
private abbrev i₀ : punct ⟶ X := colimit.ι D none
private lemma ji (b : Bool) : j b ≫ i b = i₀ := colimit.w D (WidePushoutShape.Hom.init b)

private abbrev charts : X.OpenCover where
  I₀ := Bool
  X _ := line
  f := i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun b => inferInstanceAs (IsOpenImmersion (colimit.ι D (some b)))⟩
    intro x
    obtain ⟨a, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective D x
    cases a with
    | none => exact ⟨false, j false y, (congrArg (fun k : punct ⟶ X => k y) (ji false)).trans hy⟩
    | some b => exact ⟨b,y,hy⟩

private abbrev structMap : line ⟶ base := Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* P))
private abbrev struct₀ : punct ⟶ base := Spec.map (CommRingCat.ofHom C)

private lemma overBase (b : Bool) : j b ≫ structMap = struct₀ := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  cases b
  · exact Polynomial.toLaurent_C r
  · exact (congrArg _ (Polynomial.toLaurent_C r)).trans (twist_C e _ r)

private def f : X ⟶ base := colimit.desc D (WidePushoutShape.mkCocone struct₀ (fun _ => structMap) overBase)

private lemma chart_f (b : Bool) : i b ≫ f = structMap := colimit.ι_desc _ _

private instance : Smooth f := by
  have lh : IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Smooth.{0}) (f := f) charts).mpr
  intro b
  change Bool at b
  change Smooth (i b ≫ f)
  rw [chart_f]
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have hs : Algebra.Smooth R (Polynomial R) := {}
  exact (RingHom.smooth_algebraMap).mpr hs

private instance : CompactSpace X := by
  constructor
  rw [← charts.iUnion_range]
  change IsCompact (⋃ b : Bool, Set.range (i b))
  exact isCompact_iUnion fun b : Bool => isCompact_range (i b).continuous

private lemma chart_nil : nilradical P = RingHom.ker (Polynomial.mapRingHom first) := by
  ext p
  rw [mem_nilradical, Polynomial.isNilpotent_iff, RingHom.mem_ker]
  change (∀ n, IsNilpotent (p.coeff n)) ↔ Polynomial.map first p = 0
  simp_rw [TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst, isNilpotent_iff_eq_zero]
  exact ⟨fun h => Polynomial.ext fun n => by simpa [first] using h n,
    fun h n => by simpa [first] using congrArg (fun z : Polynomial ℂ => z.coeff n) h⟩

private instance : ConnectedSpace line := by
  have : IrreducibleSpace (PrimeSpectrum P) := by
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, chart_nil]
    exact RingHom.ker_isPrime _
  exact inferInstanceAs (ConnectedSpace (PrimeSpectrum P))

private instance : ConnectedSpace X := by
  let p : punct := Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum L)))
  have hmem (b : Bool) : i₀ p ∈ Set.range (i b) :=
    ⟨j b p, congrArg (fun k : punct ⟶ X => k p) (ji b)⟩
  have h : _root_.IsPreconnected (Set.univ : Set X) := by
    rw [← charts.iUnion_range]
    change _root_.IsPreconnected (⋃ b : Bool, Set.range (i b))
    exact isPreconnected_iUnion ⟨i₀ p, Set.mem_iInter.mpr hmem⟩ fun b : Bool =>
      isPreconnected_range (i b).continuous
  exact { isPreconnected_univ := h, toNonempty := ⟨i₀ p⟩ }

private abbrev A := Γ(X, ⊤)
private abbrev res {Z : Scheme} {S : CommRingCat} (g : Spec S ⟶ Z) :
    Γ(Z, ⊤) ⟶ S := g.appTop ≫ (Scheme.ΓSpecIso S).hom

private lemma res_comp {Z : Scheme} {S S' : CommRingCat} (g : Spec S ⟶ Z) (k : S ⟶ S') :
    res (Spec.map k ≫ g) = res g ≫ k := by
  unfold res
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]

private abbrev readChart (b : Bool) : A ⟶ CommRingCat.of P := res (i b)
private lemma agree (a : A) : incl (readChart false a) =
    twist e DualNumber.eps_mul_eps (incl (readChart true a)) := by
  have hw : j false ≫ i false = j true ≫ i true := (ji false).trans (ji true).symm
  have hr := congrArg (fun k : punct ⟶ X => res k) hw
  rw [res_comp, res_comp] at hr
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) a

private def detectGlobal : A ⟶ CommRingCat.of R :=
  CommRingCat.ofHom (detector.comp ((readChart true).hom.codRestrict B
    fun a => compatible_coeff (agree a)))

private abbrev polyU : P := Polynomial.C e * Polynomial.X
private abbrev scalar (r : R) : Γ(base, ⊤) := (Scheme.ΓSpecIso _).inv r
private abbrev coord (p : P) : Γ(line, ⊤) := (Scheme.ΓSpecIso _).inv p
private abbrev psi : P →+* P := (Polynomial.aeval polyU).toRingHom
private abbrev phi : line ⟶ line := Spec.map (CommRingCat.ofHom psi)

private lemma psi_agree : (inc false).comp psi = (inc true).comp psi := by
  apply Polynomial.ringHom_ext
  · intro r
    change incl (Polynomial.aeval polyU (Polynomial.C r)) =
      twist e _ (incl (Polynomial.aeval polyU (Polynomial.C r)))
    rw [Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.toLaurent_C, twist_C]
  · change incl (Polynomial.aeval polyU Polynomial.X) =
      twist e _ (incl (Polynomial.aeval polyU Polynomial.X))
    rw [Polynomial.aeval_X]
    simp only [polyU, incl, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, twist_C, twist_T]
    have hh : C e * C e = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    linear_combination (norm := ring_nf) -(T (-1))*hh

private lemma jphi (b : Bool) : j b ≫ phi = j false ≫ phi := by
  cases b
  · rfl
  · simp only [j, phi, ← Spec.map_comp, ← CommRingCat.ofHom_comp, psi_agree]

private def globalMap : X ⟶ line :=
  colimit.desc D (WidePushoutShape.mkCocone (j false ≫ phi) (fun _ => phi) jphi)

private lemma chart_globalMap (b : Bool) : i b ≫ globalMap = phi := colimit.ι_desc _ _
private abbrev u : A := globalMap.appTop (coord Polynomial.X)

private lemma read_pull {Z : Scheme} {S S' : CommRingCat} (g : Spec S ⟶ Z)
    (v : Z ⟶ Spec S') (k : S' ⟶ S) (hk : g ≫ v = Spec.map k) (r : S') :
    res g (v.appTop ((Scheme.ΓSpecIso _).inv r)) = k r := by
  have he : (Scheme.ΓSpecIso S').inv ≫ v.appTop ≫ res g = k := by
    rw [res, ← Category.assoc v.appTop, ← Scheme.Hom.comp_appTop, hk,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) r

private lemma read_u (b : Bool) : readChart b u = polyU := by
  have h := read_pull (i b) globalMap (CommRingCat.ofHom psi) (chart_globalMap b) Polynomial.X
  exact h.trans (Polynomial.aeval_X _)

private lemma read_base (b : Bool) (r : R) : readChart b (f.appTop (scalar r)) = Polynomial.C r :=
  read_pull (i b) f (CommRingCat.ofHom Polynomial.C) (chart_f b) r

private lemma detect_u : detectGlobal u = e := by
  change (⟨((readChart true u).coeff 0).fst, ((readChart true u).coeff 1).snd⟩ : R) = e
  rw [read_u]
  ext <;> simp [polyU] <;> rfl

private lemma detect_base (r : R) : detectGlobal (f.appTop (scalar r)) = inl r.fst := by
  change (⟨((readChart true (f.appTop (scalar r))).coeff 0).fst,
    ((readChart true (f.appTop (scalar r))).coeff 1).snd⟩ : R) = inl r.fst
  rw [read_base]
  ext <;> simp [Polynomial.coeff_C] <;> rfl

private abbrev epsSec := scalar e

private lemma pull_sec {Z Z' Z'' : Scheme} (s : Z ⟶ Z') (t : Z' ⟶ Z'') (a : Γ(Z'',⊤)) :
    (s ≫ t).appTop a = s.appTop (t.appTop a) := by rw [Scheme.Hom.comp_appTop]; rfl

private lemma chart_factor (b : Bool) :
    (i b).appTop u = (i b).appTop (f.appTop epsSec) * coord Polynomial.X := by
  apply (Scheme.ΓSpecIso (CommRingCat.of P)).commRingCatIsoToRingEquiv.injective
  change readChart b u = (Scheme.ΓSpecIso (CommRingCat.of P)).hom (_ * _)
  rw [map_mul]
  change readChart b u = readChart b (f.appTop epsSec) * (Scheme.ΓSpecIso _).hom (coord Polynomial.X)
  rw [read_u, read_base]
  simp [coord, polyU]

private lemma epsilon_u : f.appTop epsSec * u = 0 := by
  apply Scheme.zero_of_zero_cover _ charts
  intro b
  change Bool at b
  change (i b).appTop (f.appTop epsSec * u) = 0
  rw [map_mul, chart_factor]
  have h : epsSec * epsSec = 0 := by
    change (Scheme.ΓSpecIso (CommRingCat.of R)).inv e * (Scheme.ΓSpecIso (CommRingCat.of R)).inv e = 0
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  rw [← mul_assoc, ← map_mul, ← map_mul, h, map_zero, map_zero, zero_mul]

private lemma product_zero {Z : Scheme} (p q : Z ⟶ X) (hpq : p ≫ f = q ≫ f) :
    p.appTop u * q.appTop u = 0 := by
  apply Scheme.zero_of_zero_cover _ (charts.pullback₁ p)
  intro b
  change Bool at b
  let s := (charts.pullback₁ p).f b
  let t : (charts.pullback₁ p).X b ⟶ line := charts.pullbackHom p b
  have ht : t ≫ i b = s ≫ p := charts.pullbackHom_map p b
  have h₁ : s.appTop (p.appTop u) =
      s.appTop (q.appTop (f.appTop epsSec)) * t.appTop (coord Polynomial.X) := by
    rw [← pull_sec s p u, ← ht, pull_sec, chart_factor, map_mul, ← pull_sec t (i b), ht,
      ← pull_sec (s ≫ p) f, Category.assoc, hpq, pull_sec, pull_sec]
  change s.appTop (p.appTop u * q.appTop u) = 0
  rw [map_mul, h₁, mul_right_comm, ← map_mul, ← map_mul, epsilon_u, map_zero, map_zero, zero_mul]

private abbrev target := CommRingCat.of (DualNumber R)
private abbrev leftMap : A ⟶ target := detectGlobal ≫ CommRingCat.ofHom (inlHom R R)
private abbrev rightMap : A ⟶ target := detectGlobal ≫ CommRingCat.ofHom other

private lemma map_agree : f.appTop ≫ leftMap = f.appTop ≫ rightMap := by
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R)).inv).mp
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change inl (detectGlobal (f.appTop (scalar a))) = other (detectGlobal (f.appTop (scalar a)))
  rw [detect_base]
  simp only [other, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, DualNumber.lift_apply_inl, Algebra.ofId_apply]
  rfl

private theorem failure : ¬ IsPushout f.appTop f.appTop (pullback.fst f f).appTop
    (pullback.snd f f).appTop := by
  intro H
  let d := H.desc leftMap rightMap map_agree
  have hl : d ((pullback.fst f f).appTop u) = leftMap u :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (H.inl_desc leftMap rightMap map_agree)) u
  have hr : d ((pullback.snd f f).appTop u) = rightMap u :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (H.inr_desc leftMap rightMap map_agree)) u
  have hz := congrArg (fun a => d a) (product_zero (pullback.fst f f) (pullback.snd f f) pullback.condition)
  rw [map_mul, map_zero, hl, hr] at hz
  change inl (detectGlobal u) * other (detectGlobal u) = (0 : DualNumber R) at hz
  rw [detect_u] at hz
  have ho : other e = (DualNumber.eps : DualNumber R) := DualNumber.lift_apply_eps _
  rw [ho] at hz
  have hh := congrArg (fun x : DualNumber R => x.snd.snd) hz
  simp at hh

end OMA.Mo350846

open OMA.Mo350846 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350846.main) := by
  intro h
  exact failure (h (CommRingCat.of R) X X f f)
