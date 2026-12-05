import OMAStatements.S_mo_290518

noncomputable section

namespace OMA.S_mo_290518.Counterexample

open AlgebraicGeometry CategoryTheory Limits Opposite MvPolynomial
open scoped TensorProduct

abbrev k := ZMod 2
abbrev D := DualNumber k

def residue : D →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom

def eps : D := TrivSqZeroExt.inr 1

lemma eps_ne_zero : eps ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero this

def changeLeft {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (q : B →+* C) : B ⊗[ℤ] A →+* C ⊗[ℤ] A :=
  (Algebra.TensorProduct.map q.toIntAlgHom (AlgHom.id ℤ A)).toRingHom

/-- A fixed tensor has only finitely many images as the map into the finite ring varies. -/
lemma finite_changeLeft {A B : Type} [CommRing A] [CommRing B]
    (z : B ⊗[ℤ] A) :
    (Set.range (fun q : B →+* D => changeLeft q z)).Finite := by
  have : Finite D := Finite.of_injective
    (fun d : D => (d.fst, d.snd)) (by
      intro d d' h
      exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact Set.finite_range_const
  | tmul b a =>
    change (Set.range (fun q : B →+* D => q b ⊗ₜ[ℤ] a)).Finite
    exact (Set.finite_range (fun d : D => d ⊗ₜ[ℤ] a)).subset
      (by rintro _ ⟨q, rfl⟩; exact ⟨q b, rfl⟩)
  | add z w hz hw =>
    simp only [map_add]
    exact (hz.image2 (· + ·) hw).subset
      (by rintro _ ⟨q, rfl⟩; exact ⟨_, ⟨q, rfl⟩, _, ⟨q, rfl⟩, rfl⟩)

def jet {A : Type} [CommRing A] (a : A) (n : ℕ) : D ⊗[ℤ] A :=
  eps ⊗ₜ[ℤ] (a ^ n)

lemma changeLeft_jet {A : Type} [CommRing A] (a : A) (n : ℕ) :
    changeLeft residue (jet a n) = 0 := by
  simp [changeLeft, jet, residue, eps]

def readJet {A : Type} [CommRing A] (w : A →+* Polynomial ℤ) :
    D ⊗[ℤ] A →ₐ[ℤ] Polynomial D :=
  Algebra.TensorProduct.lift
    (Polynomial.C : D →+* Polynomial D).toIntAlgHom
    (((Polynomial.mapRingHom (Int.castRingHom D)).comp w).toIntAlgHom)
    (fun a b => by
      show (Polynomial.C a) * (Polynomial.map (Int.castRingHom D) (w b)) =
        (Polynomial.map (Int.castRingHom D) (w b)) * Polynomial.C a
      exact mul_comm (G := Polynomial D) _ _)

lemma jet_injective {A : Type} [CommRing A] (w : A →+* Polynomial ℤ) (a : A)
    (hw : w a = Polynomial.X) : Function.Injective (jet a) := by
  intro n m h
  have hx (j : ℕ) : readJet w (jet a j) = Polynomial.C eps * Polynomial.X ^ j := by
    change Polynomial.C eps * Polynomial.map (Int.castRingHom D) (w (a ^ j)) = _
    simp [hw]
  have hCoeff := congrArg (fun z => (readJet w z).coeff n) h
  change (readJet w (jet a n)).coeff n = (readJet w (jet a m)).coeff n at hCoeff
  rw [hx, hx] at hCoeff
  by_contra hne
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, eps_ne_zero] at hCoeff

universe u

abbrev grading (R : Type u) [CommRing R] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

local instance graded (R : Type u) [CommRing R] (n : ℕ) : GradedAlgebra (grading R n) :=
  MvPolynomial.gradedAlgebra

def zeroIncl (R : Type u) [CommRing R] (n : ℕ) : R →+* grading R n 0 :=
  { toFun := fun r => ⟨C r, by
      exact isHomogeneous_C _ r⟩
    map_zero' := Subtype.ext (map_zero C)
    map_one' := Subtype.ext (map_one C)
    map_add' := fun a b => Subtype.ext (map_add C a b)
    map_mul' := fun a b => Subtype.ext (map_mul C a b) }


lemma zeroIncl_bijective (R : Type u) [CommRing R] (n : ℕ) :
    Function.Bijective (zeroIncl R n) := by
  constructor
  · intro a b h
    exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
  · intro x
    have h : x.val ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0 := x.property
    rw [MvPolynomial.homogeneousSubmodule_zero] at h
    obtain ⟨r, hr⟩ := h
    refine ⟨r, Subtype.ext ?_⟩
    simpa [zeroIncl, Algebra.smul_def] using hr

abbrev lineRing (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R
abbrev lineGrad (R : Type u) [CommRing R] := grading R 1
abbrev x₀ (R : Type u) [CommRing R] : lineRing R := X 0
abbrev x₁ (R : Type u) [CommRing R] : lineRing R := X 1
abbrev chart (R : Type u) [CommRing R] := HomogeneousLocalization.Away (lineGrad R) (x₀ R)

lemma hx₀ (R : Type u) [CommRing R] : x₀ R ∈ lineGrad R 1  := isHomogeneous_X _ _
lemma hx₁ (R : Type u) [CommRing R] : x₁ R ∈ lineGrad R 1  := isHomogeneous_X _ _

def chartMap (R : Type u) [CommRing R] : chart R →+* Polynomial R :=
  (IsLocalization.Away.lift (S := Localization.Away (x₀ R))
    (x₀ R)
    (show IsUnit (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X) (x₀ R)) by simp)).comp
    (algebraMap (chart R) (Localization.Away (x₀ R)))

def ratio (R : Type u) [CommRing R] : chart R :=
  HomogeneousLocalization.Away.mk (lineGrad R) (hx₀ R) 1 (x₁ R) (by simpa using hx₁ R)

lemma chartMap_ratio (R : Type u) [CommRing R] : chartMap R (ratio R) = Polynomial.X := by
  let F : Localization.Away (x₀ R) →+* Polynomial R :=
    IsLocalization.Away.lift (x₀ R) (by
      show IsUnit (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X) (x₀ R))
      simp)
  have heq : (ratio R).val * algebraMap _ (Localization.Away (x₀ R)) (x₀ R) =
      algebraMap _ (Localization.Away (x₀ R)) (x₁ R) := by
    simp [ratio, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
      pow_one]
  have h := congrArg F heq
  change F ((ratio R).val * _) = F (algebraMap _ _ (x₁ R)) at h
  rw [map_mul] at h
  change F (ratio R).val = _
  simpa [F, IsLocalization.Away.lift_eq, x₀, x₁] using h

abbrev Base : Scheme.{0} := Spec (CommRingCat.of ℤ)
abbrev source : Scheme.{0} := Spec (CommRingCat.of (chart ℤ))
abbrev model : Scheme.{0} := Proj (grading ℤ 1)
def f : source ⟶ Base := Spec.map (CommRingCat.ofHom (algebraMap ℤ (chart ℤ)))
def g : model ⟶ Base := specZIsTerminal.from _
def i : source ⟶ model := Proj.awayι _ _ (hx₀ ℤ) (by decide)

local instance finiteTypePoly : Algebra.FiniteType (grading ℤ 1 0) (lineRing ℤ) := by
  classical
  refine ⟨⟨Finset.univ.image X, ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C r => exact (Algebra.adjoin _ (Set.range X)).algebraMap_mem (zeroIncl ℤ 1 r)
  | add p q hp hq => exact (Algebra.adjoin _ (Set.range X)).add_mem hp hq
  | mul_X p j hp =>
    exact (Algebra.adjoin _ (Set.range X)).mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)

local instance degreeZeroNoetherian : IsNoetherianRing (grading ℤ 1 0) :=
  isNoetherianRing_of_ringEquiv ℤ (RingEquiv.ofBijective _ (zeroIncl_bijective ℤ 1))

local instance chartNoetherian : IsNoetherianRing (chart ℤ) := by
  have := HomogeneousLocalization.Away.finiteType _ _ (hx₀ ℤ)
  exact Algebra.FiniteType.isNoetherianRing (grading ℤ 1 0) _

lemma modelNoetherian : IsNoetherian model := by
  let m : model ⟶ Spec (CommRingCat.of (grading ℤ 1 0)) := Proj.toSpecZero (grading ℤ 1)
  have : Algebra.FiniteType (grading ℤ 1 0) (lineRing ℤ) := finiteTypePoly
  have hm : QuasiCompact m := by
    change QuasiCompact (Proj.toSpecZero (grading ℤ 1))
    infer_instance
  have hl : LocallyOfFiniteType m := by
    change LocallyOfFiniteType (Proj.toSpecZero (grading ℤ 1))
    infer_instance
  have hc : CompactSpace model :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := m) Set.univ isOpen_univ CompactSpace.isCompact_univ⟩
  have : IsLocallyNoetherian model := LocallyOfFiniteType.isLocallyNoetherian m
  exact {}

lemma f_flat : Flat f := by
  let L := Localization.Away (x₀ ℤ)
  have : IsDomain L := Localization.Away.isDomain (MvPolynomial.X_ne_zero _)
  have : IsDomain (chart ℤ) :=
    Function.Injective.isDomain (algebraMap (chart ℤ) L) (HomogeneousLocalization.val_injective _)
  have : CharZero (chart ℤ) := ⟨fun n m h =>
    Nat.cast_injective (R := Polynomial ℤ) (by simpa using congrArg (chartMap ℤ) h)⟩
  rw [f, Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  exact inferInstanceAs (Module.Flat ℤ (chart ℤ))

lemma i_open : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ (hx₀ ℤ) _))

abbrev SpecZ := Spec (CommRingCat.of ℤ)

abbrev ar (R : Type) [CommRing R] := Spec (CommRingCat.of R)
abbrev sm {R T : Type} [CommRing R] [CommRing T] (q : R →+* T) :
    ar T ⟶ ar R := Spec.map (CommRingCat.ofHom q)

abbrev arToZ (R : Type) [CommRing R] : ar R ⟶ SpecZ := sm (algebraMap ℤ R)

def overHom {X Y : Over SpecZ} : (X ⟶ Y) ≃ (X.left ⟶ Y.left) where
  toFun m := m.left
  invFun m := Over.homMk m (specZIsTerminal.hom_ext _ _)
  left_inv _ := by ext; rfl
  right_inv _ := rfl

def jetSpecIso (A B : Type) [CommRing A] [CommRing B] :
    pullback (arToZ B) (arToZ A) ≅ ar (B ⊗[ℤ] A) := pullbackSpecIso ℤ B A

def eval {A : Type} [CommRing A] {Y : Scheme.{0}} {H : Over SpecZ}
    (e : (homFunctor (arToZ A) (specZIsTerminal.from Y)).RepresentableBy H)
    (B : Type) [CommRing B] : (ar B ⟶ H.left) ≃ (ar (B ⊗[ℤ] A) ⟶ Y) :=
  (overHom (X := Over.mk (arToZ B))).symm.trans
    ((e.homEquiv (X := Over.mk (arToZ B))).trans (overHom.trans
    { toFun := fun h => (jetSpecIso A B).inv ≫ h
      invFun := fun h => (jetSpecIso A B).hom ≫ h
      left_inv := by intro h; simp
      right_inv := by intro h; simp }))

lemma sm_comp {R T U : Type} [CommRing R] [CommRing T] [CommRing U]
    (q : R →+* T) (r : T →+* U) : sm r ≫ sm q = sm (r.comp q) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

def pbMap {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (q : B →+* C) : pullback (arToZ C) (arToZ A) ⟶ pullback (arToZ B) (arToZ A) :=
  pullback.lift (pullback.fst _ _ ≫ sm q) (pullback.snd _ _) (specZIsTerminal.hom_ext _ _)

lemma sm_changeLeft {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (q : B →+* C) :
    (jetSpecIso A C).inv ≫ pbMap q = sm (changeLeft q) ≫ (jetSpecIso A B).inv := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pbMap, pullback.lift_fst, jetSpecIso,
      pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_fst, sm, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  · simp only [Category.assoc, pbMap, pullback.lift_snd, jetSpecIso,
      pullbackSpecIso_inv_snd, sm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext a
    change (1 : C) ⊗ₜ[ℤ] a = (q 1) ⊗ₜ[ℤ] a
    rw [map_one]

lemma eval_naturality {A : Type} [CommRing A] {Y : Scheme.{0}} {H : Over SpecZ}
    (e : (homFunctor (arToZ A) (specZIsTerminal.from Y)).RepresentableBy H)
    {B C : Type} [CommRing B] [CommRing C] (q : B →+* C) (b : ar B ⟶ H.left) :
    eval e C (sm q ≫ b) = sm (changeLeft q (A := A)) ≫ eval e B b := by
  let qq : Over.mk (arToZ C) ⟶ Over.mk (arToZ B) := overHom.symm (sm q)
  have he := congrArg (fun m => m.left) (e.homEquiv_comp qq (overHom.symm b))
  change (e.homEquiv (overHom.symm (sm q ≫ b))).left =
    ((Over.pullback (arToZ A)).map qq).left ≫ (e.homEquiv (overHom.symm b)).left at he
  change (jetSpecIso A C).inv ≫
      (e.homEquiv (X := Over.mk (arToZ C)) (overHom.symm (sm q ≫ b))).left =
    sm (changeLeft q (A := A)) ≫ (jetSpecIso A B).inv ≫
      (e.homEquiv (X := Over.mk (arToZ B)) (overHom.symm b)).left
  rw [he, ← Category.assoc, ← Category.assoc]
  change ((jetSpecIso A C).inv ≫ pbMap q) ≫ _ = _
  rw [sm_changeLeft]

lemma spec_surj {R T : Type} [CommRing R] [CommRing T] (q : R →+* T)
    (hq : Function.Surjective q) (hn : RingHom.ker q ≤ nilradical R) :
    Surjective (sm q) := by
  exact ⟨(PrimeSpectrum.isHomeomorph_comap q
    (fun x => ⟨1, Nat.one_pos, hq _⟩) hn).surjective⟩

lemma residue_surj : Surjective (sm residue) := by
  apply spec_surj _ TrivSqZeroExt.fst_surjective
  intro r hr
  change r.fst = 0 at hr
  exact ⟨2, by
    rw [pow_two]
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hr]⟩

lemma thickening_surj {R : Type} [CommRing R] (p : R →+* k) :
    let I := RingHom.ker p
    let B := R ⧸ I ^ 2
    let p' : B →+* k := Ideal.Quotient.lift _ p (Ideal.pow_le_self (by decide))
    Surjective (sm p') := by
  dsimp only
  apply spec_surj
  · apply Ideal.Quotient.lift_surjective_of_surjective
    intro x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨z, map_intCast p z⟩
  · intro r hr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    change p x = 0 at hr
    refine ⟨2, ?_⟩
    change (Ideal.Quotient.mk _) x ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_two, pow_two]
    exact Ideal.mul_mem_mul hr hr

lemma lift_to_thickening {R : Type} [CommRing R] (p : R →+* k) (q : R →+* D)
    (h : residue.comp q = p) :
    ∃ q' : (R ⧸ RingHom.ker p ^ 2) →+* D, q'.comp (Ideal.Quotient.mk _) = q := by
  have hh : RingHom.ker p ^ 2 ≤ RingHom.ker q := by
    rw [pow_two, Ideal.mul_le]
    intro x hx y hy
    change (q (x * y)) = 0
    rw [map_mul]
    have hx' : (q x).fst = 0 := (DFunLike.congr_fun h x).trans hx
    have hy' : (q y).fst = 0 := (DFunLike.congr_fun h y).trans hy
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx', hy']
  exact ⟨Ideal.Quotient.lift _ q hh, Ideal.Quotient.lift_comp_mk _ q hh⟩

lemma changeLeft_surj {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (q : B →+* C) (hq : Surjective (sm q)) :
    Surjective (sm (changeLeft q (A := A))) := by
  have hsquare : IsPullback (pullback.fst (arToZ C) (arToZ A)) (pbMap q)
      (sm q) (pullback.fst (arToZ B) (arToZ A)) := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback (arToZ B) (arToZ A)).flip
    · simpa only [pbMap, pullback.lift_snd,
        specZIsTerminal.hom_ext (sm q ≫ arToZ B) (arToZ C)] using
          (IsPullback.of_hasPullback (arToZ C) (arToZ A)).flip
    · exact pullback.lift_fst _ _ _
  have hmap : Surjective (pbMap q (A := A)) :=
    MorphismProperty.of_isPullback (P := @Surjective) hsquare hq
  have he := (Iso.comp_inv_eq (jetSpecIso A B)).mp (sm_changeLeft (A := A) q).symm
  rw [he]
  infer_instance

lemma lift_if_reduces {X W Y U : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
    (d : W ⟶ X) [Surjective d] (v : X ⟶ Y) (v₀ : W ⟶ U)
    (h : d ≫ v = v₀ ≫ j) : ∃ v' : X ⟶ U, v' ≫ j = v := by
  have hr : Set.range v ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := d.surjective x
    exact ⟨v₀ w, by simpa [← hw] using (congrArg (fun m : W ⟶ Y => m w) h).symm⟩
  exact ⟨IsOpenImmersion.lift j v hr, IsOpenImmersion.lift_fac j v hr⟩

def makeMap {A B : Type} [CommRing A] [CommRing B]
    (w : A →+* Polynomial ℤ) (z : B ⊗[ℤ] A) : A →+* B ⊗[ℤ] A :=
  (Polynomial.eval₂RingHom (Int.castRingHom _) z).comp w

lemma makeMap_apply {A B : Type} [CommRing A] [CommRing B]
    (w : A →+* Polynomial ℤ) (a : A) (ha : w a = Polynomial.X)
    (z : B ⊗[ℤ] A) : makeMap w z a = z := by
  simp [makeMap, ha]

lemma changeLeft_makeMap {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (w : A →+* Polynomial ℤ) (q : B →+* C) (z : B ⊗[ℤ] A) :
    (changeLeft q).comp (makeMap w z) = makeMap w (changeLeft q z) := by
  simp only [makeMap, ← RingHom.comp_assoc]
  congr 1
  apply Polynomial.ringHom_ext
  · intro n
    simp
  · simp

lemma sm_injective {A B : Type} [CommRing A] [CommRing B] :
    Function.Injective (sm (R := A) (T := B)) := by
  intro q r h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

/-- A chart with a polynomial coordinate gives infinitely many distinct infinitesimal lifts. -/
lemma nonrepresentable {A : Type} [CommRing A] {Y : Scheme.{0}}
    (j : ar A ⟶ Y) [IsOpenImmersion j]
    (w : A →+* Polynomial ℤ) (a : A) (ha : w a = Polynomial.X) :
    ¬ (homFunctor (arToZ A) (specZIsTerminal.from Y)).IsRepresentable := by
  intro h
  obtain ⟨H, ⟨e⟩⟩ := h.has_representation
  let v₀ : ar (k ⊗[ℤ] A) ⟶ ar A := sm (makeMap w 0)
  let p := (eval e k).symm (v₀ ≫ j)
  let x : ar k := default
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    H.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (p x)) isOpen_univ
  let R := Γ(H.left, U)
  let jH : ar R ⟶ H.left := hU.fromSpec
  have hj : IsOpenImmersion jH := IsAffineOpen.isOpenImmersion_fromSpec hU
  have hp_range : Set.range p ⊆ Set.range jH := by
    rintro _ ⟨y, rfl⟩
    change p y ∈ Set.range hU.fromSpec
    rw [hU.range_fromSpec, Subsingleton.elim y x]
    exact hx
  let pU := IsOpenImmersion.lift jH p hp_range
  have hpU : pU ≫ jH = p := IsOpenImmersion.lift_fac jH p hp_range
  let φ : R →+* k := (Spec.preimage pU).hom
  have hφ : sm φ = pU := Spec.map_preimage pU
  -- Every lift through the dual numbers factors through this first-order neighborhood.
  let I := RingHom.ker φ
  let B := R ⧸ I ^ 2
  let qB : R →+* B := Ideal.Quotient.mk _
  let φB : B →+* k := Ideal.Quotient.lift _ φ (Ideal.pow_le_self (by decide))
  let t : ar B ⟶ H.left := sm qB ≫ jH
  have ht : sm φB ≫ t = p := by
    change sm φB ≫ (sm qB ≫ jH) = p
    rw [← Category.assoc, sm_comp]
    change sm φ ≫ jH = p
    rw [hφ, hpU]
  have hB : Surjective (sm (changeLeft φB (A := A))) :=
    changeLeft_surj φB (thickening_surj φ)
  have hred : sm (changeLeft φB (A := A)) ≫ eval e B t = v₀ ≫ j := by
    rw [← eval_naturality, ht]
    exact (eval e k).apply_symm_apply _
  obtain ⟨v, hv⟩ := lift_if_reduces j _ _ v₀ hred
  let ω : A →+* B ⊗[ℤ] A := (Spec.preimage v).hom
  have hω : sm ω = v := Spec.map_preimage v
  -- Naturality puts every perturbation in the finite image of this one tensor.
  have hfinite := finite_changeLeft (ω a)
  have hs : Set.range (jet a) ⊆ Set.range (fun q : B →+* D => changeLeft q (ω a)) := by
    rintro _ ⟨n, rfl⟩
    let vn := sm (makeMap w (jet a n))
    let b := (eval e D).symm (vn ≫ j)
    have hbr : sm residue ≫ b = p := by
      apply (eval e k).injective
      rw [eval_naturality]
      change sm (changeLeft residue (A := A)) ≫ (eval e D) ((eval e D).symm _) =
        (eval e k) ((eval e k).symm _)
      simp only [Equiv.apply_symm_apply]
      change sm (changeLeft residue) ≫ (sm (makeMap w (jet a n)) ≫ j) = v₀ ≫ j
      rw [← Category.assoc, sm_comp, changeLeft_makeMap, changeLeft_jet]
    have hr : Surjective (sm residue) := residue_surj
    obtain ⟨bU, hbU⟩ := lift_if_reduces jH (sm residue) b pU (hbr.trans hpU.symm)
    let ψ : R →+* D := (Spec.preimage bU).hom
    have hψ : sm ψ = bU := Spec.map_preimage bU
    have hψr : residue.comp ψ = φ := by
      apply sm_injective
      rw [← sm_comp, hψ, hφ, ← cancel_mono jH, Category.assoc, hbU, hpU]
      exact hbr
    obtain ⟨q, hq⟩ := lift_to_thickening φ ψ hψr
    have hqt : sm q ≫ t = b := by
      change sm q ≫ (sm qB ≫ jH) = b
      rw [← Category.assoc, sm_comp, hq, hψ, hbU]
    have heq : sm (makeMap w (jet a n)) = sm ((changeLeft q).comp ω) := by
      rw [← cancel_mono j, ← sm_comp, Category.assoc, hω, hv, ← eval_naturality, hqt]
      exact ((eval e D).apply_symm_apply _).symm
    refine ⟨q, ?_⟩
    simpa [makeMap_apply w a ha] using (DFunLike.congr_fun (sm_injective heq) a).symm
  exact (Set.infinite_range_of_injective (jet_injective w a ha)) (hfinite.subset hs)

lemma modelProjective : IsProjective g := by
  let j : model ⟶ (projectiveSpace 1 Base).left :=
    pullback.lift g (𝟙 model) (specZIsTerminal.hom_ext _ _)
  let r : (projectiveSpace 1 Base).left ⟶ model := pullback.snd _ _
  have hjr : j ≫ r = 𝟙 _ := pullback.lift_snd _ _ _
  have hrj : r ≫ j = 𝟙 _ := by
    apply pullback.hom_ext
    · apply specZIsTerminal.hom_ext
    · change (r ≫ j) ≫ r = 𝟙 _ ≫ r
      rw [Category.assoc, hjr, Category.comp_id, Category.id_comp]
  have : IsIso j := ⟨⟨r, hjr, hrj⟩⟩
  exact ⟨1, j, inferInstance, specZIsTerminal.hom_ext _ _⟩

lemma sourceQuasiProjective : IsQuasiProjective f := by
  have : IsOpenImmersion i := i_open
  exact ⟨model, i, g, inferInstance, inferInstance, modelProjective,
    specZIsTerminal.hom_ext _ _⟩

lemma sourceNoetherian : AlgebraicGeometry.IsNoetherian source := inferInstance

lemma modelNotRepresentable : ¬ (homFunctor f g).IsRepresentable := by
  have : IsOpenImmersion i := i_open
  exact nonrepresentable i (chartMap ℤ) (ratio ℤ) (chartMap_ratio ℤ)

end OMA.S_mo_290518.Counterexample

open OMA.S_mo_290518.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290518.main) := by
  intro h
  exact modelNotRepresentable (h source model Base f g sourceNoetherian modelNoetherian
    inferInstance f_flat sourceQuasiProjective modelProjective).1
