import OMAStatements.S_mo_495514
import Mathlib

namespace OMA_mo_495514

noncomputable section

private abbrev K := RatFunc (ZMod 2)

private abbrev tVal : K := RatFunc.X

private lemma two_eq_zero_K : (2 : K) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← Polynomial.C_ofNat, h2, Polynomial.C_0]
  have hK := congrArg (algebraMap (Polynomial (ZMod 2)) K) h
  simpa only [map_ofNat, map_zero] using hK

private lemma add_self_K (x : K) : x + x = 0 := by
  calc
    x + x = (2 : K) * x := by ring
    _ = 0 * x := by rw [two_eq_zero_K]
    _ = 0 := by ring

private lemma tVal_eq_algebraMap :
    tVal = algebraMap (Polynomial (ZMod 2)) K Polynomial.X := by
  rfl

private lemma tVal_ne_sq (c : K) : tVal ≠ c ^ 2 := by
  intro hc
  set p : Polynomial (ZMod 2) := c.num
  set q : Polynomial (ZMod 2) := c.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero c
  have hnum_div :
      algebraMap (Polynomial (ZMod 2)) K p /
        algebraMap (Polynomial (ZMod 2)) K q = c :=
    RatFunc.num_div_denom c
  have hqK : algebraMap (Polynomial (ZMod 2)) K q ≠ 0 := by
    intro h0
    apply hq0
    exact IsFractionRing.injective (Polynomial (ZMod 2)) K (by rw [h0, map_zero])
  have heqK :
      algebraMap (Polynomial (ZMod 2)) K (Polynomial.X * q ^ 2) =
        algebraMap (Polynomial (ZMod 2)) K (p ^ 2) := by
    rw [map_mul, map_pow, map_pow, ← tVal_eq_algebraMap, hc, ← hnum_div]
    field_simp [hqK]
  have heqP : Polynomial.X * q ^ 2 = p ^ 2 :=
    IsFractionRing.injective (Polynomial (ZMod 2)) K heqK
  have hX0 : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := Polynomial.X_ne_zero
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at heqP
    exact mul_ne_zero hX0 hq20 heqP
  have hdeg := congrArg Polynomial.natDegree heqP
  rw [Polynomial.natDegree_mul hX0 hq20, Polynomial.natDegree_X,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega

private lemma eq_zero_of_tVal_mul_sq_add_sq {a b : K} (h : tVal * a ^ 2 + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    have hb2 : b * b = 0 := by simpa [sq] using h
    exact ⟨rfl, mul_self_eq_zero.mp hb2⟩
  · exfalso
    apply tVal_ne_sq (b / a)
    have h1 : tVal * a ^ 2 = b ^ 2 := by
      have h2 : (tVal * a ^ 2 + b ^ 2) + b ^ 2 = 0 + b ^ 2 := by rw [h]
      rw [add_assoc, add_self_K, add_zero, zero_add] at h2
      exact h2
    field_simp [ha]
    exact h1

private def polyToDual : Polynomial (ZMod 2) →+* DualNumber K where
  toFun p :=
    TrivSqZeroExt.inl (algebraMap (Polynomial (ZMod 2)) K p) +
      TrivSqZeroExt.inr (algebraMap (Polynomial (ZMod 2)) K p.derivative)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · simp [map_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, zero_add, smul_eq_mul, op_smul_eq_mul,
        Polynomial.derivative_mul, map_add, map_mul]
      ring
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · simp [map_add]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add, map_add]

private lemma isUnit_polyToDual (y : nonZeroDivisors (Polynomial (ZMod 2))) :
    IsUnit (polyToDual y.1) := by
  have hy0 : (y : Polynomial (ZMod 2)) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have ha0 : algebraMap (Polynomial (ZMod 2)) K y.1 ≠ 0 := by
    intro h0
    exact hy0 (IsFractionRing.injective (Polynomial (ZMod 2)) K (by rw [h0, map_zero]))
  set a : K := algebraMap (Polynomial (ZMod 2)) K y.1
  set b : K := algebraMap (Polynomial (ZMod 2)) K y.1.derivative
  rw [isUnit_iff_exists_inv]
  refine ⟨TrivSqZeroExt.inl a⁻¹ + TrivSqZeroExt.inr (-(a⁻¹ * a⁻¹ * b)), ?_⟩
  apply TrivSqZeroExt.ext
  · simp [polyToDual, a]
  · change TrivSqZeroExt.snd ((TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) *
      (TrivSqZeroExt.inl a⁻¹ + TrivSqZeroExt.inr (-(a⁻¹ * a⁻¹ * b)))) = 0
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, smul_eq_mul, op_smul_eq_mul]
    field_simp [ha0]
    ring

private def psi : K →+* DualNumber K :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial (ZMod 2))) isUnit_polyToDual

private lemma psi_algebraMap (p : Polynomial (ZMod 2)) :
    psi (algebraMap (Polynomial (ZMod 2)) K p) = polyToDual p :=
  IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial (ZMod 2))) isUnit_polyToDual p

private lemma psi_fst (c : K) : (psi c).fst = c := by
  have hcomp : ((TrivSqZeroExt.fstHom K K K).toRingHom).comp psi = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (ZMod 2)))
    apply RingHom.ext
    intro p
    simp [psi_algebraMap, polyToDual]
  exact RingHom.congr_fun hcomp c

private lemma psi_tVal_snd : (psi tVal).snd = 1 := by
  rw [tVal_eq_algebraMap, psi_algebraMap]
  simp [polyToDual]

private structure B where
  a : K
  b : K
  c : K
  d : K

private lemma B.ext {u v : B} (ha : u.a = v.a) (hb : u.b = v.b)
    (hc : u.c = v.c) (hd : u.d = v.d) : u = v := by
  cases u
  cases v
  simp_all

private instance : Zero B := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One B := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add B := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩⟩
private instance : Neg B := ⟨fun u => ⟨-u.a, -u.b, -u.c, -u.d⟩⟩
private instance : Sub B := ⟨fun u v => ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d⟩⟩
private instance : Mul B :=
  ⟨fun u v =>
    ⟨u.a * v.a,
     u.a * v.b + u.b * v.a,
     u.a * v.c + u.c * v.a,
     u.a * v.d + u.d * v.a + tVal * u.b * v.b + u.c * v.c⟩⟩

@[local simp] private lemma B.zero_a : (0 : B).a = 0 := rfl
@[local simp] private lemma B.zero_b : (0 : B).b = 0 := rfl
@[local simp] private lemma B.zero_c : (0 : B).c = 0 := rfl
@[local simp] private lemma B.zero_d : (0 : B).d = 0 := rfl
@[local simp] private lemma B.one_a : (1 : B).a = 1 := rfl
@[local simp] private lemma B.one_b : (1 : B).b = 0 := rfl
@[local simp] private lemma B.one_c : (1 : B).c = 0 := rfl
@[local simp] private lemma B.one_d : (1 : B).d = 0 := rfl
@[local simp] private lemma B.add_a (u v : B) : (u + v).a = u.a + v.a := rfl
@[local simp] private lemma B.add_b (u v : B) : (u + v).b = u.b + v.b := rfl
@[local simp] private lemma B.add_c (u v : B) : (u + v).c = u.c + v.c := rfl
@[local simp] private lemma B.add_d (u v : B) : (u + v).d = u.d + v.d := rfl
@[local simp] private lemma B.neg_a (u : B) : (-u).a = -u.a := rfl
@[local simp] private lemma B.neg_b (u : B) : (-u).b = -u.b := rfl
@[local simp] private lemma B.neg_c (u : B) : (-u).c = -u.c := rfl
@[local simp] private lemma B.neg_d (u : B) : (-u).d = -u.d := rfl
@[local simp] private lemma B.sub_a (u v : B) : (u - v).a = u.a - v.a := rfl
@[local simp] private lemma B.sub_b (u v : B) : (u - v).b = u.b - v.b := rfl
@[local simp] private lemma B.sub_c (u v : B) : (u - v).c = u.c - v.c := rfl
@[local simp] private lemma B.sub_d (u v : B) : (u - v).d = u.d - v.d := rfl
@[local simp] private lemma B.mul_a (u v : B) : (u * v).a = u.a * v.a := rfl
@[local simp] private lemma B.mul_b (u v : B) : (u * v).b = u.a * v.b + u.b * v.a := rfl
@[local simp] private lemma B.mul_c (u v : B) : (u * v).c = u.a * v.c + u.c * v.a := rfl
@[local simp] private lemma B.mul_d (u v : B) :
    (u * v).d = u.a * v.d + u.d * v.a + tVal * u.b * v.b + u.c * v.c := rfl

private instance : CommRing B where
  add_assoc u v w := by apply B.ext <;> simp <;> ring
  zero_add u := by apply B.ext <;> simp
  add_zero u := by apply B.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by apply B.ext <;> simp
  sub_eq_add_neg u v := by apply B.ext <;> simp [sub_eq_add_neg]
  add_comm u v := by apply B.ext <;> simp <;> ring
  mul_assoc u v w := by apply B.ext <;> simp <;> ring
  one_mul u := by apply B.ext <;> simp
  mul_one u := by apply B.ext <;> simp
  left_distrib u v w := by apply B.ext <;> simp <;> ring
  right_distrib u v w := by apply B.ext <;> simp <;> ring
  zero_mul u := by apply B.ext <;> simp
  mul_zero u := by apply B.ext <;> simp
  mul_comm u v := by apply B.ext <;> simp <;> ring

private lemma B.add_self (u : B) : u + u = 0 := by
  apply B.ext <;> simp [add_self_K]

private def B.ofK : K →+* B where
  toFun r := ⟨r, 0, 0, 0⟩
  map_one' := rfl
  map_mul' r s := by apply B.ext <;> simp
  map_zero' := rfl
  map_add' r s := by apply B.ext <;> simp

private def B.toK : B →+* K where
  toFun u := u.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private instance : Algebra K B := RingHom.toAlgebra B.ofK

private lemma B.smul_def (r : K) (u : B) : r • u = ⟨r * u.a, r * u.b, r * u.c, r * u.d⟩ := by
  change B.ofK r * u = _
  apply B.ext <;> simp [B.ofK]

private lemma B.isUnit_iff (u : B) : IsUnit u ↔ u.a ≠ 0 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨w, hwu⟩ ha
    have h1 := congrArg B.a hwu
    simp [ha] at h1
  · intro ha
    refine ⟨⟨u.a⁻¹, -(u.a⁻¹ ^ 2 * u.b), -(u.a⁻¹ ^ 2 * u.c),
      -(u.a⁻¹ ^ 2 * u.d) + u.a⁻¹ ^ 3 * (tVal * u.b ^ 2 + u.c ^ 2)⟩, ?_⟩
    apply B.ext <;> simp <;> field_simp [ha] <;> ring

private abbrev A := DualNumber B

private def A.toK : A →+* K := B.toK.comp (TrivSqZeroExt.fstHom B B B).toRingHom

private lemma A.toK_apply (x : A) : A.toK x = x.fst.a := rfl

private lemma A.isUnit_iff (x : A) : IsUnit x ↔ x.fst.a ≠ 0 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, hxy⟩ ha
    have h1 := congrArg A.toK hxy
    simp [A.toK_apply, ha] at h1
  · intro ha
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp ((B.isUnit_iff x.fst).mpr ha)
    refine ⟨TrivSqZeroExt.inl u + TrivSqZeroExt.inr (-(u * u * x.snd)), ?_⟩
    apply TrivSqZeroExt.ext
    · simp [hu]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_one,
        smul_eq_mul, op_smul_eq_mul]
      calc
        x.fst * -(u * u * x.snd) + x.snd * u = -(x.fst * u) * (u * x.snd) + x.snd * u := by ring
        _ = -1 * (u * x.snd) + x.snd * u := by rw [hu]
        _ = 0 := by ring

private instance : Nontrivial A := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h1 := congrArg A.toK h
  simp [A.toK_apply] at h1

private instance : IsLocalRing A := by
  apply IsLocalRing.of_nonunits_add
  intro x y hx hy
  rw [mem_nonunits_iff, A.isUnit_iff, not_not] at hx hy ⊢
  simp [hx, hy]

private def A.linEquiv : A ≃ₗ[K] (Fin 8 → K) where
  toFun x i :=
    match i with
    | ⟨0, _⟩ => x.fst.a
    | ⟨1, _⟩ => x.fst.b
    | ⟨2, _⟩ => x.fst.c
    | ⟨3, _⟩ => x.fst.d
    | ⟨4, _⟩ => x.snd.a
    | ⟨5, _⟩ => x.snd.b
    | ⟨6, _⟩ => x.snd.c
    | ⟨7, _⟩ => x.snd.d
  invFun f :=
    TrivSqZeroExt.inl ⟨f 0, f 1, f 2, f 3⟩ + TrivSqZeroExt.inr ⟨f 4, f 5, f 6, f 7⟩
  left_inv x := by
    apply TrivSqZeroExt.ext <;> apply B.ext <;> simp
  right_inv f := by
    funext i
    fin_cases i <;> simp
  map_add' x y := by
    funext i
    fin_cases i <;> simp
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [B.smul_def]

private instance : Module.Finite K A :=
  Module.Finite.equiv A.linEquiv.symm

private instance : IsArtinianRing A :=
  isArtinian_of_tower K (inferInstance : IsArtinian K A)

private def sigma0 : K →+* A :=
  (TrivSqZeroExt.inlHom B B).comp B.ofK

private def dualMapOfK : DualNumber K →+* A where
  toFun z := TrivSqZeroExt.inl (B.ofK z.fst) + TrivSqZeroExt.inr (B.ofK z.snd)
  map_one' := by
    apply TrivSqZeroExt.ext <;> apply B.ext <;> simp [B.ofK]
  map_mul' z w := by
    apply TrivSqZeroExt.ext <;> apply B.ext <;>
      simp [B.ofK, smul_eq_mul, add_comm]
  map_zero' := by
    apply TrivSqZeroExt.ext <;> apply B.ext <;> simp [B.ofK]
  map_add' z w := by
    apply TrivSqZeroExt.ext <;> apply B.ext <;> simp [B.ofK]

private def tau0 : K →+* A :=
  dualMapOfK.comp psi

private lemma toK_sigma0 (r : K) : A.toK (sigma0 r) = r := rfl

private lemma toK_tau0 (r : K) : A.toK (tau0 r) = r := by
  simp [A.toK_apply, tau0, dualMapOfK, B.ofK, psi_fst]

private lemma ker_toK : RingHom.ker A.toK = IsLocalRing.maximalIdeal A := by
  ext x
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, A.isUnit_iff, not_not]
  rfl

private def resEquiv : IsLocalRing.ResidueField A ≃+* K :=
  (Ideal.quotEquivOfEq ker_toK.symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := A.toK) fun r => ⟨sigma0 r, toK_sigma0 r⟩)

private lemma resEquiv_residue (x : A) : resEquiv (IsLocalRing.residue A x) = A.toK x := by
  rfl

private def sigmaSec : IsLocalRing.ResidueField A →+* A :=
  sigma0.comp resEquiv.toRingHom

private def tauSec : IsLocalRing.ResidueField A →+* A :=
  tau0.comp resEquiv.toRingHom

private lemma residue_comp_sigmaSec :
    (IsLocalRing.residue A).comp sigmaSec = RingHom.id _ := by
  ext x
  apply resEquiv.injective
  simp [sigmaSec, resEquiv_residue, toK_sigma0]

private lemma residue_comp_tauSec :
    (IsLocalRing.residue A).comp tauSec = RingHom.id _ := by
  ext x
  apply resEquiv.injective
  simp [tauSec, resEquiv_residue, toK_tau0]

private def xA : A := TrivSqZeroExt.inl ⟨0, 1, 0, 0⟩
private def yA : A := TrivSqZeroExt.inl ⟨0, 0, 1, 0⟩
private def zA : A := TrivSqZeroExt.inr ⟨1, 0, 0, 0⟩

private lemma xA_sq : xA * xA = sigma0 tVal * (yA * yA) := by
  apply TrivSqZeroExt.ext <;> apply B.ext <;> simp [xA, yA, sigma0, B.ofK]

private lemma nonunit_sq (w : A) (hw : w.fst.a = 0) :
    w * w = TrivSqZeroExt.inl ⟨0, 0, 0, tVal * w.fst.b ^ 2 + w.fst.c ^ 2⟩ := by
  apply TrivSqZeroExt.ext
  · apply B.ext <;> simp [hw]
    ring
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_eq_mul, op_smul_eq_mul]
    rw [mul_comm w.snd w.fst, B.add_self]

private lemma tau0_tVal :
    tau0 tVal = TrivSqZeroExt.inl ⟨tVal, 0, 0, 0⟩ + TrivSqZeroExt.inr ⟨1, 0, 0, 0⟩ := by
  apply TrivSqZeroExt.ext
  · apply B.ext <;> simp [tau0, dualMapOfK, B.ofK, psi_fst]
  · apply B.ext <;> simp [tau0, dualMapOfK, B.ofK, psi_tVal_snd]

private lemma nonunit_decomp (w : A) (hw : w.fst.a = 0) :
    w = sigma0 w.fst.b * xA + sigma0 w.fst.c * yA + sigma0 w.snd.a * zA +
      (sigma0 w.fst.d * yA) * yA + (sigma0 w.snd.b * xA) * zA +
      (sigma0 w.snd.c * yA) * zA + (sigma0 w.snd.d * (yA * yA)) * zA := by
  apply TrivSqZeroExt.ext <;> apply B.ext <;> simp [hw, sigma0, B.ofK, xA, yA, zA]

private lemma nonunit_mul_b {p q : A} (hp : p.fst.a = 0) (hq : q.fst.a = 0) :
    (p * q).fst.b = 0 := by
  simp [hp, hq]

private lemma nonunit_mul_c {p q : A} (hp : p.fst.a = 0) (hq : q.fst.a = 0) :
    (p * q).fst.c = 0 := by
  simp [hp, hq]

private lemma tau0_mul_b (r : K) (q : A) (hq : q.fst.a = 0) :
    (tau0 r * q).fst.b = r * q.fst.b := by
  simp [tau0, dualMapOfK, B.ofK, psi_fst, hq]

private lemma tau0_mul_c (r : K) (q : A) (hq : q.fst.a = 0) :
    (tau0 r * q).fst.c = r * q.fst.c := by
  simp [tau0, dualMapOfK, B.ofK, psi_fst, hq]

private lemma map_nonunit (φ : A ≃+* A) (w : A) (hw : w.fst.a = 0) :
    (φ w).fst.a = 0 := by
  have hnu : ¬ IsUnit w := by rw [A.isUnit_iff]; exact not_not.mpr hw
  have hnu' : ¬ IsUnit (φ w) := by
    intro h
    apply hnu
    have h' := h.map φ.symm.toRingHom
    simpa using h'
  rw [A.isUnit_iff, not_not] at hnu'
  exact hnu'

private lemma no_equiv : ¬ ∃ φ : A ≃+* A, (φ : A →+* A).comp sigmaSec = tauSec := by
  rintro ⟨φ, hφ⟩
  have hφ_k : ∀ r : K, φ (sigma0 r) = tau0 r := by
    intro r
    have h := RingHom.congr_fun hφ (resEquiv.symm r)
    simpa [sigmaSec, tauSec] using h
  have hx0 : (φ xA).fst.a = 0 := map_nonunit φ xA rfl
  have hy0 : (φ yA).fst.a = 0 := map_nonunit φ yA rfl
  have hsq : φ xA * φ xA = tau0 tVal * (φ yA * φ yA) := by
    have h := congrArg φ xA_sq
    simpa [map_mul, hφ_k] using h
  rw [nonunit_sq (φ xA) hx0, nonunit_sq (φ yA) hy0, tau0_tVal] at hsq
  set sy : K := tVal * (φ yA).fst.b ^ 2 + (φ yA).fst.c ^ 2
  set sx : K := tVal * (φ xA).fst.b ^ 2 + (φ xA).fst.c ^ 2
  have hsnd : (0 : K) = sy := by
    have h := congrArg (fun u : A => u.snd.d) hsq
    simpa [sy] using h
  have hybc : (φ yA).fst.b = 0 ∧ (φ yA).fst.c = 0 :=
    eq_zero_of_tVal_mul_sq_add_sq hsnd.symm
  have hsy0 : sy = 0 := hsnd.symm
  have hfst : sx = tVal * sy := by
    have h := congrArg (fun u : A => u.fst.d) hsq
    simpa [sx, sy] using h
  have hsx0 : sx = 0 := by rw [hfst, hsy0, mul_zero]
  have hxbc : (φ xA).fst.b = 0 ∧ (φ xA).fst.c = 0 :=
    eq_zero_of_tVal_mul_sq_add_sq hsx0
  have hcoord : ∀ w : A, w.fst.a = 0 →
      (φ w).fst.b = w.snd.a * (φ zA).fst.b ∧ (φ w).fst.c = w.snd.a * (φ zA).fst.c := by
    intro w hw
    have hdec := congrArg φ (nonunit_decomp w hw)
    simp only [map_add, map_mul, hφ_k] at hdec
    have hz0 : (φ zA).fst.a = 0 := map_nonunit φ zA rfl
    have ht1 : (φ (sigma0 w.fst.d * yA)).fst.a = 0 :=
      map_nonunit φ _ (by simp [sigma0, B.ofK, yA])
    have ht2 : (φ (sigma0 w.snd.b * xA)).fst.a = 0 :=
      map_nonunit φ _ (by simp [sigma0, B.ofK, xA])
    have ht3 : (φ (sigma0 w.snd.c * yA)).fst.a = 0 :=
      map_nonunit φ _ (by simp [sigma0, B.ofK, yA])
    have ht4 : (φ (sigma0 w.snd.d * (yA * yA))).fst.a = 0 :=
      map_nonunit φ _ (by simp [sigma0, B.ofK, yA])
    simp only [map_mul, hφ_k] at ht1 ht2 ht3 ht4
    constructor
    · have hb := congrArg (fun u : A => u.fst.b) hdec
      simp only [TrivSqZeroExt.fst_add, B.add_b] at hb
      rw [tau0_mul_b _ _ hx0, tau0_mul_b _ _ hy0, tau0_mul_b _ _ hz0,
        nonunit_mul_b ht1 hy0, nonunit_mul_b ht2 hz0, nonunit_mul_b ht3 hz0,
        nonunit_mul_b ht4 hz0, hxbc.1, hybc.1] at hb
      simpa using hb
    · have hc := congrArg (fun u : A => u.fst.c) hdec
      simp only [TrivSqZeroExt.fst_add, B.add_c] at hc
      rw [tau0_mul_c _ _ hx0, tau0_mul_c _ _ hy0, tau0_mul_c _ _ hz0,
        nonunit_mul_c ht1 hy0, nonunit_mul_c ht2 hz0, nonunit_mul_c ht3 hz0,
        nonunit_mul_c ht4 hz0, hxbc.2, hybc.2] at hc
      simpa using hc
  let w1 : A := φ.symm xA
  let w2 : A := φ.symm yA
  have hw1 : w1.fst.a = 0 := map_nonunit φ.symm xA rfl
  have hw2 : w2.fst.a = 0 := map_nonunit φ.symm yA rfl
  have h1 := hcoord w1 hw1
  have h2 := hcoord w2 hw2
  simp only [w1, w2, RingEquiv.apply_symm_apply] at h1 h2
  have h1b : (1 : K) = w1.snd.a * (φ zA).fst.b := h1.1
  have h1c : (0 : K) = w1.snd.a * (φ zA).fst.c := h1.2
  have h2c : (1 : K) = w2.snd.a * (φ zA).fst.c := h2.2
  have hw1ne : w1.snd.a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1b
    exact one_ne_zero h1b
  have hzc : (φ zA).fst.c = 0 := by
    rcases mul_eq_zero.mp h1c.symm with h | h
    · exact (hw1ne h).elim
    · exact h
  rw [hzc, mul_zero] at h2c
  exact one_ne_zero h2c

end

end OMA_mo_495514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495514.main) := by
  intro h
  exact OMA_mo_495514.no_equiv
    (h OMA_mo_495514.A OMA_mo_495514.sigmaSec OMA_mo_495514.tauSec
      OMA_mo_495514.residue_comp_sigmaSec OMA_mo_495514.residue_comp_tauSec)
