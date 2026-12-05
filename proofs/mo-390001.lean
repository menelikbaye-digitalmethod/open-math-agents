import OMAStatements.S_mo_390001
import Mathlib

namespace OMA.S_mo_390001

open AlgebraicGeometry CategoryTheory

private structure RingR : Type where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  d : ZMod 2
  deriving DecidableEq

private lemma RingR.mk_eq {x y : RingR} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha hb hc hd; rfl

private instance : Fintype RingR :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    { toFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
      invFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private instance : Zero RingR := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One RingR := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add RingR := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
private instance : Neg RingR := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
private instance : Mul RingR :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
    x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩⟩

@[local simp] private lemma RingR.zero_a : (0 : RingR).a = 0 := rfl
@[local simp] private lemma RingR.zero_b : (0 : RingR).b = 0 := rfl
@[local simp] private lemma RingR.zero_c : (0 : RingR).c = 0 := rfl
@[local simp] private lemma RingR.zero_d : (0 : RingR).d = 0 := rfl
@[local simp] private lemma RingR.one_a : (1 : RingR).a = 1 := rfl
@[local simp] private lemma RingR.one_b : (1 : RingR).b = 0 := rfl
@[local simp] private lemma RingR.one_c : (1 : RingR).c = 0 := rfl
@[local simp] private lemma RingR.one_d : (1 : RingR).d = 0 := rfl
@[local simp] private lemma RingR.add_a (x y : RingR) : (x + y).a = x.a + y.a := rfl
@[local simp] private lemma RingR.add_b (x y : RingR) : (x + y).b = x.b + y.b := rfl
@[local simp] private lemma RingR.add_c (x y : RingR) : (x + y).c = x.c + y.c := rfl
@[local simp] private lemma RingR.add_d (x y : RingR) : (x + y).d = x.d + y.d := rfl
@[local simp] private lemma RingR.neg_a (x : RingR) : (-x).a = -x.a := rfl
@[local simp] private lemma RingR.neg_b (x : RingR) : (-x).b = -x.b := rfl
@[local simp] private lemma RingR.neg_c (x : RingR) : (-x).c = -x.c := rfl
@[local simp] private lemma RingR.neg_d (x : RingR) : (-x).d = -x.d := rfl
@[local simp] private lemma RingR.mul_a (x y : RingR) : (x * y).a = x.a * y.a := rfl
@[local simp] private lemma RingR.mul_b (x y : RingR) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[local simp] private lemma RingR.mul_c (x y : RingR) : (x * y).c = x.a * y.c + x.c * y.a := rfl
@[local simp] private lemma RingR.mul_d (x y : RingR) :
    (x * y).d = x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a := rfl

private instance : CommRing RingR where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := RingR.mk_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  zero_add x := RingR.mk_eq (by simp) (by simp) (by simp) (by simp)
  add_zero x := RingR.mk_eq (by simp) (by simp) (by simp) (by simp)
  add_comm x y := RingR.mk_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  neg_add_cancel x := RingR.mk_eq (neg_add_cancel x.a) (neg_add_cancel x.b)
    (neg_add_cancel x.c) (neg_add_cancel x.d)
  mul_assoc x y z := RingR.mk_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul x := RingR.mk_eq (by simp) (by simp) (by simp) (by simp)
  mul_one x := RingR.mk_eq (by simp) (by simp) (by simp) (by simp)
  left_distrib x y z := RingR.mk_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib x y z := RingR.mk_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul x := RingR.mk_eq (by simp) (by simp) (by simp) (by simp)
  mul_zero x := RingR.mk_eq (by simp) (by simp) (by simp) (by simp)
  mul_comm x y := RingR.mk_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)

private instance : SMul (ZMod 2) RingR :=
  ⟨fun t x => ⟨t * x.a, t * x.b, t * x.c, t * x.d⟩⟩

@[local simp] private lemma RingR.smul_a (t : ZMod 2) (x : RingR) : (t • x).a = t * x.a := rfl
@[local simp] private lemma RingR.smul_b (t : ZMod 2) (x : RingR) : (t • x).b = t * x.b := rfl
@[local simp] private lemma RingR.smul_c (t : ZMod 2) (x : RingR) : (t • x).c = t * x.c := rfl
@[local simp] private lemma RingR.smul_d (t : ZMod 2) (x : RingR) : (t • x).d = t * x.d := rfl

private instance : Algebra (ZMod 2) RingR where
  algebraMap :=
    { toFun := fun t => ⟨t, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => RingR.mk_eq (by simp) (by simp) (by simp) (by simp)
      map_zero' := rfl
      map_add' := fun x y => RingR.mk_eq (by simp) (by simp) (by simp) (by simp) }
  commutes' t x := RingR.mk_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  smul_def' t x := RingR.mk_eq (by simp) (by simp) (by simp) (by simp)

private lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · left; rfl
  · right; rfl

private lemma RingR.sq_eq_zero_of_a_eq_zero (r : RingR) (ha : r.a = 0) : r * r = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  apply RingR.mk_eq <;> simp [ha]
  linear_combination (r.b * r.c) * h2

private lemma RingR.sq_eq_one_of_a_eq_one (r : RingR) (ha : r.a = 1) : r * r = 1 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  apply RingR.mk_eq <;> simp [ha]
  · linear_combination r.b * h2
  · linear_combination r.c * h2
  · linear_combination (r.d + r.b * r.c) * h2

private lemma RingR.prime_mem_iff (P : PrimeSpectrum RingR) (r : RingR) :
    r ∈ P.asIdeal ↔ r.a = 0 := by
  rcases zmod2_eq_zero_or_one r.a with h0 | h1
  · simp only [h0, iff_true]
    have hsq : r * r ∈ P.asIdeal := by rw [RingR.sq_eq_zero_of_a_eq_zero r h0]; exact P.asIdeal.zero_mem
    exact (P.isPrime.mul_mem_iff_mem_or_mem.mp hsq).elim id id
  · simp only [h1, one_ne_zero, iff_false]
    intro hr
    have h1mem : (1 : RingR) ∈ P.asIdeal := by
      rw [← RingR.sq_eq_one_of_a_eq_one r h1]
      exact P.asIdeal.mul_mem_left r hr
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)

private instance : Subsingleton (PrimeSpectrum RingR) :=
  ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun r => by rw [RingR.prime_mem_iff, RingR.prime_mem_iff])⟩

private structure RingS : Type where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  deriving DecidableEq

private lemma RingS.mk_eq {x y : RingS} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha hb hc; rfl

private instance : Fintype RingS :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2)
    { toFun := fun ⟨a, b, c⟩ => ⟨a, b, c⟩
      invFun := fun ⟨a, b, c⟩ => ⟨a, b, c⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private instance : Zero RingS := ⟨⟨0, 0, 0⟩⟩
private instance : One RingS := ⟨⟨1, 0, 0⟩⟩
private instance : Add RingS := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg RingS := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul RingS :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a⟩⟩

@[local simp] private lemma RingS.zero_a : (0 : RingS).a = 0 := rfl
@[local simp] private lemma RingS.zero_b : (0 : RingS).b = 0 := rfl
@[local simp] private lemma RingS.zero_c : (0 : RingS).c = 0 := rfl
@[local simp] private lemma RingS.one_a : (1 : RingS).a = 1 := rfl
@[local simp] private lemma RingS.one_b : (1 : RingS).b = 0 := rfl
@[local simp] private lemma RingS.one_c : (1 : RingS).c = 0 := rfl
@[local simp] private lemma RingS.add_a (x y : RingS) : (x + y).a = x.a + y.a := rfl
@[local simp] private lemma RingS.add_b (x y : RingS) : (x + y).b = x.b + y.b := rfl
@[local simp] private lemma RingS.add_c (x y : RingS) : (x + y).c = x.c + y.c := rfl
@[local simp] private lemma RingS.neg_a (x : RingS) : (-x).a = -x.a := rfl
@[local simp] private lemma RingS.neg_b (x : RingS) : (-x).b = -x.b := rfl
@[local simp] private lemma RingS.neg_c (x : RingS) : (-x).c = -x.c := rfl
@[local simp] private lemma RingS.mul_a (x y : RingS) : (x * y).a = x.a * y.a := rfl
@[local simp] private lemma RingS.mul_b (x y : RingS) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[local simp] private lemma RingS.mul_c (x y : RingS) : (x * y).c = x.a * y.c + x.c * y.a := rfl

private instance : CommRing RingS where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := RingS.mk_eq (by simp; ring) (by simp; ring) (by simp; ring)
  zero_add x := RingS.mk_eq (by simp) (by simp) (by simp)
  add_zero x := RingS.mk_eq (by simp) (by simp) (by simp)
  add_comm x y := RingS.mk_eq (by simp; ring) (by simp; ring) (by simp; ring)
  neg_add_cancel x := RingS.mk_eq (neg_add_cancel x.a) (neg_add_cancel x.b) (neg_add_cancel x.c)
  mul_assoc x y z := RingS.mk_eq (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul x := RingS.mk_eq (by simp) (by simp) (by simp)
  mul_one x := RingS.mk_eq (by simp) (by simp) (by simp)
  left_distrib x y z := RingS.mk_eq (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib x y z := RingS.mk_eq (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul x := RingS.mk_eq (by simp) (by simp) (by simp)
  mul_zero x := RingS.mk_eq (by simp) (by simp) (by simp)
  mul_comm x y := RingS.mk_eq (by simp; ring) (by simp; ring) (by simp; ring)

private lemma RingS.sq_eq_zero_of_a_eq_zero (r : RingS) (ha : r.a = 0) : r * r = 0 := by
  apply RingS.mk_eq <;> simp [ha]

private lemma RingS.sq_eq_one_of_a_eq_one (r : RingS) (ha : r.a = 1) : r * r = 1 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  apply RingS.mk_eq <;> simp [ha]
  · linear_combination r.b * h2
  · linear_combination r.c * h2

private lemma RingS.prime_mem_iff (P : PrimeSpectrum RingS) (r : RingS) :
    r ∈ P.asIdeal ↔ r.a = 0 := by
  rcases zmod2_eq_zero_or_one r.a with h0 | h1
  · simp only [h0, iff_true]
    have hsq : r * r ∈ P.asIdeal := by rw [RingS.sq_eq_zero_of_a_eq_zero r h0]; exact P.asIdeal.zero_mem
    exact (P.isPrime.mul_mem_iff_mem_or_mem.mp hsq).elim id id
  · simp only [h1, one_ne_zero, iff_false]
    intro hr
    have h1mem : (1 : RingS) ∈ P.asIdeal := by
      rw [← RingS.sq_eq_one_of_a_eq_one r h1]
      exact P.asIdeal.mul_mem_left r hr
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)

private instance : Subsingleton (PrimeSpectrum RingS) :=
  ⟨fun P Q => PrimeSpectrum.ext (Ideal.ext fun r => by rw [RingS.prime_mem_iff, RingS.prime_mem_iff])⟩

private def projRS : RingR →+* RingS where
  toFun r := ⟨r.a, r.b, r.c⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma projRS_surjective : Function.Surjective projRS :=
  fun s => ⟨⟨s.a, s.b, s.c, 0⟩, rfl⟩

private lemma RingR.module_injective : Module.Injective RingR RingR := by
  apply Module.Baer.injective
  intro J f
  let lam : RingR →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun r => r.d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnondeg : ∀ u : RingR, (∀ t : RingR, lam (t * u) = 0) → u = 0 := by
    intro u hu
    apply RingR.mk_eq
    · have h := hu ⟨0, 0, 0, 1⟩; simpa [lam] using h
    · have h := hu ⟨0, 0, 1, 0⟩; simpa [lam] using h
    · have h := hu ⟨0, 1, 0, 0⟩; simpa [lam] using h
    · have h := hu ⟨1, 0, 0, 0⟩; simpa [lam] using h
  let J2 : Submodule (ZMod 2) RingR := J.restrictScalars (ZMod 2)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective J2.subtype (Submodule.ker_subtype J2)
  let g : RingR →ₗ[ZMod 2] ZMod 2 := (lam.comp (f.restrictScalars (ZMod 2))).comp p
  have hg : ∀ r : RingR, ∀ hr : r ∈ J, g r = lam (f ⟨r, hr⟩) := by
    intro r hr
    have hpr : p r = ⟨r, hr⟩ := LinearMap.congr_fun hp ⟨r, hr⟩
    change lam (f (p r)) = lam (f ⟨r, hr⟩)
    rw [hpr]
    rfl
  let c : RingR := ⟨g ⟨0, 0, 0, 1⟩, g ⟨0, 0, 1, 0⟩, g ⟨0, 1, 0, 0⟩, g ⟨1, 0, 0, 0⟩⟩
  have hgc : ∀ r : RingR, g r = lam (r * c) := by
    intro r
    have hr_decomp : r = r.a • (⟨1, 0, 0, 0⟩ : RingR) + r.b • ⟨0, 1, 0, 0⟩ +
        r.c • ⟨0, 0, 1, 0⟩ + r.d • ⟨0, 0, 0, 1⟩ := by
      apply RingR.mk_eq <;> simp
    conv_lhs => rw [hr_decomp]
    simp only [map_add, map_smul, smul_eq_mul]
    change r.a * c.d + r.b * c.c + r.c * c.b + r.d * c.a =
      r.a * c.d + r.b * c.c + r.c * c.b + r.d * c.a
    rfl
  refine ⟨LinearMap.mulRight RingR c, fun r hr => ?_⟩
  have hdiff : f ⟨r, hr⟩ - r * c = 0 := by
    apply hnondeg
    intro t
    have h1 : lam (t * f ⟨r, hr⟩) = lam (f ⟨t * r, J.mul_mem_left t hr⟩) := by
      congr 1
      simpa [smul_eq_mul] using (f.map_smul t ⟨r, hr⟩).symm
    have h2 : lam (t * (r * c)) = lam ((t * r) * c) := by rw [mul_assoc]
    rw [mul_sub, map_sub, h1, ← hg (t * r) (J.mul_mem_left t hr), h2, hgc (t * r), sub_self]
  exact (sub_eq_zero.mp hdiff).symm

private lemma RingS.not_module_injective : ¬ Module.Injective RingS RingS := by
  intro hinj
  let J : Ideal RingS :=
    { carrier := {s : RingS | s.a = 0}
      add_mem' := fun {x y} hx hy => by
        change x.a = 0 at hx; change y.a = 0 at hy
        change (x + y).a = 0; simp [hx, hy]
      zero_mem' := rfl
      smul_mem' := fun r {x} hx => by
        change x.a = 0 at hx
        change (r * x).a = 0; simp [hx] }
  let f : J →ₗ[RingS] RingS :=
    { toFun := fun x => ⟨0, x.1.b, 0⟩
      map_add' := fun x y => RingS.mk_eq (by simp) rfl (by simp)
      map_smul' := fun r x => by
        apply RingS.mk_eq
        · simp
        · change r.a * x.1.b + r.b * x.1.a = r.a * x.1.b + r.b * 0
          rw [x.2]
        · simp }
  obtain ⟨g, hg⟩ := hinj.out J.subtype (Submodule.injective_subtype J) f
  let u : RingS := g 1
  have hx : g ⟨0, 1, 0⟩ = ⟨0, 1, 0⟩ := hg ⟨⟨0, 1, 0⟩, rfl⟩
  have hy : g ⟨0, 0, 1⟩ = ⟨0, 0, 0⟩ := hg ⟨⟨0, 0, 1⟩, rfl⟩
  have hx' : g ⟨0, 1, 0⟩ = (⟨0, 1, 0⟩ : RingS) * u := by
    have := g.map_smul (⟨0, 1, 0⟩ : RingS) (1 : RingS)
    simpa [smul_eq_mul, u] using this
  have hy' : g ⟨0, 0, 1⟩ = (⟨0, 0, 1⟩ : RingS) * u := by
    have := g.map_smul (⟨0, 0, 1⟩ : RingS) (1 : RingS)
    simpa [smul_eq_mul, u] using this
  rw [hx] at hx'
  rw [hy] at hy'
  have hb : (1 : ZMod 2) = u.a := by
    have := congrArg RingS.b hx'
    simpa using this
  have hc : (0 : ZMod 2) = u.a := by
    have := congrArg RingS.c hy'
    simpa using this
  exact one_ne_zero (hb.trans hc.symm)

private lemma subsingleton_of_isTerminal_addCommGrp {A : AddCommGrpCat.{0}}
    (hA : Limits.IsTerminal A) : Subsingleton A :=
  ⟨fun a b => by
    have ha := Limits.IsTerminal.hom_ext hA
      (AddCommGrpCat.ofHom (zmultiplesHom A a)) (AddCommGrpCat.ofHom (zmultiplesHom A b))
    have h1 := ConcreteCategory.congr_hom ha (1 : ℤ)
    simpa [AddCommGrpCat.hom_ofHom] using h1⟩

private noncomputable def specModulesEquiv (T : CommRingCat.{0})
    [hsub : Subsingleton (PrimeSpectrum T)] :
    ModuleCat.{0} T ≌ (Spec T).Modules := by
  have : Subsingleton ↥(Spec T) := hsub
  have hunit : ∀ X : ModuleCat.{0} T, IsIso ((tilde.adjunction (R := T)).unit.app X) :=
    (NatTrans.isIso_iff_isIso_app _).mp inferInstance
  have : IsIso (tilde.adjunction (R := T)).counit := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    rcases U.1.eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · have hU : U = ⊥ := TopologicalSpace.Opens.ext hemp
      subst hU
      have hterm1 := TopCat.Sheaf.isTerminalOfEmpty
        ⟨((moduleSpecΓFunctor ⋙ tilde.functor T).obj M).presheaf,
          ((moduleSpecΓFunctor ⋙ tilde.functor T).obj M).isSheaf⟩
      have hterm2 := TopCat.Sheaf.isTerminalOfEmpty ⟨M.presheaf, M.isSheaf⟩
      have : Subsingleton ↑Γ((moduleSpecΓFunctor ⋙ tilde.functor T).obj M, ⊥) :=
        subsingleton_of_isTerminal_addCommGrp hterm1
      have : Subsingleton ↑Γ((𝟭 (Spec T).Modules).obj M, ⊥) :=
        subsingleton_of_isTerminal_addCommGrp hterm2
      exact (ConcreteCategory.isIso_iff_bijective _).mpr
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hU : U = ⊤ := TopologicalSpace.Opens.ext
        (Set.eq_univ_iff_forall.mpr fun y => by rwa [Subsingleton.elim y x])
      subst hU
      have htri := (tilde.adjunction (R := T)).right_triangle_components M
      have : IsIso ((tilde.adjunction (R := T)).unit.app (moduleSpecΓFunctor.obj M)) :=
        hunit (moduleSpecΓFunctor.obj M)
      have hiso_γ : IsIso (moduleSpecΓFunctor.map ((tilde.adjunction (R := T)).counit.app M)) :=
        IsIso.of_isIso_fac_left htri
      have hbij : Function.Bijective (moduleSpecΓFunctor.map ((tilde.adjunction (R := T)).counit.app M)) :=
        (ConcreteCategory.isIso_iff_bijective _).mp hiso_γ
      exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : ∀ M : (Spec T).Modules, IsIso ((tilde.adjunction (R := T)).counit.app M) :=
    (NatTrans.isIso_iff_isIso_app _).mp inferInstance
  exact (tilde.adjunction (R := T)).toEquivalence

private lemma injective_of_equiv {C D : Type*} [Category C] [Category D]
    (e : C ≌ D) {X : C} [Injective X] : Injective (e.functor.obj X) where
  factors {A B} g f hf := by
    have : Mono (e.inverse.map f) := e.inverse.map_mono f
    obtain ⟨h, hh⟩ := Injective.factors (e.inverse.map g ≫ e.unitIso.inv.app X) (e.inverse.map f)
    refine ⟨e.counitIso.inv.app B ≫ e.functor.map h, ?_⟩
    have h1 := congrArg e.functor.map hh
    simp only [Functor.map_comp] at h1
    have hnat := e.counitIso.inv.naturality f
    simp only [Functor.id_map, Functor.comp_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, h1]
    simp

private lemma injective_of_equiv_inv {C D : Type*} [Category C] [Category D]
    (e : C ≌ D) {Y : D} [Injective Y] : Injective (e.inverse.obj Y) :=
  injective_of_equiv e.symm

private lemma opensMap_isEquiv (f : Spec (CommRingCat.of RingS) ⟶ Spec (CommRingCat.of RingR)) :
    (TopologicalSpace.Opens.map f.base).IsEquivalence := by
  have : Subsingleton ↥(Spec (CommRingCat.of RingR)) := inferInstanceAs (Subsingleton (PrimeSpectrum RingR))
  have : Subsingleton ↥(Spec (CommRingCat.of RingS)) := inferInstanceAs (Subsingleton (PrimeSpectrum RingS))
  have : Nonempty ↥(Spec (CommRingCat.of RingR)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr
    ⟨⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, fun h => one_ne_zero (congrArg RingR.a h)⟩⟩
  have : Nonempty ↥(Spec (CommRingCat.of RingS)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr
    ⟨⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, fun h => one_ne_zero (congrArg RingS.a h)⟩⟩
  have hbij : Function.Bijective f.base :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  let g : TopCat.of ↥(Spec (CommRingCat.of RingR)) ⟶ TopCat.of ↥(Spec (CommRingCat.of RingS)) :=
    TopCat.ofHom ⟨(Equiv.ofBijective f.base hbij).symm, continuous_of_discreteTopology⟩
  let eqv : (Spec (CommRingCat.of RingR)).Opens ≌ (Spec (CommRingCat.of RingS)).Opens :=
    CategoryTheory.Equivalence.mk (TopologicalSpace.Opens.map f.base) (TopologicalSpace.Opens.map g)
      (NatIso.ofComponents (fun U => eqToIso (by
        ext x
        simp only [Functor.id_obj, Functor.comp_obj, SetLike.mem_coe]
        exact Iff.of_eq (congrArg (· ∈ U) (Subsingleton.elim _ _)))))
      (NatIso.ofComponents (fun V => eqToIso (by
        ext x
        simp only [Functor.id_obj, Functor.comp_obj, SetLike.mem_coe]
        exact Iff.of_eq (congrArg (· ∈ V) (Subsingleton.elim _ _)))))
  exact eqv.isEquivalence_functor

private lemma isIso_pullbackObjUnitToUnit {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{0}} {R : Sheaf K RingCat.{0}}
    [F.IsContinuous J K] (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{0} J K).obj R)
    [(SheafOfModules.pushforward φ).IsRightAdjoint] [F.Final] :
    IsIso (SheafOfModules.pullbackObjUnitToUnit φ) := inferInstance

private theorem w_main :
    ¬ ∀ (X Z : Scheme.{0}) [IsNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
        (I : X.Modules) [Injective I],
      Injective ((Scheme.Modules.pullback i).obj I) := by
  intro H
  let R : CommRingCat.{0} := CommRingCat.of RingR
  let S : CommRingCat.{0} := CommRingCat.of RingS
  let X : Scheme.{0} := Spec R
  let Z : Scheme.{0} := Spec S
  let i : Z ⟶ X := Spec.map (CommRingCat.ofHom projRS)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ projRS_surjective
  let eR : ModuleCat.{0} R ≌ X.Modules := specModulesEquiv R
  let eS : ModuleCat.{0} S ≌ Z.Modules := specModulesEquiv S
  have : Module.Injective R R := RingR.module_injective
  have : Injective (ModuleCat.of R R) :=
    (Module.injective_iff_injective_object R R).mp inferInstance
  let I : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hI_tilde : Injective (eR.functor.obj (ModuleCat.of R R)) := injective_of_equiv eR
  have hI : Injective I := Injective.of_iso (tildeSelf (R := R)) hI_tilde
  have hpb : Injective ((Scheme.Modules.pullback i).obj I) := H X Z i I
  have : (TopologicalSpace.Opens.map i.base).IsEquivalence := opensMap_isEquiv i
  have : (TopologicalSpace.Opens.map i.base).Final := inferInstance
  have : (SheafOfModules.pushforward i.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward i).IsRightAdjoint)
  have hIsoUnit : IsIso (SheafOfModules.pullbackObjUnitToUnit i.toRingCatSheafHom) :=
    isIso_pullbackObjUnitToUnit i.toRingCatSheafHom
  have hiso : (Scheme.Modules.pullback i).obj I ≅ SheafOfModules.unit Z.ringCatSheaf :=
    @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit i.toRingCatSheafHom) hIsoUnit
  have hUnitZ : Injective (SheafOfModules.unit Z.ringCatSheaf) := Injective.of_iso hiso hpb
  have hTildeS : Injective (eS.functor.obj (ModuleCat.of S S)) :=
    Injective.of_iso (tildeSelf (R := S)).symm hUnitZ
  have hModS : Injective (ModuleCat.of S S) :=
    Injective.of_iso (eS.unitIso.symm.app (ModuleCat.of S S)) (injective_of_equiv_inv eS)
  exact RingS.not_module_injective ((Module.injective_iff_injective_object S S).mpr hModS)

end OMA.S_mo_390001

theorem OMA.solution : type_of% @OMA.S_mo_390001.main := OMA.S_mo_390001.w_main
