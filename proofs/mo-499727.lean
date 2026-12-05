import OMAStatements.S_mo_499727

/-!
Disproof of MathOverflow #499727 (`OMA.S_mo_499727.main`): constructs the 8-dimensional
`ℚ`-algebra `A = ℚQ / J^2` for the quiver `1 -a-> 2 -b-> 3 -c-> 4`, `1 -d-> 3`, proves `A` is
two-sided Noetherian, constructs the finitely generated left `A`-module `M = A e1 / ℚ a` with its
4-term projective resolution `P0`, transfers `Ext2 P ≃ₗ[Aᵐᵒᵖ] Ext2 P0` via
`ProjectiveResolution.homotopyEquiv` for any projective resolution `P`, and shows
`Ext2 P0 ≃ₗ[Aᵐᵒᵖ] e1 A`, which is non-zero and projective as a right `A`-module.
-/

namespace MO499727

open CategoryTheory OMA.S_mo_499727

section QuiverAlgebra

/-- 8-dimensional radical-square-zero quiver algebra `ℚQ / J^2` with basis
`0:e1, 1:e2, 2:e3, 3:e4, 4:a, 5:b, 6:c, 7:d`. -/
structure Alg8 where
  v : Fin 8 → ℚ

private lemma Alg8.ext {x y : Alg8} (h : x.v = y.v) : x = y := by
  cases x; cases y; congr

private lemma Alg8.ext_iff {x y : Alg8} : x = y ↔ ∀ i, x.v i = y.v i :=
  ⟨fun h _ => h ▸ rfl, fun h => Alg8.ext (funext h)⟩

private def mulVec8 (x y : Fin 8 → ℚ) : Fin 8 → ℚ
  | 0 => x 0 * y 0
  | 1 => x 1 * y 1
  | 2 => x 2 * y 2
  | 3 => x 3 * y 3
  | 4 => x 1 * y 4 + x 4 * y 0
  | 5 => x 2 * y 5 + x 5 * y 1
  | 6 => x 3 * y 6 + x 6 * y 2
  | 7 => x 2 * y 7 + x 7 * y 0

instance : Zero Alg8 := ⟨⟨0⟩⟩
instance : One Alg8 := ⟨⟨![1, 1, 1, 1, 0, 0, 0, 0]⟩⟩
instance : Add Alg8 := ⟨fun x y => ⟨x.v + y.v⟩⟩
instance : Neg Alg8 := ⟨fun x => ⟨-x.v⟩⟩
instance : Sub Alg8 := ⟨fun x y => ⟨x.v - y.v⟩⟩
instance : Mul Alg8 := ⟨fun x y => ⟨mulVec8 x.v y.v⟩⟩
instance : SMul ℕ Alg8 := ⟨fun n x => ⟨n • x.v⟩⟩
instance : SMul ℤ Alg8 := ⟨fun n x => ⟨n • x.v⟩⟩
instance : SMul ℚ Alg8 := ⟨fun q x => ⟨q • x.v⟩⟩
instance : NatCast Alg8 := ⟨fun n => ⟨fun i => if i.val < 4 then (n : ℚ) else 0⟩⟩
instance : IntCast Alg8 := ⟨fun n => ⟨fun i => if i.val < 4 then (n : ℚ) else 0⟩⟩

@[simp] private lemma zero_v (i : Fin 8) : (0 : Alg8).v i = 0 := rfl
@[simp] private lemma one_v (i : Fin 8) : (1 : Alg8).v i = (![1, 1, 1, 1, 0, 0, 0, 0] : Fin 8 → ℚ) i := rfl
@[simp] private lemma add_v (x y : Alg8) (i : Fin 8) : (x + y).v i = x.v i + y.v i := rfl
@[simp] private lemma neg_v (x : Alg8) (i : Fin 8) : (-x).v i = -x.v i := rfl
@[simp] private lemma sub_v (x y : Alg8) (i : Fin 8) : (x - y).v i = x.v i - y.v i := rfl
@[simp] private lemma mul_v (x y : Alg8) (i : Fin 8) : (x * y).v i = mulVec8 x.v y.v i := rfl
@[simp] private lemma nsmul_v (n : ℕ) (x : Alg8) (i : Fin 8) : (n • x).v i = n • x.v i := rfl
@[simp] private lemma zsmul_v (n : ℤ) (x : Alg8) (i : Fin 8) : (n • x).v i = n • x.v i := rfl
@[simp] private lemma qsmul_v (q : ℚ) (x : Alg8) (i : Fin 8) : (q • x).v i = q * x.v i := rfl
@[simp] private lemma natCast_v (n : ℕ) (i : Fin 8) :
    (n : Alg8).v i = if i.val < 4 then (n : ℚ) else 0 := rfl
@[simp] private lemma intCast_v (n : ℤ) (i : Fin 8) :
    (n : Alg8).v i = if i.val < 4 then (n : ℚ) else 0 := rfl

instance : Ring Alg8 where
  add_assoc a b c := by rw [Alg8.ext_iff]; intro i; simp [add_assoc]
  zero_add a := by rw [Alg8.ext_iff]; intro i; simp
  add_zero a := by rw [Alg8.ext_iff]; intro i; simp
  sub_eq_add_neg a b := by rw [Alg8.ext_iff]; intro i; simp [sub_eq_add_neg]
  nsmul n a := n • a
  nsmul_zero a := by rw [Alg8.ext_iff]; intro i; simp
  nsmul_succ n a := by rw [Alg8.ext_iff]; intro i; simp; ring
  neg_add_cancel a := by rw [Alg8.ext_iff]; intro i; simp
  zsmul n a := n • a
  zsmul_zero' a := by rw [Alg8.ext_iff]; intro i; simp
  zsmul_succ' n a := by rw [Alg8.ext_iff]; intro i; simp [add_smul]
  zsmul_neg' n a := by rw [Alg8.ext_iff]; intro i; simp [Int.negSucc_eq]; ring
  add_comm a b := by rw [Alg8.ext_iff]; intro i; simp [add_comm]
  left_distrib a b c := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8] <;> ring
  right_distrib a b c := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8] <;> ring
  zero_mul a := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8]
  mul_zero a := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8]
  mul_assoc a b c := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8] <;> ring
  one_mul a := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8]
  mul_one a := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8]
  natCast_zero := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp
  natCast_succ n := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp
  intCast_ofNat n := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp
  intCast_negSucc n := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp

instance : Module ℚ Alg8 where
  one_smul a := by rw [Alg8.ext_iff]; intro i; simp
  mul_smul q r a := by rw [Alg8.ext_iff]; intro i; simp [mul_assoc]
  smul_zero q := by rw [Alg8.ext_iff]; intro i; simp
  smul_add q a b := by rw [Alg8.ext_iff]; intro i; simp [mul_add]
  add_smul q r a := by rw [Alg8.ext_iff]; intro i; simp [add_mul]
  zero_smul a := by rw [Alg8.ext_iff]; intro i; simp

private def ratToAlg8 : ℚ →+* Alg8 where
  toFun q := ⟨fun i => if i.val < 4 then q else 0⟩
  map_one' := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp
  map_mul' q r := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [mulVec8]
  map_zero' := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp
  map_add' q r := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp

instance : Algebra ℚ Alg8 where
  algebraMap := ratToAlg8
  commutes' q x := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [ratToAlg8, mulVec8] <;> ring
  smul_def' q x := by
    rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [ratToAlg8, mulVec8]

private def alg8LinearEquiv : Alg8 ≃ₗ[ℚ] (Fin 8 → ℚ) where
  toFun x := x.v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma alg8_noetherian_rat : IsNoetherian ℚ Alg8 := by
  have : Module.Finite ℚ Alg8 := Module.Finite.equiv alg8LinearEquiv.symm
  exact isNoetherian_of_isNoetherianRing_of_finite ℚ Alg8

private lemma alg8_noetherian_left : IsNoetherianRing Alg8 := by
  have hrat := alg8_noetherian_rat
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let g : ℕ →o Submodule ℚ Alg8 :=
    { toFun := fun n => (f n).restrictScalars ℚ
      monotone' := fun _ _ h => f.monotone h }
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian).mpr hrat g
  refine ⟨N, fun m hm => ?_⟩
  ext x
  have h := hN m hm
  exact SetLike.ext_iff.mp h x

private lemma alg8_noetherian_right : IsNoetherianRing Alg8ᵐᵒᵖ := by
  have hrat := alg8_noetherian_rat
  let e : Alg8ᵐᵒᵖ ≃ₗ[ℚ] Alg8 :=
    { toFun := MulOpposite.unop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hratOpp : IsNoetherian ℚ Alg8ᵐᵒᵖ := isNoetherian_of_linearEquiv e.symm
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let g : ℕ →o Submodule ℚ Alg8ᵐᵒᵖ :=
    { toFun := fun n => (f n).restrictScalars ℚ
      monotone' := fun _ _ h => f.monotone h }
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian).mpr hratOpp g
  refine ⟨N, fun m hm => ?_⟩
  ext x
  have h := hN m hm
  exact SetLike.ext_iff.mp h x

private def b8 (k : Fin 8) : Alg8 := ⟨fun i => if i = k then 1 else 0⟩

private lemma b8_0_mul_0 : b8 0 * b8 0 = b8 0 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_1_mul_1 : b8 1 * b8 1 = b8 1 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_2_mul_2 : b8 2 * b8 2 = b8 2 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_3_mul_3 : b8 3 * b8 3 = b8 3 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_4_mul_0 : b8 4 * b8 0 = b8 4 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_5_mul_1 : b8 5 * b8 1 = b8 5 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_6_mul_2 : b8 6 * b8 2 = b8 6 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_2_mul_7 : b8 2 * b8 7 = b8 7 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]
private lemma b8_7_mul_0 : b8 7 * b8 0 = b8 7 := by rw [Alg8.ext_iff]; intro i; fin_cases i <;> simp [b8, mulVec8]

end QuiverAlgebra

section HomotopyInvariance

private noncomputable def mapKerToExt2 {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    {P Q : ProjectiveResolution (ModuleCat.of R M)}
    (f : P.complex ⟶ Q.complex) :
    Ext2 Q →ₗ[Rᵐᵒᵖ] Ext2 P := by
  let dQ21 := precompOpp (Q.complex.d 2 1)
  let dQ32 := precompOpp (Q.complex.d 3 2)
  let dP21 := precompOpp (P.complex.d 2 1)
  let dP32 := precompOpp (P.complex.d 3 2)
  let f2 := precompOpp (f.f 2)
  have hker : ∀ φ ∈ LinearMap.ker dQ32, f2 φ ∈ LinearMap.ker dP32 := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    ext x
    have hc : f.f 2 (P.complex.d 3 2 x) = Q.complex.d 3 2 (f.f 3 x) :=
      ConcreteCategory.congr_hom (f.comm 3 2).symm x
    calc φ (f.f 2 (P.complex.d 3 2 x))
        = φ (Q.complex.d 3 2 (f.f 3 x)) := congrArg φ hc
      _ = dQ32 φ (f.f 3 x) := rfl
      _ = 0 := by rw [hφ]; rfl
  have him : ∀ ψ ∈ LinearMap.range dQ21, f2 ψ ∈ LinearMap.range dP21 := by
    rintro _ ⟨η, rfl⟩
    refine ⟨precompOpp (f.f 1) η, ?_⟩
    ext x
    exact congrArg η (ConcreteCategory.congr_hom (f.comm 2 1) x).symm
  let lift : ((Q.complex.X 2 →ₗ[R] R) ⧸ LinearMap.range dQ21) →ₗ[Rᵐᵒᵖ]
      ((P.complex.X 2 →ₗ[R] R) ⧸ LinearMap.range dP21) :=
    Submodule.liftQ dQ21.range (dP21.range.mkQ.comp f2) (by
      intro y hy
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact him y hy)
  refine lift.restrict (p := dQ32.ker.map dQ21.range.mkQ) (q := dP32.ker.map dP21.range.mkQ) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨f2 φ, hker φ hφ, rfl⟩

private noncomputable def ext2EquivOfRes {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (P Q : ProjectiveResolution (ModuleCat.of R M)) :
    Ext2 P ≃ₗ[Rᵐᵒᵖ] Ext2 Q := by
  let e := P.homotopyEquiv Q
  refine LinearEquiv.ofLinearMap (mapKerToExt2 e.inv) (mapKerToExt2 e.hom) ?_ ?_
  · ext ⟨x, hx⟩
    rcases hx with ⟨ψ, hψ, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change (precompOpp (Q.complex.d 2 1)).range.mkQ
        (precompOpp (e.inv.f 2) (precompOpp (e.hom.f 2) ψ)) =
      (precompOpp (Q.complex.d 2 1)).range.mkQ ψ
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hcomm := e.homotopyInvHomId.comm 2
    have hprev : prevD 2 e.homotopyInvHomId.hom = e.homotopyInvHomId.hom 2 3 ≫ Q.complex.d 3 2 :=
      prevD_eq e.homotopyInvHomId.hom (show (ComplexShape.down ℕ).Rel 3 2 by simp)
    have hdnext : dNext 2 e.homotopyInvHomId.hom = Q.complex.d 2 1 ≫ e.homotopyInvHomId.hom 1 2 :=
      dNext_eq e.homotopyInvHomId.hom (show (ComplexShape.down ℕ).Rel 2 1 by simp)
    rw [hprev, hdnext] at hcomm
    refine ⟨precompOpp (e.homotopyInvHomId.hom 1 2) ψ, ?_⟩
    ext y
    have hc := ConcreteCategory.congr_hom hcomm y
    have hψ0 : ψ (Q.complex.d 3 2 (e.homotopyInvHomId.hom 2 3 y)) = 0 := by
      have := LinearMap.congr_fun hψ (e.homotopyInvHomId.hom 2 3 y)
      simpa [precompOpp] using this
    have hsub := congrArg ψ hc
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_add, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, hψ0, add_zero] at hsub
    calc precompOpp (Q.complex.d 2 1) (precompOpp (e.homotopyInvHomId.hom 1 2) ψ) y
        = ψ (e.homotopyInvHomId.hom 1 2 (Q.complex.d 2 1 y)) := rfl
      _ = ψ (e.hom.f 2 (e.inv.f 2 y)) - ψ y := eq_sub_of_add_eq hsub.symm
  · ext ⟨x, hx⟩
    rcases hx with ⟨φ, hφ, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    change (precompOpp (P.complex.d 2 1)).range.mkQ
        (precompOpp (e.hom.f 2) (precompOpp (e.inv.f 2) φ)) =
      (precompOpp (P.complex.d 2 1)).range.mkQ φ
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hcomm := e.homotopyHomInvId.comm 2
    have hprev : prevD 2 e.homotopyHomInvId.hom = e.homotopyHomInvId.hom 2 3 ≫ P.complex.d 3 2 :=
      prevD_eq e.homotopyHomInvId.hom (show (ComplexShape.down ℕ).Rel 3 2 by simp)
    have hdnext : dNext 2 e.homotopyHomInvId.hom = P.complex.d 2 1 ≫ e.homotopyHomInvId.hom 1 2 :=
      dNext_eq e.homotopyHomInvId.hom (show (ComplexShape.down ℕ).Rel 2 1 by simp)
    rw [hprev, hdnext] at hcomm
    refine ⟨precompOpp (e.homotopyHomInvId.hom 1 2) φ, ?_⟩
    ext y
    have hc := ConcreteCategory.congr_hom hcomm y
    have hφ0 : φ (P.complex.d 3 2 (e.homotopyHomInvId.hom 2 3 y)) = 0 := by
      have := LinearMap.congr_fun hφ (e.homotopyHomInvId.hom 2 3 y)
      simpa [precompOpp] using this
    have hsub := congrArg φ hc
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_add, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, hφ0, add_zero] at hsub
    calc precompOpp (P.complex.d 2 1) (precompOpp (e.homotopyHomInvId.hom 1 2) φ) y
        = φ (e.homotopyHomInvId.hom 1 2 (P.complex.d 2 1 y)) := rfl
      _ = φ (e.inv.f 2 (e.hom.f 2 y)) - φ y := eq_sub_of_add_eq hsub.symm

end HomotopyInvariance

section Counterexample

private def LeftIdem (k : Fin 4) : Submodule Alg8 Alg8 where
  carrier := {x | x * b8 (Fin.castLE (by decide) k) = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x + y) * b8 _ = x + y
    rw [add_mul, hx, hy]
  smul_mem' r {x} hx := by
    change (r * x) * b8 _ = r * x
    rw [mul_assoc, hx]

private lemma leftIdem_ext {k : Fin 4} {x y : LeftIdem k} (h : ∀ i, x.1.v i = y.1.v i) : x = y :=
  Subtype.ext (Alg8.ext (funext h))

private lemma leftIdem_proj (k : Fin 4) : Module.Projective Alg8 (LeftIdem k) := by
  let ek : Fin 8 := Fin.castLE (by decide) k
  let i : LeftIdem k →ₗ[Alg8] Alg8 := (LeftIdem k).subtype
  let s : Alg8 →ₗ[Alg8] LeftIdem k :=
    { toFun := fun x => ⟨x * b8 ek, by
        change (x * b8 ek) * b8 ek = x * b8 ek
        rw [mul_assoc]
        fin_cases k
        · change x * (b8 0 * b8 0) = x * b8 0; rw [b8_0_mul_0]
        · change x * (b8 1 * b8 1) = x * b8 1; rw [b8_1_mul_1]
        · change x * (b8 2 * b8 2) = x * b8 2; rw [b8_2_mul_2]
        · change x * (b8 3 * b8 3) = x * b8 3; rw [b8_3_mul_3]⟩
      map_add' := fun x y => by apply leftIdem_ext; intro j; simp [add_mul]
      map_smul' := fun r x => by apply leftIdem_ext; intro j; simp [smul_eq_mul, mul_assoc] }
  refine Module.Projective.of_split i s ?_
  ext x
  apply Alg8.ext; funext j
  exact congrArg (fun z => z.v j) x.2

private def e1P0 : LeftIdem 0 := ⟨b8 0, b8_0_mul_0⟩
private def e2P1 : LeftIdem 1 := ⟨b8 1, b8_1_mul_1⟩
private def e3P2 : LeftIdem 2 := ⟨b8 2, b8_2_mul_2⟩
private def e4P3 : LeftIdem 3 := ⟨b8 3, b8_3_mul_3⟩
private def aP0 : LeftIdem 0 := ⟨b8 4, b8_4_mul_0⟩
private def bP1 : LeftIdem 1 := ⟨b8 5, b8_5_mul_1⟩
private def cP2 : LeftIdem 2 := ⟨b8 6, b8_6_mul_2⟩

private def MMod : Type :=
  LeftIdem 0 ⧸ Submodule.span Alg8 {aP0}

instance : AddCommGroup MMod := Submodule.Quotient.addCommGroup _
instance : Module Alg8 MMod := Submodule.Quotient.module _

private lemma mMod_finite : Module.Finite Alg8 MMod := by
  have : Module.Finite Alg8 (LeftIdem 0) := by
    have hsurj : Function.Surjective (fun x : Alg8 =>
        (⟨x * b8 0, by change (x * b8 0) * b8 0 = x * b8 0; rw [mul_assoc, b8_0_mul_0]⟩ : LeftIdem 0)) :=
      fun x => ⟨x.1, by apply leftIdem_ext; intro i; exact congrArg (fun z => z.v i) x.2⟩
    refine Module.Finite.of_surjective
      ({ toFun := fun x => ⟨x * b8 0, by change (x * b8 0) * b8 0 = x * b8 0; rw [mul_assoc, b8_0_mul_0]⟩
         map_add' := fun x y => by apply leftIdem_ext; intro j; simp [add_mul]
         map_smul' := fun r x => by apply leftIdem_ext; intro j; simp [smul_eq_mul, mul_assoc] } :
        Alg8 →ₗ[Alg8] LeftIdem 0)
      hsurj
  exact Module.Finite.quotient _ _

private def pX (n : ℕ) : ModuleCat Alg8 :=
  match n with
  | 0 => ModuleCat.of Alg8 (LeftIdem 0)
  | 1 => ModuleCat.of Alg8 (LeftIdem 1)
  | 2 => ModuleCat.of Alg8 (LeftIdem 2)
  | 3 => ModuleCat.of Alg8 (LeftIdem 3)
  | _ + 4 => ModuleCat.of Alg8 PUnit

private lemma pX_proj (n : ℕ) : Projective (pX n) := by
  rcases n with _ | _ | _ | _ | n <;> dsimp [pX]
  · exact @ModuleCat.projective_of_categoryTheory_projective Alg8 _
      (ModuleCat.of Alg8 (LeftIdem 0)) (leftIdem_proj 0)
  · exact @ModuleCat.projective_of_categoryTheory_projective Alg8 _
      (ModuleCat.of Alg8 (LeftIdem 1)) (leftIdem_proj 1)
  · exact @ModuleCat.projective_of_categoryTheory_projective Alg8 _
      (ModuleCat.of Alg8 (LeftIdem 2)) (leftIdem_proj 2)
  · exact @ModuleCat.projective_of_categoryTheory_projective Alg8 _
      (ModuleCat.of Alg8 (LeftIdem 3)) (leftIdem_proj 3)
  · exact @ModuleCat.projective_of_categoryTheory_projective Alg8 _
      (ModuleCat.of Alg8 PUnit)
      (Module.Projective.of_split (0 : PUnit →ₗ[Alg8] Alg8) (0 : Alg8 →ₗ[Alg8] PUnit) (by ext x))

private def pd0 : pX 1 ⟶ pX 0 :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨x.1 * b8 4, by
        change (x.1 * b8 4) * b8 0 = x.1 * b8 4
        rw [mul_assoc, b8_4_mul_0]⟩
      map_add' := fun x y => by apply leftIdem_ext; intro j; simp [add_mul]
      map_smul' := fun r x => by apply leftIdem_ext; intro j; simp [smul_eq_mul, mul_assoc] }

private def pd1 : pX 2 ⟶ pX 1 :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨x.1 * b8 5, by
        change (x.1 * b8 5) * b8 1 = x.1 * b8 5
        rw [mul_assoc, b8_5_mul_1]⟩
      map_add' := fun x y => by apply leftIdem_ext; intro j; simp [add_mul]
      map_smul' := fun r x => by apply leftIdem_ext; intro j; simp [smul_eq_mul, mul_assoc] }

private def pd2 : pX 3 ⟶ pX 2 :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨x.1 * b8 6, by
        change (x.1 * b8 6) * b8 2 = x.1 * b8 6
        rw [mul_assoc, b8_6_mul_2]⟩
      map_add' := fun x y => by apply leftIdem_ext; intro j; simp [add_mul]
      map_smul' := fun r x => by apply leftIdem_ext; intro j; simp [smul_eq_mul, mul_assoc] }

private def pD (n : ℕ) : pX (n + 1) ⟶ pX n :=
  match n with
  | 0 => pd0
  | 1 => pd1
  | 2 => pd2
  | _ + 3 => 0

private lemma pD_sq (n : ℕ) : pD (n + 1) ≫ pD n = 0 := by
  rcases n with _ | _ | _ | n
  · ext x; apply leftIdem_ext; intro j
    change ((x.1 * b8 5) * b8 4).v j = 0
    fin_cases j <;> simp [b8, mulVec8]
  · ext x; apply leftIdem_ext; intro j
    change ((x.1 * b8 6) * b8 5).v j = 0
    fin_cases j <;> simp [b8, mulVec8]
  · simp [pD]
  · simp [pD]

private def pComplex : ChainComplex (ModuleCat Alg8) ℕ :=
  ChainComplex.of pX pD pD_sq

private lemma leftIdem1_coords {x : Alg8} (hx : x ∈ LeftIdem 1) :
    x.v 0 = 0 ∧ x.v 2 = 0 ∧ x.v 3 = 0 ∧ x.v 4 = 0 ∧ x.v 6 = 0 ∧ x.v 7 = 0 := by
  have h := fun i => congrArg (fun z => z.v i) hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [have := h 0; have := h 2; have := h 3; have := h 4; have := h 6; have := h 7] <;>
    simpa [b8, mulVec8] using this.symm

private lemma leftIdem2_coords {x : Alg8} (hx : x ∈ LeftIdem 2) :
    x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 3 = 0 ∧ x.v 4 = 0 ∧ x.v 5 = 0 ∧ x.v 7 = 0 := by
  have h := fun i => congrArg (fun z => z.v i) hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [have := h 0; have := h 1; have := h 3; have := h 4; have := h 5; have := h 7] <;>
    simpa [b8, mulVec8] using this.symm

private lemma leftIdem3_coords {x : Alg8} (hx : x ∈ LeftIdem 3) :
    x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 2 = 0 ∧ x.v 4 = 0 ∧ x.v 5 = 0 ∧ x.v 6 = 0 ∧ x.v 7 = 0 := by
  have h := fun i => congrArg (fun z => z.v i) hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [have := h 0; have := h 1; have := h 2; have := h 4; have := h 5; have := h 6; have := h 7] <;>
    simpa [b8, mulVec8] using this.symm

private noncomputable def pPi0 : pX 0 ⟶ ModuleCat.of Alg8 MMod :=
  ModuleCat.ofHom (Submodule.span Alg8 {aP0}).mkQ

private lemma pd0_eq_smul (x : LeftIdem 1) :
    (pd0 x : LeftIdem 0) = (ratToAlg8 (x.1.v 1)) • aP0 := by
  apply leftIdem_ext; intro i
  change (x.1 * b8 4).v i = (ratToAlg8 (x.1.v 1) * aP0.1).v i
  fin_cases i <;> simp [aP0, b8, ratToAlg8, mulVec8]

private noncomputable def pPi :
    pComplex ⟶ (ChainComplex.single₀ (ModuleCat Alg8)).obj (ModuleCat.of Alg8 MMod) :=
  (ChainComplex.toSingle₀Equiv pComplex (ModuleCat.of Alg8 MMod)).symm
    ⟨pPi0, by
      ext x
      let xL : LeftIdem 1 := x
      change (Submodule.span Alg8 {aP0}).mkQ (pd0 xL) = 0
      rw [pd0_eq_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩

private lemma pComplex_exactAt_succ (n : ℕ) : pComplex.ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rcases n with _ | _ | _ | n
  · intro x hx
    let xL : LeftIdem 1 := x
    have hx1 : xL.1.v 1 = 0 := by
      have := congrArg (fun z : LeftIdem 0 => z.1.v 4) hx
      change (xL.1 * b8 4).v 4 = 0 at this
      simpa [b8, mulVec8] using this
    have hxc := leftIdem1_coords xL.2
    refine ⟨⟨ratToAlg8 (xL.1.v 5) * b8 2, by
      change (ratToAlg8 (xL.1.v 5) * b8 2) * b8 2 = ratToAlg8 (xL.1.v 5) * b8 2
      rw [mul_assoc, b8_2_mul_2]⟩, ?_⟩
    apply leftIdem_ext; intro i
    change ((ratToAlg8 (xL.1.v 5) * b8 2) * b8 5).v i = xL.1.v i
    fin_cases i <;> simp [ratToAlg8, b8, mulVec8, hx1, hxc.1, hxc.2.1, hxc.2.2.1,
      hxc.2.2.2.1, hxc.2.2.2.2.1, hxc.2.2.2.2.2]
  · intro x hx
    let xL : LeftIdem 2 := x
    have hx2 : xL.1.v 2 = 0 := by
      have := congrArg (fun z : LeftIdem 1 => z.1.v 5) hx
      change (xL.1 * b8 5).v 5 = 0 at this
      simpa [b8, mulVec8] using this
    have hxc := leftIdem2_coords xL.2
    refine ⟨⟨ratToAlg8 (xL.1.v 6) * b8 3, by
      change (ratToAlg8 (xL.1.v 6) * b8 3) * b8 3 = ratToAlg8 (xL.1.v 6) * b8 3
      rw [mul_assoc, b8_3_mul_3]⟩, ?_⟩
    apply leftIdem_ext; intro i
    change ((ratToAlg8 (xL.1.v 6) * b8 3) * b8 6).v i = xL.1.v i
    fin_cases i <;> simp [ratToAlg8, b8, mulVec8, hx2, hxc.1, hxc.2.1, hxc.2.2.1,
      hxc.2.2.2.1, hxc.2.2.2.2.1, hxc.2.2.2.2.2]
  · intro x hx
    let xL : LeftIdem 3 := x
    have hx3 : xL.1.v 3 = 0 := by
      have := congrArg (fun z : LeftIdem 2 => z.1.v 6) hx
      change (xL.1 * b8 6).v 6 = 0 at this
      simpa [b8, mulVec8] using this
    have hxc := leftIdem3_coords xL.2
    refine ⟨0, ?_⟩
    apply leftIdem_ext; intro i
    change (0 : LeftIdem 3).1.v i = xL.1.v i
    fin_cases i <;> simp [hx3, hxc.1, hxc.2.1, hxc.2.2.1, hxc.2.2.2.1,
      hxc.2.2.2.2.1, hxc.2.2.2.2.2.1, hxc.2.2.2.2.2.2]
  · intro x _
    refine ⟨0, ?_⟩
    dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', pComplex, pX]
    exact Subsingleton.elim _ _

private lemma pPi_quasiIsoAt_zero : QuasiIsoAt pPi 0 := by
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
  · constructor
    · rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      let xL : LeftIdem 0 := x
      have hx' : (Submodule.span Alg8 {aP0}).mkQ xL = 0 := hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_span_singleton] at hx'
      rcases hx' with ⟨r, hr⟩
      let e2 : (pComplex.sc' 1 0 0).X₁ := e2P1
      refine ⟨r • e2, ?_⟩
      apply leftIdem_ext; intro i
      have h0 : e2P1.1 * b8 4 = aP0.1 := by
        apply Alg8.ext; funext j; fin_cases j <;> simp [e2P1, aP0, b8, mulVec8]
      change ((r * e2P1.1) * b8 4).v i = xL.1.v i
      rw [mul_assoc, h0]
      exact congrArg (fun z : LeftIdem 0 => z.1.v i) hr
    · rw [ModuleCat.epi_iff_surjective]
      change Function.Surjective (Submodule.span Alg8 {aP0}).mkQ
      exact (Submodule.span Alg8 {aP0}).mkQ_surjective
  all_goals rfl

private noncomputable def pRes : ProjectiveResolution (ModuleCat.of Alg8 MMod) where
  complex := pComplex
  projective := pX_proj
  π := pPi
  quasiIso := QuasiIso.mk fun i => by
    cases i with
    | zero => exact pPi_quasiIsoAt_zero
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' pPi (n + 1)
        (ChainComplex.exactAt_succ_single_obj _ _)]
      exact pComplex_exactAt_succ n

private def RightIdem0 : Submodule Alg8ᵐᵒᵖ Alg8 where
  carrier := {x | b8 0 * x = x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change b8 0 * (x + y) = x + y
    rw [mul_add, hx, hy]
  smul_mem' r {x} hx := by
    change b8 0 * (x * r.unop) = x * r.unop
    rw [← mul_assoc, hx]

private lemma rightIdem0_ext {x y : RightIdem0} (h : ∀ i, x.1.v i = y.1.v i) : x = y :=
  Subtype.ext (Alg8.ext (funext h))

private lemma rightIdem0_proj : Module.Projective Alg8ᵐᵒᵖ RightIdem0 := by
  let oppEquiv : Alg8 ≃ₗ[Alg8ᵐᵒᵖ] Alg8ᵐᵒᵖ :=
    { toFun := MulOpposite.op
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change MulOpposite.op (x * r.unop) = r • MulOpposite.op x
        rfl
      invFun := MulOpposite.unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Module.Projective Alg8ᵐᵒᵖ Alg8 := Module.Projective.of_equiv oppEquiv.symm
  let i : RightIdem0 →ₗ[Alg8ᵐᵒᵖ] Alg8 := RightIdem0.subtype
  let s : Alg8 →ₗ[Alg8ᵐᵒᵖ] RightIdem0 :=
    { toFun := fun x => ⟨b8 0 * x, by
        change b8 0 * (b8 0 * x) = b8 0 * x
        rw [← mul_assoc, b8_0_mul_0]⟩
      map_add' := fun x y => by apply rightIdem0_ext; intro j; simp [mul_add]
      map_smul' := fun r x => by
        apply rightIdem0_ext; intro j
        change (b8 0 * (x * r.unop)).v j = ((b8 0 * x) * r.unop).v j
        rw [mul_assoc] }
  refine Module.Projective.of_split i s ?_
  ext x
  apply Alg8.ext; funext j
  exact congrArg (fun z => z.v j) x.2

private lemma pRes_d21_e3 : (pRes.complex.d 2 1 e3P2 : LeftIdem 1) = bP1 := by
  apply leftIdem_ext; intro i
  change (e3P2.1 * b8 5).v i = bP1.1.v i
  fin_cases i <;> simp [e3P2, bP1, b8, mulVec8]

private lemma pRes_d32_e4 : (pRes.complex.d 3 2 e4P3 : LeftIdem 2) = cP2 := by
  apply leftIdem_ext; intro i
  change (e4P3.1 * b8 6).v i = cP2.1.v i
  fin_cases i <;> simp [e4P3, cP2, b8, mulVec8]

private lemma range_d21_v7_zero (η : pRes.complex.X 1 →ₗ[Alg8] Alg8) :
    ((precompOpp (pRes.complex.d 2 1) η) e3P2).v 7 = 0 := by
  let e2 : pRes.complex.X 1 := e2P1
  let b1 : pRes.complex.X 1 := bP1
  have hmulL : bP1 = b8 5 • e2P1 := by
    apply leftIdem_ext; intro i; fin_cases i <;> simp [bP1, e2P1, b8, mulVec8]
  have hmul : b1 = b8 5 • e2 := hmulL
  have hd : pRes.complex.d 2 1 e3P2 = b1 := pRes_d21_e3
  change (η (pRes.complex.d 2 1 e3P2)).v 7 = 0
  rw [hd, hmul, η.map_smul]
  have hv7 : (b8 5 * η e2).v 7 = 0 := by simp [b8, mulVec8]
  exact hv7

private lemma ext2_well_defined {φ₁ φ₂ : pRes.complex.X 2 →ₗ[Alg8] Alg8}
    (hq : (precompOpp (pRes.complex.d 2 1)).range.mkQ φ₁ =
      (precompOpp (pRes.complex.d 2 1)).range.mkQ φ₂) :
    (φ₁ e3P2).v 7 = (φ₂ e3P2).v 7 := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq
  rcases hq with ⟨η, hη⟩
  have hdiff : (φ₁ e3P2).v 7 - (φ₂ e3P2).v 7 = 0 := by
    change ((φ₁ - φ₂) e3P2).v 7 = 0
    rw [← hη]
    exact range_d21_v7_zero η
  exact sub_eq_zero.mp hdiff

private lemma ker_d32_v2_zero {φ : pRes.complex.X 2 →ₗ[Alg8] Alg8}
    (hφ : φ ∈ LinearMap.ker (precompOpp (pRes.complex.d 3 2))) :
    (φ e3P2).v 2 = 0 := by
  have hg := LinearMap.congr_fun hφ e4P3
  let e3 : pRes.complex.X 2 := e3P2
  let c2 : pRes.complex.X 2 := cP2
  have hd : pRes.complex.d 3 2 e4P3 = c2 := pRes_d32_e4
  have hg6 : φ c2 = 0 := by
    change φ (pRes.complex.d 3 2 e4P3) = 0 at hg
    rwa [hd] at hg
  have hmulL : cP2 = b8 6 • e3P2 := by
    apply leftIdem_ext; intro i; fin_cases i <;> simp [cP2, e3P2, b8, mulVec8]
  have hmul : c2 = b8 6 • e3 := hmulL
  have h0 : b8 6 * φ e3 = 0 := by
    rw [← smul_eq_mul, ← φ.map_smul, ← hmul, hg6]
  simpa [e3, b8, mulVec8] using congrArg (fun z : Alg8 => z.v 6) h0

private noncomputable def ext2ToRightIdem0 : Ext2 pRes →ₗ[Alg8ᵐᵒᵖ] RightIdem0 where
  toFun x :=
    ⟨((Classical.choose x.2 e3P2).v 7) • b8 0, by
      change b8 0 * (((Classical.choose x.2 e3P2).v 7) • b8 0) = ((Classical.choose x.2 e3P2).v 7) • b8 0
      apply Alg8.ext; funext i; fin_cases i <;> simp [b8, mulVec8]⟩
  map_add' x y := by
    let φx := Classical.choose x.2
    let hφx := Classical.choose_spec x.2
    let φy := Classical.choose y.2
    let hφy := Classical.choose_spec y.2
    let φxy := Classical.choose (x + y).2
    let hφxy := Classical.choose_spec (x + y).2
    have hq : (precompOpp (pRes.complex.d 2 1)).range.mkQ φxy =
        (precompOpp (pRes.complex.d 2 1)).range.mkQ (φx + φy) := by
      rw [hφxy.2, Submodule.coe_add, ← hφx.2, ← hφy.2, ← map_add]
    have hv := ext2_well_defined hq
    have hadd7 : ((φx + φy) e3P2).v 7 = (φx e3P2).v 7 + (φy e3P2).v 7 := rfl
    apply rightIdem0_ext; intro i
    change ((φxy e3P2).v 7 • b8 0).v i = ((φx e3P2).v 7 • b8 0 + (φy e3P2).v 7 • b8 0).v i
    rw [hv, hadd7]
    fin_cases i <;> (simp [b8]; try ring)
  map_smul' r x := by
    let φ := Classical.choose x.2
    let hφ := Classical.choose_spec x.2
    let φr := Classical.choose (r • x).2
    let hφr := Classical.choose_spec (r • x).2
    have hq : (precompOpp (pRes.complex.d 2 1)).range.mkQ φr =
        (precompOpp (pRes.complex.d 2 1)).range.mkQ (r • φ) := by
      rw [hφr.2, SetLike.val_smul, map_smul, hφ.2]
    have hv := ext2_well_defined hq
    have hker : (φ e3P2).v 2 = 0 := ker_d32_v2_zero hφ.1
    have hsmul7 : ((r • φ) e3P2).v 7 = (φ e3P2).v 7 * r.unop.v 0 := by
      change (φ e3P2 * r.unop).v 7 = (φ e3P2).v 7 * r.unop.v 0
      simp [mulVec8, hker]
    apply rightIdem0_ext; intro i
    change ((φr e3P2).v 7 • b8 0).v i = ((r • ((φ e3P2).v 7 • b8 0))).v i
    rw [hv, hsmul7]
    fin_cases i <;> (simp [b8, mulVec8]; try ring)

private noncomputable def gOfY (y : RightIdem0) : pRes.complex.X 2 →ₗ[Alg8] Alg8 where
  toFun x := x.1 * (y.1.v 0 • b8 7)
  map_add' a b := by
    apply Alg8.ext; funext i
    change ((a.1 + b.1) * (y.1.v 0 • b8 7)).v i = (a.1 * (y.1.v 0 • b8 7) + b.1 * (y.1.v 0 • b8 7)).v i
    rw [add_mul]
  map_smul' r a := by
    apply Alg8.ext; funext i
    change ((r * a.1) * (y.1.v 0 • b8 7)).v i = (r * (a.1 * (y.1.v 0 • b8 7))).v i
    rw [mul_assoc]

private lemma gOfY_ker (y : RightIdem0) :
    gOfY y ∈ LinearMap.ker (precompOpp (pRes.complex.d 3 2)) := by
  rw [LinearMap.mem_ker]
  ext x
  apply Alg8.ext; funext i
  change ((x.1 * b8 6) * (y.1.v 0 • b8 7)).v i = 0
  fin_cases i <;> simp [b8, mulVec8]

private noncomputable def rightIdem0ToExt2 : RightIdem0 →ₗ[Alg8ᵐᵒᵖ] Ext2 pRes where
  toFun y := ⟨(precompOpp (pRes.complex.d 2 1)).range.mkQ (gOfY y), ⟨gOfY y, gOfY_ker y, rfl⟩⟩
  map_add' y1 y2 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.mkQ_apply, ← Submodule.Quotient.mk_add]
    congr 1
    ext x
    apply Alg8.ext; funext i
    fin_cases i <;> (simp [gOfY, b8, mulVec8]; try ring)
  map_smul' r y := by
    apply Subtype.ext
    simp only [SetLike.val_smul, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    ext x
    apply Alg8.ext; funext i
    fin_cases i <;> (simp [gOfY, b8, mulVec8]; try ring)

private noncomputable def ext2P0EquivRightIdem0 : Ext2 pRes ≃ₗ[Alg8ᵐᵒᵖ] RightIdem0 := by
  refine LinearEquiv.ofLinearMap ext2ToRightIdem0 rightIdem0ToExt2 ?_ ?_
  · ext y
    apply Alg8.ext; funext i
    let φ := Classical.choose (rightIdem0ToExt2 y).2
    let hφ := Classical.choose_spec (rightIdem0ToExt2 y).2
    have hv := ext2_well_defined hφ.2
    have hyc : ∀ j : Fin 8, j ≠ 0 → y.1.v j = 0 := by
      intro j hj
      have hy := congrArg (fun z : Alg8 => z.v j) y.2
      fin_cases j <;> (try contradiction) <;> simpa [b8, mulVec8] using hy.symm
    change ((φ e3P2).v 7 • b8 0).v i = y.1.v i
    rw [hv]
    fin_cases i
    · simp [gOfY, e3P2, b8, mulVec8]
    · simp [b8]; exact (hyc 1 (by decide)).symm
    · simp [b8]; exact (hyc 2 (by decide)).symm
    · simp [b8]; exact (hyc 3 (by decide)).symm
    · simp [b8]; exact (hyc 4 (by decide)).symm
    · simp [b8]; exact (hyc 5 (by decide)).symm
    · simp [b8]; exact (hyc 6 (by decide)).symm
    · simp [b8]; exact (hyc 7 (by decide)).symm
  · ext ⟨x, hx⟩
    rcases hx with ⟨φ, hφ, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    let d21 := precompOpp (pRes.complex.d 2 1)
    let xElt : Ext2 pRes := ⟨d21.range.mkQ φ, ⟨φ, hφ, rfl⟩⟩
    let φ0 := Classical.choose xElt.2
    have hφ0 := Classical.choose_spec xElt.2
    have hv7 := ext2_well_defined hφ0.2
    let u := φ e3P2
    have hu_eq : u = b8 2 * u := by
      have hmul : e3P2 = b8 2 • e3P2 := by
        apply leftIdem_ext; intro i; fin_cases i <;> simp [e3P2, b8, mulVec8]
      calc u = φ (b8 2 • e3P2) := by rw [← hmul]
        _ = b8 2 * u := φ.map_smul _ _
    have hu_c : u.v 0 = 0 ∧ u.v 1 = 0 ∧ u.v 3 = 0 ∧ u.v 4 = 0 ∧ u.v 6 = 0 := by
      have h := fun i => congrArg (fun z => z.v i) hu_eq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [have := h 0; have := h 1; have := h 3; have := h 4; have := h 6] <;>
        simpa [b8, mulVec8] using this
    have hu2 : u.v 2 = 0 := ker_d32_v2_zero hφ
    let y : RightIdem0 := ext2ToRightIdem0 xElt
    have hy0 : y.1.v 0 = u.v 7 := by
      change ((φ0 e3P2).v 7 • b8 0).v 0 = u.v 7
      rw [hv7]; simp [b8, u]
    change d21.range.mkQ (gOfY y) = d21.range.mkQ φ
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    let η : pRes.complex.X 1 →ₗ[Alg8] Alg8 :=
      { toFun := fun z => z.1 * ((-u.v 5) • b8 1)
        map_add' := fun a b => by
          apply Alg8.ext; funext i
          change ((a.1 + b.1) * _).v i = (a.1 * _ + b.1 * _).v i
          rw [add_mul]
        map_smul' := fun r a => by
          apply Alg8.ext; funext i
          change ((r * a.1) * _).v i = (r * (a.1 * _)).v i
          rw [mul_assoc] }
    refine ⟨η, ?_⟩
    ext x
    apply Alg8.ext; funext i
    let xL : LeftIdem 2 := x
    have hxc := leftIdem2_coords xL.2
    let c := ratToAlg8 (xL.1.v 2)
    let d := ratToAlg8 (xL.1.v 6)
    let e3 : pRes.complex.X 2 := e3P2
    let c2 : pRes.complex.X 2 := cP2
    have hx_decompL : xL = c • e3P2 + d • cP2 := by
      apply leftIdem_ext; intro j
      fin_cases j <;> simp [e3P2, cP2, c, d, ratToAlg8, b8, mulVec8, hxc.1, hxc.2.1,
        hxc.2.2.1, hxc.2.2.2.1, hxc.2.2.2.2.1, hxc.2.2.2.2.2]
    have hx_decomp : x = c • e3 + d • c2 := hx_decompL
    have hφ6 : φ c2 = 0 := by
      have hg := LinearMap.congr_fun hφ e4P3
      change φ (pRes.complex.d 3 2 e4P3) = 0 at hg
      rwa [pRes_d32_e4] at hg
    have hφx : φ x = c * u := by
      calc φ x = φ (c • e3 + d • c2) := congrArg φ hx_decomp
        _ = c • φ e3 + d • φ c2 := by rw [φ.map_add, φ.map_smul, φ.map_smul]
        _ = c * u := by rw [hφ6, smul_zero, add_zero, smul_eq_mul]
    have hL : (d21 η x).v i = ((xL.1 * b8 5) * ((-u.v 5) • b8 1)).v i := rfl
    have hR : ((gOfY y - φ) x).v i = (xL.1 * (y.1.v 0 • b8 7) - c * u).v i := by
      change (xL.1 * (y.1.v 0 • b8 7) - φ x).v i = _
      rw [hφx]
    rw [hL, hR]
    fin_cases i <;> (simp [c, ratToAlg8, b8, mulVec8, hy0, hu_c.1, hu_c.2.1, hu2,
      hu_c.2.2.1, hu_c.2.2.2.1, hu_c.2.2.2.2, hxc.1, hxc.2.1, hxc.2.2.1,
      hxc.2.2.2.1, hxc.2.2.2.2.1, hxc.2.2.2.2.2]; try ring)

private lemma rightIdem0_nontrivial : Nontrivial RightIdem0 :=
  ⟨⟨⟨b8 0, b8_0_mul_0⟩, 0, fun h => by
    have := congrArg (fun z : RightIdem0 => z.1.v 0) h
    simp [b8] at this⟩⟩

theorem disproof_aux :
    ¬ (∀ (R : Type) [Ring R], IsNoetherianRing R → IsNoetherianRing Rᵐᵒᵖ →
      ∀ (M : Type) [AddCommGroup M] [Module R M], Module.Finite R M →
      ∃ P : ProjectiveResolution (ModuleCat.of R M),
        ¬ (Nontrivial (Ext2 P) ∧ Module.Projective Rᵐᵒᵖ (Ext2 P))) := by
  push Not
  refine ⟨Alg8, inferInstance, alg8_noetherian_left, alg8_noetherian_right,
    MMod, inferInstance, inferInstance, mMod_finite, fun P => ?_⟩
  let e : Ext2 P ≃ₗ[Alg8ᵐᵒᵖ] RightIdem0 := (ext2EquivOfRes P pRes).trans ext2P0EquivRightIdem0
  have : Nontrivial (Ext2 P) :=
    ⟨⟨e.symm ⟨b8 0, b8_0_mul_0⟩, e.symm 0, fun h => by
      have h0 : (⟨b8 0, b8_0_mul_0⟩ : RightIdem0) = 0 := e.symm.injective h
      have hv := congrArg (fun z : RightIdem0 => z.1.v 0) h0
      simp [b8] at hv⟩⟩
  have := rightIdem0_proj
  exact ⟨inferInstance, Module.Projective.of_equiv e.symm⟩

end Counterexample

end MO499727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499727.main) :=
  MO499727.disproof_aux
