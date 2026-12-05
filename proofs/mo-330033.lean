import OMAStatements.S_mo_330033

open OMA.S_mo_330033

section MO330033

/-! ### Part 1: Explicit algebras `B` (dim 7), `C` (dim 5), and `Alg = B × C` (dim 12) -/

private structure B where
  e1 : ℚ
  e2 : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  ab : ℚ
  c2 : ℚ

private lemma B.ext {x y : B} (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2) (h3 : x.a = y.a)
    (h4 : x.b = y.b) (h5 : x.c = y.c) (h6 : x.ab = y.ab) (h7 : x.c2 = y.c2) : x = y := by
  cases x; cases y; congr

private instance : Zero B := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
private instance : One B := ⟨⟨1, 1, 0, 0, 0, 0, 0⟩⟩
private instance : Add B :=
  ⟨fun x y => ⟨x.e1 + y.e1, x.e2 + y.e2, x.a + y.a, x.b + y.b, x.c + y.c, x.ab + y.ab, x.c2 + y.c2⟩⟩
private instance : Neg B :=
  ⟨fun x => ⟨-x.e1, -x.e2, -x.a, -x.b, -x.c, -x.ab, -x.c2⟩⟩
private instance : Sub B :=
  ⟨fun x y => ⟨x.e1 - y.e1, x.e2 - y.e2, x.a - y.a, x.b - y.b, x.c - y.c, x.ab - y.ab, x.c2 - y.c2⟩⟩
private instance : SMul ℚ B :=
  ⟨fun q x => ⟨q * x.e1, q * x.e2, q * x.a, q * x.b, q * x.c, q * x.ab, q * x.c2⟩⟩
private instance : Mul B :=
  ⟨fun x y =>
    ⟨x.e1 * y.e1,
     x.e2 * y.e2,
     x.e1 * y.a + x.a * y.e2,
     x.e2 * y.b + x.b * y.e1,
     x.e2 * y.c + x.c * y.e2,
     x.e1 * y.ab + x.ab * y.e1 + x.a * y.b,
     x.e2 * y.c2 + x.c2 * y.e2 + x.b * y.a + x.c * y.c⟩⟩

@[local simp] private lemma B.zero_e1 : (0 : B).e1 = 0 := rfl
@[local simp] private lemma B.zero_e2 : (0 : B).e2 = 0 := rfl
@[local simp] private lemma B.zero_a : (0 : B).a = 0 := rfl
@[local simp] private lemma B.zero_b : (0 : B).b = 0 := rfl
@[local simp] private lemma B.zero_c : (0 : B).c = 0 := rfl
@[local simp] private lemma B.zero_ab : (0 : B).ab = 0 := rfl
@[local simp] private lemma B.zero_c2 : (0 : B).c2 = 0 := rfl
@[local simp] private lemma B.one_e1 : (1 : B).e1 = 1 := rfl
@[local simp] private lemma B.one_e2 : (1 : B).e2 = 1 := rfl
@[local simp] private lemma B.one_a : (1 : B).a = 0 := rfl
@[local simp] private lemma B.one_b : (1 : B).b = 0 := rfl
@[local simp] private lemma B.one_c : (1 : B).c = 0 := rfl
@[local simp] private lemma B.one_ab : (1 : B).ab = 0 := rfl
@[local simp] private lemma B.one_c2 : (1 : B).c2 = 0 := rfl
@[local simp] private lemma B.add_e1 (x y : B) : (x + y).e1 = x.e1 + y.e1 := rfl
@[local simp] private lemma B.add_e2 (x y : B) : (x + y).e2 = x.e2 + y.e2 := rfl
@[local simp] private lemma B.add_a (x y : B) : (x + y).a = x.a + y.a := rfl
@[local simp] private lemma B.add_b (x y : B) : (x + y).b = x.b + y.b := rfl
@[local simp] private lemma B.add_c (x y : B) : (x + y).c = x.c + y.c := rfl
@[local simp] private lemma B.add_ab (x y : B) : (x + y).ab = x.ab + y.ab := rfl
@[local simp] private lemma B.add_c2 (x y : B) : (x + y).c2 = x.c2 + y.c2 := rfl
@[local simp] private lemma B.neg_e1 (x : B) : (-x).e1 = -x.e1 := rfl
@[local simp] private lemma B.neg_e2 (x : B) : (-x).e2 = -x.e2 := rfl
@[local simp] private lemma B.neg_a (x : B) : (-x).a = -x.a := rfl
@[local simp] private lemma B.neg_b (x : B) : (-x).b = -x.b := rfl
@[local simp] private lemma B.neg_c (x : B) : (-x).c = -x.c := rfl
@[local simp] private lemma B.neg_ab (x : B) : (-x).ab = -x.ab := rfl
@[local simp] private lemma B.neg_c2 (x : B) : (-x).c2 = -x.c2 := rfl
@[local simp] private lemma B.sub_e1 (x y : B) : (x - y).e1 = x.e1 - y.e1 := rfl
@[local simp] private lemma B.sub_e2 (x y : B) : (x - y).e2 = x.e2 - y.e2 := rfl
@[local simp] private lemma B.sub_a (x y : B) : (x - y).a = x.a - y.a := rfl
@[local simp] private lemma B.sub_b (x y : B) : (x - y).b = x.b - y.b := rfl
@[local simp] private lemma B.sub_c (x y : B) : (x - y).c = x.c - y.c := rfl
@[local simp] private lemma B.sub_ab (x y : B) : (x - y).ab = x.ab - y.ab := rfl
@[local simp] private lemma B.sub_c2 (x y : B) : (x - y).c2 = x.c2 - y.c2 := rfl
@[local simp] private lemma B.smul_e1 (q : ℚ) (x : B) : (q • x).e1 = q * x.e1 := rfl
@[local simp] private lemma B.smul_e2 (q : ℚ) (x : B) : (q • x).e2 = q * x.e2 := rfl
@[local simp] private lemma B.smul_a (q : ℚ) (x : B) : (q • x).a = q * x.a := rfl
@[local simp] private lemma B.smul_b (q : ℚ) (x : B) : (q • x).b = q * x.b := rfl
@[local simp] private lemma B.smul_c (q : ℚ) (x : B) : (q • x).c = q * x.c := rfl
@[local simp] private lemma B.smul_ab (q : ℚ) (x : B) : (q • x).ab = q * x.ab := rfl
@[local simp] private lemma B.smul_c2 (q : ℚ) (x : B) : (q • x).c2 = q * x.c2 := rfl
@[local simp] private lemma B.mul_e1 (x y : B) : (x * y).e1 = x.e1 * y.e1 := rfl
@[local simp] private lemma B.mul_e2 (x y : B) : (x * y).e2 = x.e2 * y.e2 := rfl
@[local simp] private lemma B.mul_a (x y : B) : (x * y).a = x.e1 * y.a + x.a * y.e2 := rfl
@[local simp] private lemma B.mul_b (x y : B) : (x * y).b = x.e2 * y.b + x.b * y.e1 := rfl
@[local simp] private lemma B.mul_c (x y : B) : (x * y).c = x.e2 * y.c + x.c * y.e2 := rfl
@[local simp] private lemma B.mul_ab (x y : B) : (x * y).ab = x.e1 * y.ab + x.ab * y.e1 + x.a * y.b := rfl
@[local simp] private lemma B.mul_c2 (x y : B) : (x * y).c2 = x.e2 * y.c2 + x.c2 * y.e2 + x.b * y.a + x.c * y.c := rfl

private instance : Ring B where
  add_assoc x y z := by apply B.ext <;> simp [add_assoc]
  zero_add x := by apply B.ext <;> simp
  add_zero x := by apply B.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply B.ext <;> simp
  add_comm x y := by apply B.ext <;> simp [add_comm]
  sub_eq_add_neg x y := by apply B.ext <;> simp [sub_eq_add_neg]
  left_distrib x y z := by apply B.ext <;> simp <;> ring
  right_distrib x y z := by apply B.ext <;> simp <;> ring
  zero_mul x := by apply B.ext <;> simp
  mul_zero x := by apply B.ext <;> simp
  mul_assoc x y z := by apply B.ext <;> simp <;> ring
  one_mul x := by apply B.ext <;> simp
  mul_one x := by apply B.ext <;> simp

private instance : Algebra ℚ B where
  algebraMap :=
    { toFun := fun q => ⟨q, q, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by apply B.ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by apply B.ext <;> simp }
  commutes' r x := by apply B.ext <;> simp <;> ring
  smul_def' r x := by apply B.ext <;> simp

@[local simp] private lemma B.algMap_e1 (q : ℚ) : (algebraMap ℚ B q).e1 = q := rfl
@[local simp] private lemma B.algMap_e2 (q : ℚ) : (algebraMap ℚ B q).e2 = q := rfl
@[local simp] private lemma B.algMap_a (q : ℚ) : (algebraMap ℚ B q).a = 0 := rfl
@[local simp] private lemma B.algMap_b (q : ℚ) : (algebraMap ℚ B q).b = 0 := rfl
@[local simp] private lemma B.algMap_c (q : ℚ) : (algebraMap ℚ B q).c = 0 := rfl
@[local simp] private lemma B.algMap_ab (q : ℚ) : (algebraMap ℚ B q).ab = 0 := rfl
@[local simp] private lemma B.algMap_c2 (q : ℚ) : (algebraMap ℚ B q).c2 = 0 := rfl

private def bEquivFin : B ≃ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x := ![x.e1, x.e2, x.a, x.b, x.c, x.ab, x.c2]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6⟩
  left_inv x := by apply B.ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' q x := by ext i; fin_cases i <;> rfl

private instance : Module.Finite ℚ B :=
  Module.Finite.equiv bEquivFin.symm

private structure C where
  e3 : ℚ
  e4 : ℚ
  e5 : ℚ
  u : ℚ
  v : ℚ

private lemma C.ext {x y : C} (h1 : x.e3 = y.e3) (h2 : x.e4 = y.e4) (h3 : x.e5 = y.e5)
    (h4 : x.u = y.u) (h5 : x.v = y.v) : x = y := by
  cases x; cases y; congr

private instance : Zero C := ⟨⟨0, 0, 0, 0, 0⟩⟩
private instance : One C := ⟨⟨1, 1, 1, 0, 0⟩⟩
private instance : Add C :=
  ⟨fun x y => ⟨x.e3 + y.e3, x.e4 + y.e4, x.e5 + y.e5, x.u + y.u, x.v + y.v⟩⟩
private instance : Neg C :=
  ⟨fun x => ⟨-x.e3, -x.e4, -x.e5, -x.u, -x.v⟩⟩
private instance : Sub C :=
  ⟨fun x y => ⟨x.e3 - y.e3, x.e4 - y.e4, x.e5 - y.e5, x.u - y.u, x.v - y.v⟩⟩
private instance : SMul ℚ C :=
  ⟨fun q x => ⟨q * x.e3, q * x.e4, q * x.e5, q * x.u, q * x.v⟩⟩
private instance : Mul C :=
  ⟨fun x y =>
    ⟨x.e3 * y.e3,
     x.e4 * y.e4,
     x.e5 * y.e5,
     x.e3 * y.u + x.u * y.e4,
     x.e4 * y.v + x.v * y.e5⟩⟩

@[local simp] private lemma C.zero_e3 : (0 : C).e3 = 0 := rfl
@[local simp] private lemma C.zero_e4 : (0 : C).e4 = 0 := rfl
@[local simp] private lemma C.zero_e5 : (0 : C).e5 = 0 := rfl
@[local simp] private lemma C.zero_u : (0 : C).u = 0 := rfl
@[local simp] private lemma C.zero_v : (0 : C).v = 0 := rfl
@[local simp] private lemma C.one_e3 : (1 : C).e3 = 1 := rfl
@[local simp] private lemma C.one_e4 : (1 : C).e4 = 1 := rfl
@[local simp] private lemma C.one_e5 : (1 : C).e5 = 1 := rfl
@[local simp] private lemma C.one_u : (1 : C).u = 0 := rfl
@[local simp] private lemma C.one_v : (1 : C).v = 0 := rfl
@[local simp] private lemma C.add_e3 (x y : C) : (x + y).e3 = x.e3 + y.e3 := rfl
@[local simp] private lemma C.add_e4 (x y : C) : (x + y).e4 = x.e4 + y.e4 := rfl
@[local simp] private lemma C.add_e5 (x y : C) : (x + y).e5 = x.e5 + y.e5 := rfl
@[local simp] private lemma C.add_u (x y : C) : (x + y).u = x.u + y.u := rfl
@[local simp] private lemma C.add_v (x y : C) : (x + y).v = x.v + y.v := rfl
@[local simp] private lemma C.neg_e3 (x : C) : (-x).e3 = -x.e3 := rfl
@[local simp] private lemma C.neg_e4 (x : C) : (-x).e4 = -x.e4 := rfl
@[local simp] private lemma C.neg_e5 (x : C) : (-x).e5 = -x.e5 := rfl
@[local simp] private lemma C.neg_u (x : C) : (-x).u = -x.u := rfl
@[local simp] private lemma C.neg_v (x : C) : (-x).v = -x.v := rfl
@[local simp] private lemma C.sub_e3 (x y : C) : (x - y).e3 = x.e3 - y.e3 := rfl
@[local simp] private lemma C.sub_e4 (x y : C) : (x - y).e4 = x.e4 - y.e4 := rfl
@[local simp] private lemma C.sub_e5 (x y : C) : (x - y).e5 = x.e5 - y.e5 := rfl
@[local simp] private lemma C.sub_u (x y : C) : (x - y).u = x.u - y.u := rfl
@[local simp] private lemma C.sub_v (x y : C) : (x - y).v = x.v - y.v := rfl
@[local simp] private lemma C.smul_e3 (q : ℚ) (x : C) : (q • x).e3 = q * x.e3 := rfl
@[local simp] private lemma C.smul_e4 (q : ℚ) (x : C) : (q • x).e4 = q * x.e4 := rfl
@[local simp] private lemma C.smul_e5 (q : ℚ) (x : C) : (q • x).e5 = q * x.e5 := rfl
@[local simp] private lemma C.smul_u (q : ℚ) (x : C) : (q • x).u = q * x.u := rfl
@[local simp] private lemma C.smul_v (q : ℚ) (x : C) : (q • x).v = q * x.v := rfl
@[local simp] private lemma C.mul_e3 (x y : C) : (x * y).e3 = x.e3 * y.e3 := rfl
@[local simp] private lemma C.mul_e4 (x y : C) : (x * y).e4 = x.e4 * y.e4 := rfl
@[local simp] private lemma C.mul_e5 (x y : C) : (x * y).e5 = x.e5 * y.e5 := rfl
@[local simp] private lemma C.mul_u (x y : C) : (x * y).u = x.e3 * y.u + x.u * y.e4 := rfl
@[local simp] private lemma C.mul_v (x y : C) : (x * y).v = x.e4 * y.v + x.v * y.e5 := rfl

private instance : Ring C where
  add_assoc x y z := by apply C.ext <;> simp [add_assoc]
  zero_add x := by apply C.ext <;> simp
  add_zero x := by apply C.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply C.ext <;> simp
  add_comm x y := by apply C.ext <;> simp [add_comm]
  sub_eq_add_neg x y := by apply C.ext <;> simp [sub_eq_add_neg]
  left_distrib x y z := by apply C.ext <;> simp <;> ring
  right_distrib x y z := by apply C.ext <;> simp <;> ring
  zero_mul x := by apply C.ext <;> simp
  mul_zero x := by apply C.ext <;> simp
  mul_assoc x y z := by apply C.ext <;> simp <;> ring
  one_mul x := by apply C.ext <;> simp
  mul_one x := by apply C.ext <;> simp

private instance : Algebra ℚ C where
  algebraMap :=
    { toFun := fun q => ⟨q, q, q, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by apply C.ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by apply C.ext <;> simp }
  commutes' r x := by apply C.ext <;> simp <;> ring
  smul_def' r x := by apply C.ext <;> simp

@[local simp] private lemma C.algMap_e3 (q : ℚ) : (algebraMap ℚ C q).e3 = q := rfl
@[local simp] private lemma C.algMap_e4 (q : ℚ) : (algebraMap ℚ C q).e4 = q := rfl
@[local simp] private lemma C.algMap_e5 (q : ℚ) : (algebraMap ℚ C q).e5 = q := rfl
@[local simp] private lemma C.algMap_u (q : ℚ) : (algebraMap ℚ C q).u = 0 := rfl
@[local simp] private lemma C.algMap_v (q : ℚ) : (algebraMap ℚ C q).v = 0 := rfl

private def cEquivFin : C ≃ₗ[ℚ] (Fin 5 → ℚ) where
  toFun x := ![x.e3, x.e4, x.e5, x.u, x.v]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv x := by apply C.ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' q x := by ext i; fin_cases i <;> rfl

private instance : Module.Finite ℚ C :=
  Module.Finite.equiv cEquivFin.symm

private abbrev Alg : Type := B × C

private lemma Alg.ext {x y : Alg} (h1 : x.1.e1 = y.1.e1) (h2 : x.1.e2 = y.1.e2)
    (h3 : x.1.a = y.1.a) (h4 : x.1.b = y.1.b) (h5 : x.1.c = y.1.c) (h6 : x.1.ab = y.1.ab)
    (h7 : x.1.c2 = y.1.c2) (h8 : x.2.e3 = y.2.e3) (h9 : x.2.e4 = y.2.e4)
    (h10 : x.2.e5 = y.2.e5) (h11 : x.2.u = y.2.u) (h12 : x.2.v = y.2.v) : x = y :=
  Prod.ext (B.ext h1 h2 h3 h4 h5 h6 h7) (C.ext h8 h9 h10 h11 h12)

private def tauB (x : B) : B := ⟨x.e1, x.e2, x.b, x.a, x.c, x.ab, x.c2⟩
private def tauC (x : C) : C := ⟨x.e5, x.e4, x.e3, x.v, x.u⟩

private def tauOpEquiv : Algᵐᵒᵖ ≃+* Alg where
  toFun x := (tauB x.unop.1, tauC x.unop.2)
  invFun y := MulOpposite.op (tauB y.1, tauC y.2)
  left_inv x := by
    apply MulOpposite.unop_injective
    apply Alg.ext <;> rfl
  right_inv y := by apply Alg.ext <;> rfl
  map_mul' x y := by
    apply Alg.ext <;> simp [tauB, tauC] <;> ring
  map_add' x y := by
    apply Alg.ext <;> simp [tauB, tauC]

/-! ### Part 2: `ℕ`-grading on `Alg` -/

private def deg0Sub : Submodule ℚ Alg where
  carrier := { x | x.1.a = 0 ∧ x.1.b = 0 ∧ x.1.c = 0 ∧ x.1.ab = 0 ∧ x.1.c2 = 0 ∧
    x.2.u = 0 ∧ x.2.v = 0 }
  add_mem' hx hy := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change _ + _ = 0 <;> simp [*]
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' q _ hx := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change q * _ = 0 <;> simp [*]

private def deg1Sub : Submodule ℚ Alg where
  carrier := { x | x.1.e1 = 0 ∧ x.1.e2 = 0 ∧ x.1.ab = 0 ∧ x.1.c2 = 0 ∧
    x.2.e3 = 0 ∧ x.2.e4 = 0 ∧ x.2.e5 = 0 }
  add_mem' hx hy := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change _ + _ = 0 <;> simp [*]
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' q _ hx := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change q * _ = 0 <;> simp [*]

private def deg2Sub : Submodule ℚ Alg where
  carrier := { x | x.1.e1 = 0 ∧ x.1.e2 = 0 ∧ x.1.a = 0 ∧ x.1.b = 0 ∧ x.1.c = 0 ∧
    x.2.e3 = 0 ∧ x.2.e4 = 0 ∧ x.2.e5 = 0 ∧ x.2.u = 0 ∧ x.2.v = 0 }
  add_mem' hx hy := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change _ + _ = 0 <;> simp [*]
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' q _ hx := by
    rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> change q * _ = 0 <;> simp [*]

private def algDeg : ℕ → Submodule ℚ Alg
  | 0 => deg0Sub
  | 1 => deg1Sub
  | 2 => deg2Sub
  | _ + 3 => ⊥

private def proj0 (x : Alg) : Alg := (⟨x.1.e1, x.1.e2, 0, 0, 0, 0, 0⟩, ⟨x.2.e3, x.2.e4, x.2.e5, 0, 0⟩)
private def proj1 (x : Alg) : Alg := (⟨0, 0, x.1.a, x.1.b, x.1.c, 0, 0⟩, ⟨0, 0, 0, x.2.u, x.2.v⟩)
private def proj2 (x : Alg) : Alg := (⟨0, 0, 0, 0, 0, x.1.ab, x.1.c2⟩, ⟨0, 0, 0, 0, 0⟩)

private lemma proj0_mem (x : Alg) : proj0 x ∈ algDeg 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma proj1_mem (x : Alg) : proj1 x ∈ algDeg 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma proj2_mem (x : Alg) : proj2 x ∈ algDeg 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma proj_sum (x : Alg) : proj0 x + proj1 x + proj2 x = x := by
  apply Alg.ext <;> simp [proj0, proj1, proj2]

private abbrev algDecomp : DirectSum.Decomposition algDeg where
  decompose' x :=
    DirectSum.of (fun i => algDeg i) 0 ⟨proj0 x, proj0_mem x⟩ +
    DirectSum.of (fun i => algDeg i) 1 ⟨proj1 x, proj1_mem x⟩ +
    DirectSum.of (fun i => algDeg i) 2 ⟨proj2 x, proj2_mem x⟩
  left_inv x := by
    simp only [DirectSum.coeAddMonoidHom_of, map_add]
    exact proj_sum x
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      have h0 : (⟨proj0 0, proj0_mem 0⟩ : algDeg 0) = 0 := Subtype.ext (by apply Alg.ext <;> rfl)
      have h1 : (⟨proj1 0, proj1_mem 0⟩ : algDeg 1) = 0 := Subtype.ext (by apply Alg.ext <;> rfl)
      have h2 : (⟨proj2 0, proj2_mem 0⟩ : algDeg 2) = 0 := Subtype.ext (by apply Alg.ext <;> rfl)
      simp [h0, h1, h2]
    | of i x =>
      rcases i with _ | _ | _ | i
      · rcases x with ⟨x, h1, h2, h3, h4, h5, h6, h7⟩
        have hp0 : proj0 x = x := by apply Alg.ext <;> simp [proj0, h1, h2, h3, h4, h5, h6, h7]
        have hp1 : proj1 x = 0 := by apply Alg.ext <;> simp [proj1, h1, h2, h3, h6, h7]
        have hp2 : proj2 x = 0 := by apply Alg.ext <;> simp [proj2, h4, h5]
        have h10 : (⟨proj1 x, proj1_mem x⟩ : algDeg 1) = 0 := Subtype.ext hp1
        have h20 : (⟨proj2 x, proj2_mem x⟩ : algDeg 2) = 0 := Subtype.ext hp2
        simp [h10, h20, hp0]
      · rcases x with ⟨x, h1, h2, h3, h4, h5, h6, h7⟩
        have hp0 : proj0 x = 0 := by apply Alg.ext <;> simp [proj0, h1, h2, h5, h6, h7]
        have hp1 : proj1 x = x := by apply Alg.ext <;> simp [proj1, h1, h2, h3, h4, h5, h6, h7]
        have hp2 : proj2 x = 0 := by apply Alg.ext <;> simp [proj2, h3, h4]
        have h00 : (⟨proj0 x, proj0_mem x⟩ : algDeg 0) = 0 := Subtype.ext hp0
        have h20 : (⟨proj2 x, proj2_mem x⟩ : algDeg 2) = 0 := Subtype.ext hp2
        simp [h00, h20, hp1]
      · rcases x with ⟨x, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        have hp0 : proj0 x = 0 := by apply Alg.ext <;> simp [proj0, h1, h2, h6, h7, h8]
        have hp1 : proj1 x = 0 := by apply Alg.ext <;> simp [proj1, h3, h4, h5, h9, h10]
        have hp2 : proj2 x = x := by apply Alg.ext <;> simp [proj2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
        have h00 : (⟨proj0 x, proj0_mem x⟩ : algDeg 0) = 0 := Subtype.ext hp0
        have h10 : (⟨proj1 x, proj1_mem x⟩ : algDeg 1) = 0 := Subtype.ext hp1
        simp [h00, h10, hp2]
      · rcases x with ⟨x, hx⟩
        have hx0 : x = 0 := hx
        subst hx0
        have h0 : (⟨proj0 0, proj0_mem 0⟩ : algDeg 0) = 0 := Subtype.ext (by apply Alg.ext <;> rfl)
        have h1 : (⟨proj1 0, proj1_mem 0⟩ : algDeg 1) = 0 := Subtype.ext (by apply Alg.ext <;> rfl)
        have h2 : (⟨proj2 0, proj2_mem 0⟩ : algDeg 2) = 0 := Subtype.ext (by apply Alg.ext <;> rfl)
        have hbot : (⟨0, hx⟩ : algDeg (i + 3)) = 0 := rfl
        simp [h0, h1, h2, hbot]
    | add d1 d2 ih1 ih2 =>
      have hadd : ∀ a b : Alg,
          (DirectSum.of (fun i => algDeg i) 0 ⟨proj0 (a + b), proj0_mem (a + b)⟩ +
           DirectSum.of (fun i => algDeg i) 1 ⟨proj1 (a + b), proj1_mem (a + b)⟩ +
           DirectSum.of (fun i => algDeg i) 2 ⟨proj2 (a + b), proj2_mem (a + b)⟩) =
          (DirectSum.of (fun i => algDeg i) 0 ⟨proj0 a, proj0_mem a⟩ +
           DirectSum.of (fun i => algDeg i) 1 ⟨proj1 a, proj1_mem a⟩ +
           DirectSum.of (fun i => algDeg i) 2 ⟨proj2 a, proj2_mem a⟩) +
          (DirectSum.of (fun i => algDeg i) 0 ⟨proj0 b, proj0_mem b⟩ +
           DirectSum.of (fun i => algDeg i) 1 ⟨proj1 b, proj1_mem b⟩ +
           DirectSum.of (fun i => algDeg i) 2 ⟨proj2 b, proj2_mem b⟩) := by
        intro a b
        have hp0 : (⟨proj0 (a + b), proj0_mem (a + b)⟩ : algDeg 0) =
            ⟨proj0 a, proj0_mem a⟩ + ⟨proj0 b, proj0_mem b⟩ := by
          apply Subtype.ext; apply Alg.ext <;> simp [proj0]
        have hp1 : (⟨proj1 (a + b), proj1_mem (a + b)⟩ : algDeg 1) =
            ⟨proj1 a, proj1_mem a⟩ + ⟨proj1 b, proj1_mem b⟩ := by
          apply Subtype.ext; apply Alg.ext <;> simp [proj1]
        have hp2 : (⟨proj2 (a + b), proj2_mem (a + b)⟩ : algDeg 2) =
            ⟨proj2 a, proj2_mem a⟩ + ⟨proj2 b, proj2_mem b⟩ := by
          apply Subtype.ext; apply Alg.ext <;> simp [proj2]
        rw [hp0, hp1, hp2, map_add, map_add, map_add]
        abel
      rw [map_add]
      exact (hadd _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private instance : GradedAlgebra algDeg where
  toDecomposition := algDecomp
  one_mem := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  mul_mem i j x y hx hy := by
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, g1, g2, g3, g4, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h6, h7, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
    · have : y = 0 := hy; subst this; simp
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h5, h6, h7, g1, g2, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      change x * y = 0
      apply Alg.ext <;> simp [h1, h2, h3, h4, h5, h6, h7, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
    · have : y = 0 := hy; subst this; simp
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, g3, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7⟩
      change x * y = 0
      apply Alg.ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, g3, g4, g5, g6, g7]
    · rcases hx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rcases hy with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      change x * y = 0
      apply Alg.ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
    · have : y = 0 := hy; subst this; simp
    · have : x = 0 := hx; subst this; simp
    · have : x = 0 := hx; subst this; simp
    · have : x = 0 := hx; subst this; simp
    · have : x = 0 := hx; subst this; simp

/-! ### Part 3: Quadratic quiver presentation `IsQuadraticQuiverAlg Alg algDeg` -/

private abbrev myQuiver : FinQuiver where
  V := Fin 5
  E := Fin 5
  src := ![0, 1, 1, 2, 3]
  tgt := ![1, 0, 1, 3, 4]

private abbrev FA : Type := FreeAlgebra ℚ (Fin 5 ⊕ Fin 5)

private def fv (i : Fin 5) : FA := FreeAlgebra.ι ℚ (Sum.inl i)
private def fe (i : Fin 5) : FA := FreeAlgebra.ι ℚ (Sum.inr i)

private def quadRels : Set FA :=
  { fe 0 * fe 2, fe 2 * fe 1, fe 1 * fe 0 - fe 2 * fe 2, fe 3 * fe 4 }

private def qIdeal : TwoSidedIdeal FA :=
  TwoSidedIdeal.span (quiverRels myQuiver ∪ quadRels)

private def genAlg : Fin 5 ⊕ Fin 5 → Alg
  | Sum.inl 0 => (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  | Sum.inl 1 => (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  | Sum.inl 2 => (0, ⟨1, 0, 0, 0, 0⟩)
  | Sum.inl 3 => (0, ⟨0, 1, 0, 0, 0⟩)
  | Sum.inl 4 => (0, ⟨0, 0, 1, 0, 0⟩)
  | Sum.inr 0 => (⟨0, 0, 1, 0, 0, 0, 0⟩, 0)
  | Sum.inr 1 => (⟨0, 0, 0, 1, 0, 0, 0⟩, 0)
  | Sum.inr 2 => (⟨0, 0, 0, 0, 1, 0, 0⟩, 0)
  | Sum.inr 3 => (0, ⟨0, 0, 0, 1, 0⟩)
  | Sum.inr 4 => (0, ⟨0, 0, 0, 0, 1⟩)

private def piHom : FA →ₐ[ℚ] Alg :=
  FreeAlgebra.lift ℚ genAlg

private def bWord : Fin 12 → FA
  | 0 => fv 0
  | 1 => fv 1
  | 2 => fe 0
  | 3 => fe 1
  | 4 => fe 2
  | 5 => fe 0 * fe 1
  | 6 => fe 2 * fe 2
  | 7 => fv 2
  | 8 => fv 3
  | 9 => fv 4
  | 10 => fe 3
  | 11 => fe 4

private def bCoord (x : Alg) : Fin 12 → ℚ
  | 0 => x.1.e1
  | 1 => x.1.e2
  | 2 => x.1.a
  | 3 => x.1.b
  | 4 => x.1.c
  | 5 => x.1.ab
  | 6 => x.1.c2
  | 7 => x.2.e3
  | 8 => x.2.e4
  | 9 => x.2.e5
  | 10 => x.2.u
  | 11 => x.2.v

private def bAlg (i : Fin 12) : Alg := piHom (bWord i)

private def bSrc : Fin 12 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 2
  | 11 => 3

private def bTgt : Fin 12 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 1
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 3
  | 11 => 4

private lemma sum_fin12 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ, add_assoc]

private def secLin : Alg →ₗ[ℚ] FA where
  toFun x := ∑ i : Fin 12, bCoord x i • bWord i
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl
  map_smul' q x := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl

private lemma piHom_secLin (x : Alg) : piHom (secLin x) = x := by
  simp only [secLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  simp only [sum_fin12, bCoord, bWord, fv, fe, piHom, map_mul, FreeAlgebra.lift_ι_apply,
    genAlg]
  apply Alg.ext <;> simp

private lemma alg_eq_sum_bAlg (x : Alg) : x = ∑ i : Fin 12, bCoord x i • bAlg i := by
  have h := piHom_secLin x
  simp only [secLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul] at h
  exact h.symm

private lemma smul_mem_qIdeal (q : ℚ) {w : FA} (hw : w ∈ qIdeal) : q • w ∈ qIdeal := by
  rw [Algebra.smul_def]
  exact qIdeal.mul_mem_left _ _ hw

private lemma sum_mem_qIdeal {ι : Type*} (s : Finset ι) {f : ι → FA}
    (hf : ∀ i ∈ s, f i ∈ qIdeal) : (∑ i ∈ s, f i) ∈ qIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qIdeal.zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact qIdeal.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fv_idem_mem (x : Fin 5) : fv x * fv x - fv x ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inl ⟨x, rfl⟩))

private lemma fv_orth_mem {x y : Fin 5} (hxy : x ≠ y) : fv x * fv y ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inl ⟨x, y, hxy, rfl⟩)))

private lemma fv_sum_mem : (∑ x : Fin 5, fv x) - 1 ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inr (Or.inl rfl))))

private lemma fe_src_mem (a : Fin 5) : fv (myQuiver.src a) * fe a - fe a ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))))

private lemma fe_tgt_mem (a : Fin 5) : fe a * fv (myQuiver.tgt a) - fe a ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))

private lemma rel_ac : fe 0 * fe 2 ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [quadRels]))

private lemma rel_cb : fe 2 * fe 1 ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [quadRels]))

private lemma rel_ba_c2 : fe 1 * fe 0 - fe 2 * fe 2 ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [quadRels]))

private lemma rel_uv : fe 3 * fe 4 ∈ qIdeal :=
  TwoSidedIdeal.subset_span (Or.inr (by simp [quadRels]))

private lemma bWord_src_mem (i : Fin 12) : fv (bSrc i) * bWord i - bWord i ∈ qIdeal := by
  fin_cases i
  · exact fv_idem_mem 0
  · exact fv_idem_mem 1
  · exact fe_src_mem 0
  · exact fe_src_mem 1
  · exact fe_src_mem 2
  · change fv 0 * (fe 0 * fe 1) - fe 0 * fe 1 ∈ qIdeal
    rw [← mul_assoc, ← sub_mul]
    exact qIdeal.mul_mem_right _ (fe 1) (fe_src_mem 0)
  · change fv 1 * (fe 2 * fe 2) - fe 2 * fe 2 ∈ qIdeal
    rw [← mul_assoc, ← sub_mul]
    exact qIdeal.mul_mem_right _ (fe 2) (fe_src_mem 2)
  · exact fv_idem_mem 2
  · exact fv_idem_mem 3
  · exact fv_idem_mem 4
  · exact fe_src_mem 3
  · exact fe_src_mem 4

private lemma bWord_tgt_mem (i : Fin 12) : bWord i * fv (bTgt i) - bWord i ∈ qIdeal := by
  fin_cases i
  · exact fv_idem_mem 0
  · exact fv_idem_mem 1
  · exact fe_tgt_mem 0
  · exact fe_tgt_mem 1
  · exact fe_tgt_mem 2
  · change fe 0 * fe 1 * fv 0 - fe 0 * fe 1 ∈ qIdeal
    rw [mul_assoc, ← mul_sub]
    exact qIdeal.mul_mem_left (fe 0) _ (fe_tgt_mem 1)
  · change fe 2 * fe 2 * fv 1 - fe 2 * fe 2 ∈ qIdeal
    rw [mul_assoc, ← mul_sub]
    exact qIdeal.mul_mem_left (fe 2) _ (fe_tgt_mem 2)
  · exact fv_idem_mem 2
  · exact fv_idem_mem 3
  · exact fv_idem_mem 4
  · exact fe_tgt_mem 3
  · exact fe_tgt_mem 4

private lemma bWord_mul_of_ne {i j : Fin 12} (hne : bTgt i ≠ bSrc j) :
    bWord i * bWord j ∈ qIdeal := by
  have h1 : (bWord i * fv (bTgt i) - bWord i) * bWord j ∈ qIdeal :=
    qIdeal.mul_mem_right _ _ (bWord_tgt_mem i)
  have h2 : (bWord i * fv (bTgt i)) * (fv (bSrc j) * bWord j - bWord j) ∈ qIdeal :=
    qIdeal.mul_mem_left _ _ (bWord_src_mem j)
  have h3 : bWord i * (fv (bTgt i) * fv (bSrc j)) * bWord j ∈ qIdeal :=
    qIdeal.mul_mem_right _ _ (qIdeal.mul_mem_left _ _ (fv_orth_mem hne))
  have hcomb : bWord i * bWord j =
      bWord i * (fv (bTgt i) * fv (bSrc j)) * bWord j -
      (bWord i * fv (bTgt i)) * (fv (bSrc j) * bWord j - bWord j) -
      (bWord i * fv (bTgt i) - bWord i) * bWord j := by
    noncomm_ring
  rw [hcomb]
  exact qIdeal.sub_mem (qIdeal.sub_mem h3 h2) h1

private lemma bWord_mul_zero_case {i j : Fin 12} (h0 : bAlg i * bAlg j = 0)
    (hm : bWord i * bWord j ∈ qIdeal) :
    bWord i * bWord j - secLin (bAlg i * bAlg j) ∈ qIdeal := by
  rw [h0, map_zero, sub_zero]
  exact hm

private lemma secLin_bAlg (i : Fin 12) : secLin (bAlg i) = bWord i := by
  fin_cases i <;> simp [secLin, bAlg, bWord, bCoord, sum_fin12, fv, fe, piHom, genAlg]

private lemma bWord_mul_eq_self_right {i j : Fin 12} (h : bAlg i * bAlg j = bAlg j)
    (hi : bWord i = fv (bSrc j)) :
    bWord i * bWord j - secLin (bAlg i * bAlg j) ∈ qIdeal := by
  rw [h, secLin_bAlg j, hi]
  exact bWord_src_mem j

private lemma bWord_mul_eq_self_left {i j : Fin 12} (h : bAlg i * bAlg j = bAlg i)
    (hj : bWord j = fv (bTgt i)) :
    bWord i * bWord j - secLin (bAlg i * bAlg j) ∈ qIdeal := by
  rw [h, secLin_bAlg i, hj]
  exact bWord_tgt_mem i

private lemma rel_ac2 : fe 0 * (fe 2 * fe 2) ∈ qIdeal := by
  rw [← mul_assoc]
  exact qIdeal.mul_mem_right _ _ rel_ac

private lemma rel_bab : fe 1 * (fe 0 * fe 1) ∈ qIdeal := by
  have h1 := qIdeal.mul_mem_right _ (fe 1) rel_ba_c2
  have h2 := qIdeal.mul_mem_left (fe 2) _ rel_cb
  have heq : fe 1 * (fe 0 * fe 1) = (fe 1 * fe 0 - fe 2 * fe 2) * fe 1 + fe 2 * (fe 2 * fe 1) := by
    noncomm_ring
  rw [heq]
  exact qIdeal.add_mem h1 h2

private lemma rel_c3 : fe 2 * (fe 2 * fe 2) ∈ qIdeal := by
  have h1 := qIdeal.mul_mem_left (fe 2) _ rel_ba_c2
  have h2 := qIdeal.mul_mem_right _ (fe 0) rel_cb
  have heq : fe 2 * (fe 2 * fe 2) = (fe 2 * fe 1) * fe 0 - fe 2 * (fe 1 * fe 0 - fe 2 * fe 2) := by
    noncomm_ring
  rw [heq]
  exact qIdeal.sub_mem h2 h1

private lemma rel_aba : (fe 0 * fe 1) * fe 0 ∈ qIdeal := by
  have h1 := qIdeal.mul_mem_left (fe 0) _ rel_ba_c2
  have heq : (fe 0 * fe 1) * fe 0 = fe 0 * (fe 1 * fe 0 - fe 2 * fe 2) + fe 0 * (fe 2 * fe 2) := by
    noncomm_ring
  rw [heq]
  exact qIdeal.add_mem h1 rel_ac2

private lemma rel_c2b : (fe 2 * fe 2) * fe 1 ∈ qIdeal := by
  rw [mul_assoc]
  exact qIdeal.mul_mem_left _ _ rel_cb

private lemma rel_c2c : (fe 2 * fe 2) * fe 2 ∈ qIdeal := by
  rw [mul_assoc]
  exact rel_c3

private lemma rel_abab : (fe 0 * fe 1) * (fe 0 * fe 1) ∈ qIdeal := by
  rw [← mul_assoc]
  exact qIdeal.mul_mem_right _ _ rel_aba

private lemma rel_c4 : (fe 2 * fe 2) * (fe 2 * fe 2) ∈ qIdeal := by
  rw [← mul_assoc]
  exact qIdeal.mul_mem_right _ _ rel_c2c

private def bAlgVal : Fin 12 → Alg
  | 0 => (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  | 1 => (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  | 2 => (⟨0, 0, 1, 0, 0, 0, 0⟩, 0)
  | 3 => (⟨0, 0, 0, 1, 0, 0, 0⟩, 0)
  | 4 => (⟨0, 0, 0, 0, 1, 0, 0⟩, 0)
  | 5 => (⟨0, 0, 0, 0, 0, 1, 0⟩, 0)
  | 6 => (⟨0, 0, 0, 0, 0, 0, 1⟩, 0)
  | 7 => (0, ⟨1, 0, 0, 0, 0⟩)
  | 8 => (0, ⟨0, 1, 0, 0, 0⟩)
  | 9 => (0, ⟨0, 0, 1, 0, 0⟩)
  | 10 => (0, ⟨0, 0, 0, 1, 0⟩)
  | 11 => (0, ⟨0, 0, 0, 0, 1⟩)

private lemma bAlg_eq_val (i : Fin 12) : bAlg i = bAlgVal i := by
  fin_cases i <;> (apply Alg.ext <;> simp [bAlg, bAlgVal, bWord, fv, fe, piHom, genAlg])

private lemma bAlg_mul_zero_of_ne {i j : Fin 12} (hne : bTgt i ≠ bSrc j) :
    bAlg i * bAlg j = 0 := by
  rw [bAlg_eq_val i, bAlg_eq_val j]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hne | (apply Alg.ext <;> simp [bAlgVal])

private lemma bWord_mul_mem (i j : Fin 12) :
    bWord i * bWord j - secLin (bAlg i * bAlg j) ∈ qIdeal := by
  by_cases hne : bTgt i ≠ bSrc j
  · exact bWord_mul_zero_case (bAlg_mul_zero_of_ne hne) (bWord_mul_of_ne hne)
  · push Not at hne
    have hvL : ∀ (i j : Fin 12), i ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12)) → bTgt i = bSrc j →
        bWord i * bWord j - secLin (bAlg i * bAlg j) ∈ qIdeal := by
      intro i j hi hij
      refine bWord_mul_eq_self_right ?_ ?_
      · rw [bAlg_eq_val i, bAlg_eq_val j]
        fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hi hij; decide) | (apply Alg.ext <;> simp [bAlgVal])
      · fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hi hij; decide) | rfl
    have hvR : ∀ (i j : Fin 12), j ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12)) → bTgt i = bSrc j →
        bWord i * bWord j - secLin (bAlg i * bAlg j) ∈ qIdeal := by
      intro i j hj hij
      refine bWord_mul_eq_self_left ?_ ?_
      · rw [bAlg_eq_val i, bAlg_eq_val j]
        fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hj hij; decide) | (apply Alg.ext <;> simp [bAlgVal])
      · fin_cases i <;> fin_cases j <;>
          first | (exfalso; revert hj hij; decide) | rfl
    by_cases hi : i ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12))
    · exact hvL i j hi hne
    · by_cases hj : j ∈ ({0, 1, 7, 8, 9} : Finset (Fin 12))
      · exact hvR i j hj hne
      · have hcases : (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 6) ∨
            (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨
            (i = 4 ∧ j = 6) ∨ (i = 5 ∧ j = 2) ∨ (i = 5 ∧ j = 5) ∨ (i = 6 ∧ j = 3) ∨
            (i = 6 ∧ j = 4) ∨ (i = 6 ∧ j = 6) ∨ (i = 10 ∧ j = 11) := by
          fin_cases i <;> fin_cases j <;> revert hne hi hj <;> decide
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 : bAlg 2 * bAlg 3 = bAlg 5 := by
            rw [bAlg_eq_val, bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]
          rw [h1, secLin_bAlg 5]; change fe 0 * fe 1 - fe 0 * fe 1 ∈ qIdeal
          rw [sub_self]; exact qIdeal.zero_mem
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_ac
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_ac2
        · have h1 : bAlg 3 * bAlg 2 = bAlg 6 := by
            rw [bAlg_eq_val, bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]
          rw [h1, secLin_bAlg 6]; exact rel_ba_c2
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_bab
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_cb
        · have h1 : bAlg 4 * bAlg 4 = bAlg 6 := by
            rw [bAlg_eq_val 4, bAlg_eq_val 6]; apply Alg.ext <;> simp [bAlgVal]
          rw [h1, secLin_bAlg 6]; change fe 2 * fe 2 - fe 2 * fe 2 ∈ qIdeal
          rw [sub_self]; exact qIdeal.zero_mem
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_c3
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_aba
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val 5]; apply Alg.ext <;> simp [bAlgVal]) rel_abab
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_c2b
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_c2c
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val 6]; apply Alg.ext <;> simp [bAlgVal]) rel_c4
        · exact bWord_mul_zero_case (by rw [bAlg_eq_val, bAlg_eq_val]; apply Alg.ext <;> simp [bAlgVal]) rel_uv

private lemma secLin_mul_mem (x y : Alg) : secLin x * secLin y - secLin (x * y) ∈ qIdeal := by
  have hx : secLin x = ∑ i : Fin 12, bCoord x i • bWord i := rfl
  have hy : secLin y = ∑ j : Fin 12, bCoord y j • bWord j := rfl
  have hxy : secLin (x * y) = ∑ i : Fin 12, ∑ j : Fin 12,
      (bCoord x i * bCoord y j) • secLin (bAlg i * bAlg j) := by
    conv_lhs => rw [alg_eq_sum_bAlg x, alg_eq_sum_bAlg y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul]
    rw [Finset.sum_comm]
  rw [hx, hy, hxy, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub]
  refine sum_mem_qIdeal Finset.univ fun i _ => sum_mem_qIdeal Finset.univ fun j _ => ?_
  exact smul_mem_qIdeal _ (bWord_mul_mem i j)

private lemma sub_secLin_piHom_mem (w : FA) : w - secLin (piHom w) ∈ qIdeal := by
  induction w using FreeAlgebra.induction ℚ (Fin 5 ⊕ Fin 5) with
  | grade0 r =>
    have h1 : secLin (piHom (algebraMap ℚ FA r)) = r • ∑ x : Fin 5, fv x := by
      simp only [AlgHom.commutes, secLin, LinearMap.coe_mk, AddHom.coe_mk, sum_fin12,
        Fin.sum_univ_five, bCoord, bWord]
      change r • fv 0 + r • fv 1 + (0 : ℚ) • fe 0 + (0 : ℚ) • fe 1 + (0 : ℚ) • fe 2 +
        (0 : ℚ) • (fe 0 * fe 1) + (0 : ℚ) • (fe 2 * fe 2) + r • fv 2 + r • fv 3 + r • fv 4 +
        (0 : ℚ) • fe 3 + (0 : ℚ) • fe 4 = _
      simp only [zero_smul, add_zero, smul_add]
    rw [h1, Algebra.algebraMap_eq_smul_one, ← smul_sub]
    have hneg := qIdeal.neg_mem (smul_mem_qIdeal r fv_sum_mem)
    simpa [smul_sub] using hneg
  | grade1 g =>
    rcases g with v | e
    · have h : secLin (piHom (FreeAlgebra.ι ℚ (Sum.inl v))) = FreeAlgebra.ι ℚ (Sum.inl v) := by
        fin_cases v <;> simp [secLin, piHom, genAlg, bCoord, bWord, sum_fin12, fv]
      rw [h, sub_self]
      exact qIdeal.zero_mem
    · have h : secLin (piHom (FreeAlgebra.ι ℚ (Sum.inr e))) = FreeAlgebra.ι ℚ (Sum.inr e) := by
        fin_cases e <;> simp [secLin, piHom, genAlg, bCoord, bWord, sum_fin12, fe]
      rw [h, sub_self]
      exact qIdeal.zero_mem
  | add w1 w2 ih1 ih2 =>
    rw [map_add, map_add]
    have heq : w1 + w2 - (secLin (piHom w1) + secLin (piHom w2)) =
        (w1 - secLin (piHom w1)) + (w2 - secLin (piHom w2)) := by abel
    rw [heq]
    exact qIdeal.add_mem ih1 ih2
  | mul w1 w2 ih1 ih2 =>
    rw [map_mul]
    have heq : w1 * w2 - secLin (piHom w1 * piHom w2) =
        (w1 - secLin (piHom w1)) * w2 +
        secLin (piHom w1) * (w2 - secLin (piHom w2)) +
        (secLin (piHom w1) * secLin (piHom w2) - secLin (piHom w1 * piHom w2)) := by
      noncomm_ring
    rw [heq]
    exact qIdeal.add_mem
      (qIdeal.add_mem (qIdeal.mul_mem_right _ _ ih1) (qIdeal.mul_mem_left _ _ ih2))
      (secLin_mul_mem (piHom w1) (piHom w2))

private lemma isQuadratic_alg : IsQuadraticQuiverAlg Alg algDeg := by
  refine ⟨myQuiver, piHom, quadRels, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨secLin x, piHom_secLin x⟩
  · intro x
    fin_cases x <;> simp only [piHom, FreeAlgebra.lift_ι_apply, genAlg] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro a
    fin_cases a <;> simp only [piHom, FreeAlgebra.lift_ι_apply, genAlg] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact Submodule.subset_span ⟨0, 2, rfl, rfl⟩
    · exact Submodule.subset_span ⟨2, 1, rfl, rfl⟩
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨1, 0, rfl, rfl⟩)
        (Submodule.subset_span ⟨2, 2, rfl, rfl⟩)
    · exact Submodule.subset_span ⟨3, 4, rfl, rfl⟩
  · apply le_antisymm
    · intro w hw
      rw [TwoSidedIdeal.mem_ker] at hw
      have h := sub_secLin_piHom_mem w
      rw [hw, map_zero, sub_zero] at h
      exact h
    · rw [TwoSidedIdeal.span_le]
      intro r hr
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      rcases hr with hq | hquad
      · rcases hq with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩ | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
        · fin_cases x <;>
            (apply Alg.ext <;> simp [piHom, genAlg])
        · fin_cases x <;> fin_cases y
          all_goals
            first
            | exact absurd rfl hxy
            | (apply Alg.ext <;> simp [piHom, genAlg])
        · simp only [Fin.sum_univ_five, map_sub, map_add, map_one, piHom, FreeAlgebra.lift_ι_apply]
          apply Alg.ext <;> simp [genAlg]
        · fin_cases a <;>
            (apply Alg.ext <;> simp [piHom, genAlg])
        · fin_cases a <;>
            (apply Alg.ext <;> simp [piHom, genAlg])
      · rcases hquad with rfl | rfl | rfl | rfl <;>
          (apply Alg.ext <;> simp [fe, piHom, genAlg])

/-! ### Part 4: General injective-module toolkit and `HasGorensteinDimTwo Alg` -/

private structure Coind (R : Type) [Ring R] [Algebra ℚ R] where
  fn : R →ₗ[ℚ] ℚ

private lemma Coind.ext {R : Type} [Ring R] [Algebra ℚ R] {f g : Coind R}
    (h : f.fn = g.fn) : f = g := by
  cases f; cases g; congr

private instance (R : Type) [Ring R] [Algebra ℚ R] : Zero (Coind R) := ⟨⟨0⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : Add (Coind R) := ⟨fun f g => ⟨f.fn + g.fn⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : Neg (Coind R) := ⟨fun f => ⟨-f.fn⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : Sub (Coind R) := ⟨fun f g => ⟨f.fn - g.fn⟩⟩
private instance (R : Type) [Ring R] [Algebra ℚ R] : SMul R (Coind R) :=
  ⟨fun r f => ⟨f.fn.comp (LinearMap.mulRight ℚ r)⟩⟩

@[local simp] private lemma Coind.zero_fn {R : Type} [Ring R] [Algebra ℚ R] :
    (0 : Coind R).fn = 0 := rfl
@[local simp] private lemma Coind.add_fn {R : Type} [Ring R] [Algebra ℚ R] (f g : Coind R) :
    (f + g).fn = f.fn + g.fn := rfl
@[local simp] private lemma Coind.neg_fn {R : Type} [Ring R] [Algebra ℚ R] (f : Coind R) :
    (-f).fn = -f.fn := rfl
@[local simp] private lemma Coind.sub_fn {R : Type} [Ring R] [Algebra ℚ R] (f g : Coind R) :
    (f - g).fn = f.fn - g.fn := rfl
@[local simp] private lemma Coind.smul_fn {R : Type} [Ring R] [Algebra ℚ R] (r : R) (f : Coind R) :
    (r • f).fn = f.fn.comp (LinearMap.mulRight ℚ r) := rfl

private instance (R : Type) [Ring R] [Algebra ℚ R] : AddCommGroup (Coind R) where
  add_assoc f g h := by apply Coind.ext; simp [add_assoc]
  zero_add f := by apply Coind.ext; simp
  add_zero f := by apply Coind.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by apply Coind.ext; simp
  add_comm f g := by apply Coind.ext; simp [add_comm]
  sub_eq_add_neg f g := by apply Coind.ext; simp [sub_eq_add_neg]

private instance (R : Type) [Ring R] [Algebra ℚ R] : Module R (Coind R) where
  one_smul f := by apply Coind.ext; refine LinearMap.ext fun x => ?_; simp
  mul_smul r s f := by apply Coind.ext; refine LinearMap.ext fun x => ?_; simp [mul_assoc]
  smul_zero r := by apply Coind.ext; refine LinearMap.ext fun x => ?_; simp
  smul_add r f g := by apply Coind.ext; refine LinearMap.ext fun x => ?_; simp
  add_smul r s f := by apply Coind.ext; refine LinearMap.ext fun x => ?_; simp [mul_add]
  zero_smul f := by apply Coind.ext; refine LinearMap.ext fun x => ?_; simp

private lemma injective_coind (R : Type) [Ring R] [Algebra ℚ R] :
    Module.Injective R (Coind R) := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  let : Module ℚ X := Module.compHom X (algebraMap ℚ R)
  let : Module ℚ Y := Module.compHom Y (algebraMap ℚ R)
  have : IsScalarTower ℚ R X :=
    ⟨fun q r x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have : IsScalarTower ℚ R Y :=
    ⟨fun q r y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hker : (f.restrictScalars ℚ).ker = ⊥ := LinearMap.ker_eq_bot.mpr hf
  rcases LinearMap.exists_leftInverse_of_injective (f.restrictScalars ℚ) hker with ⟨ret, hret⟩
  have hret_apply : ∀ x : X, ret (f x) = x := fun x =>
    congrArg (fun φ : X →ₗ[ℚ] X => φ x) hret
  refine ⟨{
    toFun := fun y => ⟨{
      toFun := fun r => (g (ret (r • y))).fn 1
      map_add' := fun r s => by
        rw [add_smul, map_add, map_add]
        rfl
      map_smul' := fun q r => by
        rw [smul_assoc, map_smul, RingHom.id_apply]
        have hgq : g (q • ret (r • y)) = algebraMap ℚ R q • g (ret (r • y)) := by
          change g (algebraMap ℚ R q • ret (r • y)) = _
          exact g.map_smul _ _
        rw [hgq]
        change (g (ret (r • y))).fn (1 * algebraMap ℚ R q) = q * (g (ret (r • y))).fn 1
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }⟩
    map_add' := fun y1 y2 => by
      apply Coind.ext; refine LinearMap.ext fun r => ?_
      change (g (ret (r • (y1 + y2)))).fn 1 = (g (ret (r • y1))).fn 1 + (g (ret (r • y2))).fn 1
      rw [smul_add, map_add, map_add]; rfl
    map_smul' := fun s y => by
      apply Coind.ext; refine LinearMap.ext fun r => ?_
      change (g (ret (r • (s • y)))).fn 1 = (g (ret ((r * s) • y))).fn 1
      rw [mul_smul] }, fun x => ?_⟩
  apply Coind.ext
  refine LinearMap.ext fun r => ?_
  change (g (ret (r • f x))).fn 1 = (g x).fn r
  rw [← f.map_smul, hret_apply, g.map_smul]
  change (g x).fn (1 * r) = (g x).fn r
  rw [one_mul]

private lemma injective_of_retract {R Q Q' : Type} [Ring R]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
    [hQ : Module.Injective R Q] (i : Q' →ₗ[R] Q) (p : Q →ₗ[R] Q') (hpi : ∀ x, p (i x) = x) :
    Module.Injective R Q' := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  rcases hQ.out f hf (i.comp g) with ⟨h, hh⟩
  refine ⟨p.comp h, fun x => ?_⟩
  simp [hh x, hpi]

private lemma injective_prod {R Q1 Q2 : Type} [Ring R]
    [AddCommGroup Q1] [Module R Q1] [AddCommGroup Q2] [Module R Q2]
    [h1 : Module.Injective R Q1] [h2 : Module.Injective R Q2] :
    Module.Injective R (Q1 × Q2) := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  rcases h1.out f hf ((LinearMap.fst R Q1 Q2).comp g) with ⟨k1, hk1⟩
  rcases h2.out f hf ((LinearMap.snd R Q1 Q2).comp g) with ⟨k2, hk2⟩
  refine ⟨k1.prod k2, fun x => Prod.ext (hk1 x) (hk2 x)⟩

/-! Left `Alg`-modules `BMod`, `Ce4`, `Ce5`, `S5`, `Ce3` -/

private structure BMod where
  val : B

private lemma BMod.ext {x y : BMod} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero BMod := ⟨⟨0⟩⟩
private instance : Add BMod := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg BMod := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub BMod := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul Alg BMod := ⟨fun r x => ⟨r.1 * x.val⟩⟩

@[local simp] private lemma BMod.zero_val : (0 : BMod).val = 0 := rfl
@[local simp] private lemma BMod.add_val (x y : BMod) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma BMod.neg_val (x : BMod) : (-x).val = -x.val := rfl
@[local simp] private lemma BMod.sub_val (x y : BMod) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma BMod.smul_val (r : Alg) (x : BMod) : (r • x).val = r.1 * x.val := rfl

private instance : AddCommGroup BMod where
  add_assoc x y z := by apply BMod.ext; simp [add_assoc]
  zero_add x := by apply BMod.ext; simp
  add_zero x := by apply BMod.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply BMod.ext; simp
  add_comm x y := by apply BMod.ext; simp [add_comm]
  sub_eq_add_neg x y := by apply BMod.ext; simp [sub_eq_add_neg]

private instance : Module Alg BMod where
  one_smul x := by apply BMod.ext; simp
  mul_smul r s x := by apply BMod.ext; simp [mul_assoc]
  smul_zero r := by apply BMod.ext; simp
  smul_add r x y := by apply BMod.ext; simp [mul_add]
  add_smul r s x := by apply BMod.ext; simp [add_mul]
  zero_smul x := by apply BMod.ext; simp

private lemma injective_BMod : Module.Injective Alg BMod := by
  have := injective_coind Alg
  let i : BMod →ₗ[Alg] Coind Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => (x.1 * y.val).ab + (x.1 * y.val).c2
        map_add' := fun x1 x2 => by
          simp; ring
        map_smul' := fun q x => by
          simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change (x.1 * (y1.val + y2.val)).ab + (x.1 * (y1.val + y2.val)).c2 =
          ((x.1 * y1.val).ab + (x.1 * y1.val).c2) + ((x.1 * y2.val).ab + (x.1 * y2.val).c2)
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change (x.1 * (r.1 * y.val)).ab + (x.1 * (r.1 * y.val)).c2 =
          ((x.1 * r.1) * y.val).ab + ((x.1 * r.1) * y.val).c2
        rw [mul_assoc] }
  let e1B : Alg := (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  let e2B : Alg := (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  let aB : Alg := (⟨0, 0, 1, 0, 0, 0, 0⟩, 0)
  let bB : Alg := (⟨0, 0, 0, 1, 0, 0, 0⟩, 0)
  let cB : Alg := (⟨0, 0, 0, 0, 1, 0, 0⟩, 0)
  let abB : Alg := (⟨0, 0, 0, 0, 0, 1, 0⟩, 0)
  let c2B : Alg := (⟨0, 0, 0, 0, 0, 0, 1⟩, 0)
  let p : Coind Alg →ₗ[Alg] BMod :=
    { toFun := fun φ =>
        ⟨⟨φ.fn abB, φ.fn c2B, φ.fn bB, φ.fn aB, φ.fn cB, φ.fn e1B, φ.fn e2B⟩⟩
      map_add' := fun φ ψ => by apply BMod.ext; apply B.ext <;> rfl
      map_smul' := fun r φ => by
        have h1 : abB * r = r.1.e1 • abB := by
          apply Alg.ext <;> simp [abB]
        have h2 : c2B * r = r.1.e2 • c2B := by
          apply Alg.ext <;> simp [c2B]
        have h3 : bB * r = r.1.e1 • bB + r.1.a • c2B := by
          apply Alg.ext <;> simp [bB, c2B]
        have h4 : aB * r = r.1.e2 • aB + r.1.b • abB := by
          apply Alg.ext <;> simp [aB, abB]
        have h5 : cB * r = r.1.e2 • cB + r.1.c • c2B := by
          apply Alg.ext <;> simp [cB, c2B]
        have h6 : e1B * r = r.1.e1 • e1B + r.1.a • aB + r.1.ab • abB := by
          apply Alg.ext <;> simp [e1B, aB, abB]
        have h7 : e2B * r = r.1.e2 • e2B + r.1.b • bB + r.1.c • cB + r.1.c2 • c2B := by
          apply Alg.ext <;> simp [e2B, bB, cB, c2B]
        apply BMod.ext
        apply B.ext
        · change φ.fn (abB * r) = r.1.e1 * φ.fn abB
          rw [h1, map_smul, smul_eq_mul]
        · change φ.fn (c2B * r) = r.1.e2 * φ.fn c2B
          rw [h2, map_smul, smul_eq_mul]
        · change φ.fn (bB * r) = r.1.e1 * φ.fn bB + r.1.a * φ.fn c2B
          rw [h3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · change φ.fn (aB * r) = r.1.e2 * φ.fn aB + r.1.b * φ.fn abB
          rw [h4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · change φ.fn (cB * r) = r.1.e2 * φ.fn cB + r.1.c * φ.fn c2B
          rw [h5, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · change φ.fn (e1B * r) = r.1.e1 * φ.fn e1B + r.1.ab * φ.fn abB + r.1.a * φ.fn aB
          rw [h6, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            smul_eq_mul]
          ring
        · change φ.fn (e2B * r) = r.1.e2 * φ.fn e2B + r.1.c2 * φ.fn c2B + r.1.b * φ.fn bB +
            r.1.c * φ.fn cB
          rw [h7, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring }
  refine injective_of_retract i p fun y => ?_
  cases y with | mk y =>
  apply BMod.ext
  apply B.ext <;> dsimp [i, p, e1B, e2B, aB, bB, cB, abB, c2B] <;> simp

private structure Ce4 where
  c4 : ℚ
  cu : ℚ

private lemma Ce4.ext {x y : Ce4} (h1 : x.c4 = y.c4) (h2 : x.cu = y.cu) : x = y := by
  cases x; cases y; congr

private instance : Zero Ce4 := ⟨⟨0, 0⟩⟩
private instance : Add Ce4 := ⟨fun x y => ⟨x.c4 + y.c4, x.cu + y.cu⟩⟩
private instance : Neg Ce4 := ⟨fun x => ⟨-x.c4, -x.cu⟩⟩
private instance : Sub Ce4 := ⟨fun x y => ⟨x.c4 - y.c4, x.cu - y.cu⟩⟩
private instance : SMul Alg Ce4 := ⟨fun r x => ⟨r.2.e4 * x.c4, r.2.e3 * x.cu + r.2.u * x.c4⟩⟩

@[local simp] private lemma Ce4.zero_c4 : (0 : Ce4).c4 = 0 := rfl
@[local simp] private lemma Ce4.zero_cu : (0 : Ce4).cu = 0 := rfl
@[local simp] private lemma Ce4.add_c4 (x y : Ce4) : (x + y).c4 = x.c4 + y.c4 := rfl
@[local simp] private lemma Ce4.add_cu (x y : Ce4) : (x + y).cu = x.cu + y.cu := rfl
@[local simp] private lemma Ce4.neg_c4 (x : Ce4) : (-x).c4 = -x.c4 := rfl
@[local simp] private lemma Ce4.neg_cu (x : Ce4) : (-x).cu = -x.cu := rfl
@[local simp] private lemma Ce4.sub_c4 (x y : Ce4) : (x - y).c4 = x.c4 - y.c4 := rfl
@[local simp] private lemma Ce4.sub_cu (x y : Ce4) : (x - y).cu = x.cu - y.cu := rfl
@[local simp] private lemma Ce4.smul_c4 (r : Alg) (x : Ce4) : (r • x).c4 = r.2.e4 * x.c4 := rfl
@[local simp] private lemma Ce4.smul_cu (r : Alg) (x : Ce4) : (r • x).cu = r.2.e3 * x.cu + r.2.u * x.c4 := rfl

private instance : AddCommGroup Ce4 where
  add_assoc x y z := by apply Ce4.ext <;> simp [add_assoc]
  zero_add x := by apply Ce4.ext <;> simp
  add_zero x := by apply Ce4.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply Ce4.ext <;> simp
  add_comm x y := by apply Ce4.ext <;> simp [add_comm]
  sub_eq_add_neg x y := by apply Ce4.ext <;> simp [sub_eq_add_neg]

private instance : Module Alg Ce4 where
  one_smul x := by apply Ce4.ext <;> simp
  mul_smul r s x := by apply Ce4.ext <;> simp <;> ring
  smul_zero r := by apply Ce4.ext <;> simp
  smul_add r x y := by apply Ce4.ext <;> simp <;> ring
  add_smul r s x := by apply Ce4.ext <;> simp <;> ring
  zero_smul x := by apply Ce4.ext <;> simp

private lemma injective_Ce4 : Module.Injective Alg Ce4 := by
  have := injective_coind Alg
  let e3C : Alg := (0, ⟨1, 0, 0, 0, 0⟩)
  let uC : Alg := (0, ⟨0, 0, 0, 1, 0⟩)
  let i : Ce4 →ₗ[Alg] Coind Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => x.2.e3 * y.cu + x.2.u * y.c4
        map_add' := fun x1 x2 => by simp; ring
        map_smul' := fun q x => by simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e3 * (y1 + y2).cu + x.2.u * (y1 + y2).c4 =
          (x.2.e3 * y1.cu + x.2.u * y1.c4) + (x.2.e3 * y2.cu + x.2.u * y2.c4)
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e3 * (r • y).cu + x.2.u * (r • y).c4 =
          (x * r).2.e3 * y.cu + (x * r).2.u * y.c4
        simp; ring }
  let p : Coind Alg →ₗ[Alg] Ce4 :=
    { toFun := fun φ => ⟨φ.fn uC, φ.fn e3C⟩
      map_add' := fun φ ψ => by apply Ce4.ext <;> rfl
      map_smul' := fun r φ => by
        have hu : uC * r = r.2.e4 • uC := by
          apply Alg.ext <;> simp [uC]
        have he3 : e3C * r = r.2.e3 • e3C + r.2.u • uC := by
          apply Alg.ext <;> simp [e3C, uC]
        apply Ce4.ext
        · change φ.fn (uC * r) = r.2.e4 * φ.fn uC
          rw [hu, map_smul, smul_eq_mul]
        · change φ.fn (e3C * r) = r.2.e3 * φ.fn e3C + r.2.u * φ.fn uC
          rw [he3, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] }
  refine injective_of_retract i p fun y => ?_
  apply Ce4.ext <;> dsimp [i, p, e3C, uC] <;> ring

private structure Ce5 where
  c5 : ℚ
  cv : ℚ

private lemma Ce5.ext {x y : Ce5} (h1 : x.c5 = y.c5) (h2 : x.cv = y.cv) : x = y := by
  cases x; cases y; congr

private instance : Zero Ce5 := ⟨⟨0, 0⟩⟩
private instance : Add Ce5 := ⟨fun x y => ⟨x.c5 + y.c5, x.cv + y.cv⟩⟩
private instance : Neg Ce5 := ⟨fun x => ⟨-x.c5, -x.cv⟩⟩
private instance : Sub Ce5 := ⟨fun x y => ⟨x.c5 - y.c5, x.cv - y.cv⟩⟩
private instance : SMul Alg Ce5 := ⟨fun r x => ⟨r.2.e5 * x.c5, r.2.e4 * x.cv + r.2.v * x.c5⟩⟩

@[local simp] private lemma Ce5.zero_c5 : (0 : Ce5).c5 = 0 := rfl
@[local simp] private lemma Ce5.zero_cv : (0 : Ce5).cv = 0 := rfl
@[local simp] private lemma Ce5.add_c5 (x y : Ce5) : (x + y).c5 = x.c5 + y.c5 := rfl
@[local simp] private lemma Ce5.add_cv (x y : Ce5) : (x + y).cv = x.cv + y.cv := rfl
@[local simp] private lemma Ce5.neg_c5 (x : Ce5) : (-x).c5 = -x.c5 := rfl
@[local simp] private lemma Ce5.neg_cv (x : Ce5) : (-x).cv = -x.cv := rfl
@[local simp] private lemma Ce5.sub_c5 (x y : Ce5) : (x - y).c5 = x.c5 - y.c5 := rfl
@[local simp] private lemma Ce5.sub_cv (x y : Ce5) : (x - y).cv = x.cv - y.cv := rfl
@[local simp] private lemma Ce5.smul_c5 (r : Alg) (x : Ce5) : (r • x).c5 = r.2.e5 * x.c5 := rfl
@[local simp] private lemma Ce5.smul_cv (r : Alg) (x : Ce5) : (r • x).cv = r.2.e4 * x.cv + r.2.v * x.c5 := rfl

private instance : AddCommGroup Ce5 where
  add_assoc x y z := by apply Ce5.ext <;> simp [add_assoc]
  zero_add x := by apply Ce5.ext <;> simp
  add_zero x := by apply Ce5.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply Ce5.ext <;> simp
  add_comm x y := by apply Ce5.ext <;> simp [add_comm]
  sub_eq_add_neg x y := by apply Ce5.ext <;> simp [sub_eq_add_neg]

private instance : Module Alg Ce5 where
  one_smul x := by apply Ce5.ext <;> simp
  mul_smul r s x := by apply Ce5.ext <;> simp <;> ring
  smul_zero r := by apply Ce5.ext <;> simp
  smul_add r x y := by apply Ce5.ext <;> simp <;> ring
  add_smul r s x := by apply Ce5.ext <;> simp <;> ring
  zero_smul x := by apply Ce5.ext <;> simp

private lemma injective_Ce5 : Module.Injective Alg Ce5 := by
  have := injective_coind Alg
  let e4C : Alg := (0, ⟨0, 1, 0, 0, 0⟩)
  let vC : Alg := (0, ⟨0, 0, 0, 0, 1⟩)
  let i : Ce5 →ₗ[Alg] Coind Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => x.2.e4 * y.cv + x.2.v * y.c5
        map_add' := fun x1 x2 => by simp; ring
        map_smul' := fun q x => by simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e4 * (y1 + y2).cv + x.2.v * (y1 + y2).c5 =
          (x.2.e4 * y1.cv + x.2.v * y1.c5) + (x.2.e4 * y2.cv + x.2.v * y2.c5)
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e4 * (r • y).cv + x.2.v * (r • y).c5 =
          (x * r).2.e4 * y.cv + (x * r).2.v * y.c5
        simp; ring }
  let p : Coind Alg →ₗ[Alg] Ce5 :=
    { toFun := fun φ => ⟨φ.fn vC, φ.fn e4C⟩
      map_add' := fun φ ψ => by apply Ce5.ext <;> rfl
      map_smul' := fun r φ => by
        have hv : vC * r = r.2.e5 • vC := by
          apply Alg.ext <;> simp [vC]
        have he4 : e4C * r = r.2.e4 • e4C + r.2.v • vC := by
          apply Alg.ext <;> simp [e4C, vC]
        apply Ce5.ext
        · change φ.fn (vC * r) = r.2.e5 * φ.fn vC
          rw [hv, map_smul, smul_eq_mul]
        · change φ.fn (e4C * r) = r.2.e4 * φ.fn e4C + r.2.v * φ.fn vC
          rw [he4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] }
  refine injective_of_retract i p fun y => ?_
  apply Ce5.ext <;> dsimp [i, p, e4C, vC] <;> ring

private structure S5 where
  val : ℚ

private lemma S5.ext {x y : S5} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero S5 := ⟨⟨0⟩⟩
private instance : Add S5 := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg S5 := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub S5 := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul Alg S5 := ⟨fun r x => ⟨r.2.e5 * x.val⟩⟩

@[local simp] private lemma S5.zero_val : (0 : S5).val = 0 := rfl
@[local simp] private lemma S5.add_val (x y : S5) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma S5.neg_val (x : S5) : (-x).val = -x.val := rfl
@[local simp] private lemma S5.sub_val (x y : S5) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma S5.smul_val (r : Alg) (x : S5) : (r • x).val = r.2.e5 * x.val := rfl

private instance : AddCommGroup S5 where
  add_assoc x y z := by apply S5.ext; simp [add_assoc]
  zero_add x := by apply S5.ext; simp
  add_zero x := by apply S5.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply S5.ext; simp
  add_comm x y := by apply S5.ext; simp [add_comm]
  sub_eq_add_neg x y := by apply S5.ext; simp [sub_eq_add_neg]

private instance : Module Alg S5 where
  one_smul x := by apply S5.ext; simp
  mul_smul r s x := by apply S5.ext; simp; ring
  smul_zero r := by apply S5.ext; simp
  smul_add r x y := by apply S5.ext; simp; ring
  add_smul r s x := by apply S5.ext; simp; ring
  zero_smul x := by apply S5.ext; simp

private lemma injective_S5 : Module.Injective Alg S5 := by
  have := injective_coind Alg
  let e5C : Alg := (0, ⟨0, 0, 1, 0, 0⟩)
  let i : S5 →ₗ[Alg] Coind Alg :=
    { toFun := fun y => ⟨{
        toFun := fun x => x.2.e5 * y.val
        map_add' := fun x1 x2 => by simp; ring
        map_smul' := fun q x => by simp; ring }⟩
      map_add' := fun y1 y2 => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e5 * (y1 + y2).val = x.2.e5 * y1.val + x.2.e5 * y2.val
        simp; ring
      map_smul' := fun r y => by
        congr 1; refine LinearMap.ext fun x => ?_
        change x.2.e5 * (r • y).val = (x * r).2.e5 * y.val
        simp; ring }
  let p : Coind Alg →ₗ[Alg] S5 :=
    { toFun := fun φ => ⟨φ.fn e5C⟩
      map_add' := fun φ ψ => rfl
      map_smul' := fun r φ => by
        have he5 : e5C * r = r.2.e5 • e5C := by
          apply Alg.ext <;> simp [e5C]
        apply S5.ext
        change φ.fn (e5C * r) = r.2.e5 * φ.fn e5C
        rw [he5, map_smul, smul_eq_mul] }
  refine injective_of_retract i p fun y => ?_
  apply S5.ext; dsimp [i, p, e5C]; ring

private structure Ce3 where
  val : ℚ

private lemma Ce3.ext {x y : Ce3} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero Ce3 := ⟨⟨0⟩⟩
private instance : Add Ce3 := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg Ce3 := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub Ce3 := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul Alg Ce3 := ⟨fun r x => ⟨r.2.e3 * x.val⟩⟩

@[local simp] private lemma Ce3.zero_val : (0 : Ce3).val = 0 := rfl
@[local simp] private lemma Ce3.add_val (x y : Ce3) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma Ce3.neg_val (x : Ce3) : (-x).val = -x.val := rfl
@[local simp] private lemma Ce3.sub_val (x y : Ce3) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma Ce3.smul_val (r : Alg) (x : Ce3) : (r • x).val = r.2.e3 * x.val := rfl

private instance : AddCommGroup Ce3 where
  add_assoc x y z := by apply Ce3.ext; simp [add_assoc]
  zero_add x := by apply Ce3.ext; simp
  add_zero x := by apply Ce3.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply Ce3.ext; simp
  add_comm x y := by apply Ce3.ext; simp [add_comm]
  sub_eq_add_neg x y := by apply Ce3.ext; simp [sub_eq_add_neg]

private instance : Module Alg Ce3 where
  one_smul x := by apply Ce3.ext; simp
  mul_smul r s x := by apply Ce3.ext; simp; ring
  smul_zero r := by apply Ce3.ext; simp
  smul_add r x y := by apply Ce3.ext; simp; ring
  add_smul r s x := by apply Ce3.ext; simp; ring
  zero_smul x := by apply Ce3.ext; simp

private lemma hasInjDimLeTwo_Alg : HasInjDimLeTwo Alg Alg := by
  let I0 := BMod × Ce4 × Ce5 × Ce4
  have : Module.Injective Alg BMod := injective_BMod
  have : Module.Injective Alg Ce4 := injective_Ce4
  have : Module.Injective Alg Ce5 := injective_Ce5
  have : Module.Injective Alg S5 := injective_S5
  have : Module.Injective Alg (Ce5 × Ce4) := injective_prod
  have : Module.Injective Alg (Ce4 × Ce5 × Ce4) := injective_prod
  have : Module.Injective Alg I0 := injective_prod
  let f : Alg →ₗ[Alg] I0 :=
    { toFun := fun x => (⟨x.1⟩, ⟨x.2.e4, x.2.u⟩, ⟨x.2.e5, x.2.v⟩, ⟨0, x.2.e3⟩)
      map_add' := fun x y => by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply Ce4.ext <;> rfl
        · apply Ce5.ext <;> rfl
        · apply Ce4.ext
          · change (0 : ℚ) = 0 + 0; ring
          · rfl
      map_smul' := fun r x => by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
        · apply Ce4.ext <;> rfl
        · apply Ce5.ext <;> rfl
        · apply Ce4.ext
          · change (0 : ℚ) = r.2.e4 * 0; ring
          · change r.2.e3 * x.2.e3 = r.2.e3 * x.2.e3 + r.2.u * 0; ring }
  let g : I0 →ₗ[Alg] Ce5 :=
    { toFun := fun z => ⟨0, z.2.2.2.c4⟩
      map_add' := fun z1 z2 => by
        apply Ce5.ext
        · change (0 : ℚ) = 0 + 0; ring
        · rfl
      map_smul' := fun r z => by
        apply Ce5.ext
        · change (0 : ℚ) = r.2.e5 * 0; ring
        · change r.2.e4 * z.2.2.2.c4 = r.2.e4 * z.2.2.2.c4 + r.2.v * 0; ring }
  let h : Ce5 →ₗ[Alg] S5 :=
    { toFun := fun w => ⟨w.c5⟩
      map_add' := fun w1 w2 => rfl
      map_smul' := fun r w => rfl }
  refine ⟨I0, Ce5, S5, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f, g, h, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (fun z : I0 => z.1.val) hxy
    have h2 := congrArg (fun z : I0 => z.2.1.c4) hxy
    have h3 := congrArg (fun z : I0 => z.2.1.cu) hxy
    have h4 := congrArg (fun z : I0 => z.2.2.1.c5) hxy
    have h5 := congrArg (fun z : I0 => z.2.2.1.cv) hxy
    have h6 := congrArg (fun z : I0 => z.2.2.2.cu) hxy
    exact Prod.ext h1 (C.ext h6 h2 h4 h3 h5)
  · intro s
    exact ⟨⟨s.val, 0⟩, rfl⟩
  · ext ⟨⟨b⟩, ⟨c4, cu⟩, ⟨c5, cv⟩, ⟨d4, d3⟩⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, f, g, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hz
      have hd4 : d4 = 0 := congrArg Ce5.cv hz
      subst hd4
      exact ⟨(b, ⟨d3, c4, c5, cu, cv⟩), rfl⟩
    · rintro ⟨x, hx⟩
      have hd4 : d4 = 0 := (congrArg (fun z : I0 => z.2.2.2.c4) hx).symm
      apply Ce5.ext
      · rfl
      · exact hd4
  · ext ⟨c5, cv⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, g, h, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hw
      have hc5 : c5 = 0 := congrArg S5.val hw
      subst hc5
      exact ⟨(0, 0, 0, ⟨cv, 0⟩), rfl⟩
    · rintro ⟨z, hz⟩
      apply S5.ext
      exact (congrArg Ce5.c5 hz).symm

private lemma not_hasInjDimLeOne_Alg : ¬ HasInjDimLeOne Alg Alg := by
  rintro ⟨E0, E1, _, _, hE0, _, _, hE1, ι', δ', hι'_inj, hδ'_surj, hexact⟩
  let e3C : Alg := (0, ⟨1, 0, 0, 0, 0⟩)
  let uC : Alg := (0, ⟨0, 0, 0, 1, 0⟩)
  let vC : Alg := (0, ⟨0, 0, 0, 0, 1⟩)
  let ι : Ce3 →ₗ[Alg] Ce4 :=
    { toFun := fun x => ⟨0, x.val⟩
      map_add' := fun x y => by apply Ce4.ext <;> simp
      map_smul' := fun r x => by apply Ce4.ext <;> simp }
  have hι_inj : Function.Injective ι := fun x y hxy => Ce3.ext (congrArg Ce4.cu hxy)
  let j : Ce3 →ₗ[Alg] Alg :=
    { toFun := fun x => (0, ⟨x.val, 0, 0, 0, 0⟩)
      map_add' := fun x y => by apply Alg.ext <;> simp
      map_smul' := fun r x => by
        apply Alg.ext <;> simp }
  rcases hE0.out ι hι_inj (ι'.comp j) with ⟨f0, hf0⟩
  have hf0_u : f0 ⟨0, 1⟩ = ι' e3C := hf0 ⟨1⟩
  have hδ'f0_u : δ' (f0 ⟨0, 1⟩) = 0 := by
    rw [hf0_u]
    have : ι' e3C ∈ LinearMap.ker δ' := by rw [hexact]; exact ⟨e3C, rfl⟩
    exact this
  let S4 := Submodule.span Alg ({(⟨0, 1⟩ : Ce5)} : Set Ce5)
  have hS4_mem : ∀ m : Ce5, m ∈ S4 ↔ m.c5 = 0 := by
    intro m
    constructor
    · intro hm
      refine Submodule.span_induction (p := fun w _ => w.c5 = 0) ?_ rfl ?_ ?_ hm
      · rintro w hw
        rw [Set.mem_singleton_iff] at hw
        subst hw
        rfl
      · intro w1 w2 _ _ h1 h2
        change w1.c5 + w2.c5 = 0
        rw [h1, h2, add_zero]
      · intro r w _ hw
        change r.2.e5 * w.c5 = 0
        rw [hw, mul_zero]
    · intro hm
      have hsm : ((0, ⟨0, m.cv, 0, 0, 0⟩) : Alg) • (⟨0, 1⟩ : Ce5) = m := by
        apply Ce5.ext
        · change (0 : ℚ) * 0 = m.c5; rw [hm]; ring
        · change m.cv * 1 + 0 * 0 = m.cv; ring
      rw [← hsm]
      exact Submodule.smul_mem S4 _ (Submodule.subset_span rfl)
  let gS4 : S4 →ₗ[Alg] E1 :=
    { toFun := fun m => algebraMap ℚ Alg m.1.cv • δ' (f0 ⟨1, 0⟩)
      map_add' := fun m1 m2 => by
        change algebraMap ℚ Alg (m1.1.cv + m2.1.cv) • _ = _
        rw [map_add, add_smul]
      map_smul' := fun r m => by
        have hmc5 : m.1.c5 = 0 := (hS4_mem m.1).mp m.2
        have hcv : (r • m.1).cv = r.2.e4 * m.1.cv := by
          change r.2.e4 * m.1.cv + r.2.v * m.1.c5 = _
          rw [hmc5, mul_zero, add_zero]
        have hr_e4 : r • (⟨1, 0⟩ : Ce4) =
            algebraMap ℚ Alg r.2.e4 • (⟨1, 0⟩ : Ce4) +
            algebraMap ℚ Alg r.2.u • (⟨0, 1⟩ : Ce4) := by
          apply Ce4.ext <;> simp
        have hcomm : r * algebraMap ℚ Alg m.1.cv = algebraMap ℚ Alg m.1.cv * r :=
          (Algebra.commutes _ _).symm
        change algebraMap ℚ Alg (r • m.1).cv • δ' (f0 ⟨1, 0⟩) =
          r • (algebraMap ℚ Alg m.1.cv • δ' (f0 ⟨1, 0⟩))
        rw [hcv, mul_comm, map_mul, mul_smul]
        calc algebraMap ℚ Alg m.1.cv • (algebraMap ℚ Alg r.2.e4 • δ' (f0 ⟨1, 0⟩))
            = algebraMap ℚ Alg m.1.cv • (r • δ' (f0 ⟨1, 0⟩)) := by
              congr 1
              symm
              rw [← δ'.map_smul, ← f0.map_smul, hr_e4, map_add, map_add, map_smul, map_smul,
                map_smul, map_smul, hδ'f0_u, smul_zero, add_zero]
          _ = r • (algebraMap ℚ Alg m.1.cv • δ' (f0 ⟨1, 0⟩)) := by
              rw [← mul_smul, ← mul_smul, hcomm] }
  rcases hE1.out S4.subtype Subtype.val_injective gS4 with ⟨f1, hf1⟩
  have hf1_v : f1 ⟨0, 1⟩ = δ' (f0 ⟨1, 0⟩) := by
    have hmem : (⟨0, 1⟩ : Ce5) ∈ S4 := Submodule.subset_span rfl
    have h : f1 ⟨0, 1⟩ = algebraMap ℚ Alg (1 : ℚ) • δ' (f0 ⟨1, 0⟩) := hf1 ⟨⟨0, 1⟩, hmem⟩
    rw [map_one, one_smul] at h
    exact h
  rcases hδ'_surj (f1 ⟨1, 0⟩) with ⟨y, hy⟩
  have hvy : δ' (f0 ⟨1, 0⟩ - vC • y) = 0 := by
    rw [map_sub, δ'.map_smul, hy, ← f1.map_smul]
    have hv1 : vC • (⟨1, 0⟩ : Ce5) = ⟨0, 1⟩ := by
      apply Ce5.ext <;> simp [vC]
    rw [hv1, hf1_v, sub_self]
  have hker : f0 ⟨1, 0⟩ - vC • y ∈ LinearMap.range ι' := by
    rw [← hexact]; exact hvy
  rcases hker with ⟨z, hz⟩
  have huv : uC * vC = 0 := by
    apply Alg.ext <;> simp [uC, vC]
  have hu1 : uC • (⟨1, 0⟩ : Ce4) = ⟨0, 1⟩ := by
    apply Ce4.ext <;> simp [uC]
  have huz : ι' (uC * z) = ι' e3C := by
    rw [show uC * z = uC • z from rfl, ι'.map_smul, hz, smul_sub, ← f0.map_smul, hu1, hf0_u,
      smul_smul, huv, zero_smul, sub_zero]
  have heq : uC * z = e3C := hι'_inj huz
  have h := congrArg (fun w : Alg => w.2.e3) heq
  simp [uC, e3C] at h

/-! Transport `HasInjDimTwo` from `Alg` to `Algᵐᵒᵖ` via `tauOpEquiv : Algᵐᵒᵖ ≃+* Alg` -/

private structure PullbackMod {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) where
  val : M

private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Zero M] :
    Zero (PullbackMod φ M) := ⟨⟨0⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Add M] :
    Add (PullbackMod φ M) := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Neg M] :
    Neg (PullbackMod φ M) := ⟨fun x => ⟨-x.val⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [Sub M] :
    Sub (PullbackMod φ M) := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type)
    [AddCommGroup M] [Module R2 M] : SMul R1 (PullbackMod φ M) := ⟨fun r x => ⟨φ r • x.val⟩⟩

private lemma PullbackMod.ext {R1 R2 : Type} [Ring R1] [Ring R2] {φ : R1 ≃+* R2} {M : Type}
    {x y : PullbackMod φ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

@[local simp] private lemma PullbackMod.zero_val {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Zero M] : (0 : PullbackMod φ M).val = 0 := rfl
@[local simp] private lemma PullbackMod.add_val {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Add M] (x y : PullbackMod φ M) :
    (x + y).val = x.val + y.val := rfl
@[local simp] private lemma PullbackMod.neg_val {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Neg M] (x : PullbackMod φ M) : (-x).val = -x.val := rfl
@[local simp] private lemma PullbackMod.sub_val {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [Sub M] (x y : PullbackMod φ M) :
    (x - y).val = x.val - y.val := rfl
@[local simp] private lemma PullbackMod.smul_val {R1 R2 : Type} [Ring R1] [Ring R2]
    {φ : R1 ≃+* R2} {M : Type} [AddCommGroup M] [Module R2 M] (r : R1) (x : PullbackMod φ M) :
    (r • x).val = φ r • x.val := rfl

private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type) [AddCommGroup M] :
    AddCommGroup (PullbackMod φ M) where
  add_assoc x y z := PullbackMod.ext (add_assoc x.val y.val z.val)
  zero_add x := PullbackMod.ext (zero_add x.val)
  add_zero x := PullbackMod.ext (add_zero x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := PullbackMod.ext (neg_add_cancel x.val)
  add_comm x y := PullbackMod.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := PullbackMod.ext (sub_eq_add_neg x.val y.val)

private instance {R1 R2 : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2) (M : Type)
    [AddCommGroup M] [Module R2 M] : Module R1 (PullbackMod φ M) where
  one_smul x := PullbackMod.ext (by simp)
  mul_smul r s x := PullbackMod.ext (by simp [map_mul, mul_smul])
  smul_zero r := PullbackMod.ext (by simp)
  smul_add r x y := PullbackMod.ext (by simp [smul_add])
  add_smul r s x := PullbackMod.ext (by simp [map_add, add_smul])
  zero_smul x := PullbackMod.ext (by simp)

private def pullMap {R1 R2 M N : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2)
    [AddCommGroup M] [Module R2 M] [AddCommGroup N] [Module R2 N]
    (f : M →ₗ[R2] N) : PullbackMod φ M →ₗ[R1] PullbackMod φ N where
  toFun x := ⟨f x.val⟩
  map_add' x y := PullbackMod.ext (f.map_add x.val y.val)
  map_smul' r x := PullbackMod.ext (f.map_smul (φ r) x.val)

private lemma injective_pullback {R1 R2 Q : Type} [Ring R1] [Ring R2] (φ : R1 ≃+* R2)
    [AddCommGroup Q] [Module R2 Q] [hQ : Module.Injective R2 Q] :
    Module.Injective R1 (PullbackMod φ Q) := by
  refine Module.Injective.mk fun {X Y} _ _ _ _ f hf g => ?_
  let f' : PullbackMod φ.symm X →ₗ[R2] PullbackMod φ.symm Y := pullMap φ.symm f
  have hf' : Function.Injective f' := fun x y hxy => by
    cases x; cases y; congr 1; exact hf (congrArg PullbackMod.val hxy)
  let g' : PullbackMod φ.symm X →ₗ[R2] Q :=
    { toFun := fun x => (g x.val).val
      map_add' := fun x y => by cases x; cases y; exact congrArg PullbackMod.val (g.map_add _ _)
      map_smul' := fun r x => by
        cases x with | mk xv =>
        have h := congrArg PullbackMod.val (g.map_smul (φ.symm r) xv)
        change (g (φ.symm r • xv)).val = r • (g xv).val
        rw [h]
        change φ (φ.symm r) • (g xv).val = r • (g xv).val
        rw [φ.apply_symm_apply] }
  rcases hQ.out f' hf' g' with ⟨h, hh⟩
  refine ⟨{
    toFun := fun y => ⟨h ⟨y⟩⟩
    map_add' := fun y1 y2 => by
      have := h.map_add ⟨y1⟩ ⟨y2⟩
      exact congrArg PullbackMod.mk this
    map_smul' := fun r y => by
      have h1 : (⟨r • y⟩ : PullbackMod φ.symm Y) = φ r • ⟨y⟩ := by
        change (⟨r • y⟩ : PullbackMod φ.symm Y) = ⟨φ.symm (φ r) • y⟩
        simp
      rw [h1, h.map_smul]
      rfl }, fun x => ?_⟩
  exact congrArg PullbackMod.mk (hh ⟨x⟩)

private def oppSelfEquiv : Alg ≃ₗ[Algᵐᵒᵖ] PullbackMod tauOpEquiv Alg where
  toFun x := ⟨tauOpEquiv (MulOpposite.op x)⟩
  invFun y := (tauOpEquiv.symm y.val).unop
  left_inv x := by
    change (tauOpEquiv.symm (tauOpEquiv (MulOpposite.op x))).unop = x
    simp
  right_inv y := by
    cases y with | mk y =>
    change (⟨tauOpEquiv (MulOpposite.op (tauOpEquiv.symm y).unop)⟩ : PullbackMod tauOpEquiv Alg) = _
    simp
  map_add' x y := by
    change (⟨tauOpEquiv (MulOpposite.op (x + y))⟩ : PullbackMod tauOpEquiv Alg) =
      ⟨tauOpEquiv (MulOpposite.op x) + tauOpEquiv (MulOpposite.op y)⟩
    rw [MulOpposite.op_add, map_add]
  map_smul' r x := by
    change (⟨tauOpEquiv (MulOpposite.op (x * r.unop))⟩ : PullbackMod tauOpEquiv Alg) =
      ⟨tauOpEquiv r * tauOpEquiv (MulOpposite.op x)⟩
    have h : MulOpposite.op (x * r.unop) = r * MulOpposite.op x := by
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
    rw [h, map_mul]

private lemma hasInjDimTwo_Alg_op : HasInjDimTwo Algᵐᵒᵖ Alg := by
  constructor
  · rcases hasInjDimLeTwo_Alg with ⟨I0, I1, I2, _, _, hI0, _, _, hI1, _, _, hI2, f, g, h,
      hf, hh, hfg, hgh⟩
    have : Module.Injective Algᵐᵒᵖ (PullbackMod tauOpEquiv I0) := injective_pullback tauOpEquiv
    have : Module.Injective Algᵐᵒᵖ (PullbackMod tauOpEquiv I1) := injective_pullback tauOpEquiv
    have : Module.Injective Algᵐᵒᵖ (PullbackMod tauOpEquiv I2) := injective_pullback tauOpEquiv
    let f' : Alg →ₗ[Algᵐᵒᵖ] PullbackMod tauOpEquiv I0 :=
      (pullMap tauOpEquiv f).comp oppSelfEquiv.toLinearMap
    let g' : PullbackMod tauOpEquiv I0 →ₗ[Algᵐᵒᵖ] PullbackMod tauOpEquiv I1 :=
      pullMap tauOpEquiv g
    let h' : PullbackMod tauOpEquiv I1 →ₗ[Algᵐᵒᵖ] PullbackMod tauOpEquiv I2 :=
      pullMap tauOpEquiv h
    refine ⟨PullbackMod tauOpEquiv I0, PullbackMod tauOpEquiv I1, PullbackMod tauOpEquiv I2,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, f', g', h', ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      exact oppSelfEquiv.injective (PullbackMod.mk.injEq _ _ |>.mpr
        (hf (congrArg PullbackMod.val hxy)))
    · intro z
      rcases hh z.val with ⟨w, hw⟩
      exact ⟨⟨w⟩, congrArg PullbackMod.mk hw⟩
    · ext ⟨z⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, f', g', pullMap, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hz
        have hgz : z ∈ LinearMap.ker g := congrArg PullbackMod.val hz
        rw [hfg] at hgz
        rcases hgz with ⟨a, ha⟩
        refine ⟨oppSelfEquiv.symm ⟨a⟩, ?_⟩
        rw [LinearEquiv.coe_coe, oppSelfEquiv.apply_symm_apply]
        exact congrArg PullbackMod.mk ha
      · rintro ⟨x, hx⟩
        have hval : f (oppSelfEquiv x).val = z := congrArg PullbackMod.val hx
        have hker : z ∈ LinearMap.ker g := by rw [hfg]; exact ⟨_, hval⟩
        exact congrArg PullbackMod.mk hker
    · ext ⟨z⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, g', h', pullMap, LinearMap.coe_mk,
        AddHom.coe_mk]
      constructor
      · intro hz
        have hhz : z ∈ LinearMap.ker h := congrArg PullbackMod.val hz
        rw [hgh] at hhz
        rcases hhz with ⟨w, hw⟩
        exact ⟨⟨w⟩, congrArg PullbackMod.mk hw⟩
      · rintro ⟨⟨w⟩, hw⟩
        have hker : z ∈ LinearMap.ker h := by rw [hgh]; exact ⟨w, congrArg PullbackMod.val hw⟩
        exact congrArg PullbackMod.mk hker
  · rintro ⟨E0, E1, _, _, hE0, _, _, hE1, f, g, hf, hg, hfg⟩
    apply not_hasInjDimLeOne_Alg
    have : Module.Injective Alg (PullbackMod tauOpEquiv.symm E0) :=
      injective_pullback tauOpEquiv.symm
    have : Module.Injective Alg (PullbackMod tauOpEquiv.symm E1) :=
      injective_pullback tauOpEquiv.symm
    let eBack : Alg →ₗ[Alg] PullbackMod tauOpEquiv.symm Alg :=
      { toFun := fun a => ⟨(oppSelfEquiv.symm ⟨a⟩)⟩
        map_add' := fun a1 a2 => by
          have h := oppSelfEquiv.symm.map_add ⟨a1⟩ ⟨a2⟩
          exact congrArg PullbackMod.mk h
        map_smul' := fun r a => by
          have h1 : (⟨r * a⟩ : PullbackMod tauOpEquiv Alg) =
              tauOpEquiv.symm r • ⟨a⟩ := by
            change (⟨r * a⟩ : PullbackMod tauOpEquiv Alg) = ⟨tauOpEquiv (tauOpEquiv.symm r) * a⟩
            simp
          have h2 := oppSelfEquiv.symm.map_smul (tauOpEquiv.symm r) ⟨a⟩
          rw [← h1] at h2
          exact congrArg PullbackMod.mk h2 }
    let f' : Alg →ₗ[Alg] PullbackMod tauOpEquiv.symm E0 :=
      (pullMap tauOpEquiv.symm f).comp eBack
    let g' : PullbackMod tauOpEquiv.symm E0 →ₗ[Alg] PullbackMod tauOpEquiv.symm E1 :=
      pullMap tauOpEquiv.symm g
    refine ⟨PullbackMod tauOpEquiv.symm E0, PullbackMod tauOpEquiv.symm E1,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      f', g', ?_, ?_, ?_⟩
    · intro a1 a2 ha
      have h1 : oppSelfEquiv.symm ⟨a1⟩ = oppSelfEquiv.symm ⟨a2⟩ :=
        hf (congrArg PullbackMod.val ha)
      exact congrArg PullbackMod.val (oppSelfEquiv.symm.injective h1)
    · intro z
      rcases hg z.val with ⟨w, hw⟩
      exact ⟨⟨w⟩, congrArg PullbackMod.mk hw⟩
    · ext ⟨z⟩
      simp only [LinearMap.mem_ker, LinearMap.mem_range, f', g', pullMap, eBack,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hz
        have hgz : z ∈ LinearMap.ker g := congrArg PullbackMod.val hz
        rw [hfg] at hgz
        rcases hgz with ⟨x, hx⟩
        refine ⟨(oppSelfEquiv x).val, ?_⟩
        have hsym : oppSelfEquiv.symm ⟨(oppSelfEquiv x).val⟩ = x := oppSelfEquiv.symm_apply_apply x
        rw [hsym]
        exact congrArg PullbackMod.mk hx
      · rintro ⟨a, ha⟩
        have hker : z ∈ LinearMap.ker g := by rw [hfg]; exact ⟨_, congrArg PullbackMod.val ha⟩
        exact congrArg PullbackMod.mk hker

private lemma hasGorensteinDimTwo_Alg : HasGorensteinDimTwo Alg :=
  ⟨⟨hasInjDimLeTwo_Alg, not_hasInjDimLeOne_Alg⟩, hasInjDimTwo_Alg_op⟩

/-! ### Part 5: Graded projectivity lemma and `¬ IsKoszul Alg algDeg` -/

private lemma graded_projective_lift
    {Q X Y : Type}
    [AddCommGroup Q] [Module Alg Q] [Module ℚ Q] [IsScalarTower ℚ Alg Q]
    [AddCommGroup X] [Module Alg X] [Module ℚ X] [IsScalarTower ℚ Alg X]
    [AddCommGroup Y] [Module Alg Y] [Module ℚ Y] [IsScalarTower ℚ Alg Y]
    {Qdeg : ℕ → Submodule ℚ Q} [DirectSum.Decomposition Qdeg]
    {Xdeg : ℕ → Submodule ℚ X} [DirectSum.Decomposition Xdeg]
    {Ydeg : ℕ → Submodule ℚ Y} [DirectSum.Decomposition Ydeg]
    (hQsmul : SetLike.GradedSMul algDeg Qdeg)
    (hXsmul : SetLike.GradedSMul algDeg Xdeg)
    [Module.Projective Alg Q]
    (p : X →ₗ[Alg] Y) (hp_deg : ∀ k x, x ∈ Xdeg k → p x ∈ Ydeg k)
    (g : Q →ₗ[Alg] Y) (hg_deg : ∀ k q, q ∈ Qdeg k → g q ∈ Ydeg k)
    (hrange : ∀ q, g q ∈ LinearMap.range p) :
    ∃ h : Q →ₗ[Alg] X, (∀ k q, q ∈ Qdeg k → h q ∈ Xdeg k) ∧ ∀ q, p (h q) = g q := by
  classical
  let pR : X →ₗ[Alg] LinearMap.range p := p.rangeRestrict
  let gR : Q →ₗ[Alg] LinearMap.range p := g.codRestrict (LinearMap.range p) hrange
  rcases Module.projective_lifting_property pR gR p.surjective_rangeRestrict with ⟨h0, hh0⟩
  have hph0 : ∀ q, p (h0 q) = g q := fun q =>
    congrArg Subtype.val (congrArg (fun φ : Q →ₗ[Alg] LinearMap.range p => φ q) hh0)
  let hLin : Q →ₗ[ℚ] X :=
    (DirectSum.toModule ℚ ℕ X fun i =>
      (Xdeg i).subtype.comp
        ((DirectSum.component ℚ ℕ (fun j => Xdeg j) i).comp
          ((DirectSum.decomposeLinearEquiv Xdeg).toLinearMap.comp
            ((h0.restrictScalars ℚ).comp (Qdeg i).subtype)))).comp
      (DirectSum.decomposeLinearEquiv Qdeg).toLinearMap
  have hLin_homog : ∀ {j : ℕ} {q : Q}, q ∈ Qdeg j →
      hLin q = (DirectSum.decompose Xdeg (h0 q) j : X) := by
    intro j q hq
    simp only [hLin, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Qdeg hq]
    rw [← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof]
    rfl
  have hLin_deg : ∀ k q, q ∈ Qdeg k → hLin q ∈ Xdeg k := by
    intro k q hq
    rw [hLin_homog hq]
    exact (DirectSum.decompose Xdeg (h0 q) k).2
  have hLin_smul_homog : ∀ {i j : ℕ} {a : Alg} {q : Q}, a ∈ algDeg i → q ∈ Qdeg j →
      hLin (a • q) = a • hLin q := by
    intro i j a q ha hq
    have haq : a • q ∈ Qdeg (i + j) := hQsmul.smul_mem ha hq
    rw [hLin_homog haq, hLin_homog hq, h0.map_smul]
    let d := DirectSum.decompose Xdeg (h0 q)
    have hsum : h0 q = ∑ k ∈ d.support, (d k : X) := (DirectSum.sum_support_decompose Xdeg (h0 q)).symm
    have hmul : a • h0 q = ∑ k ∈ d.support, a • (d k : X) := by
      conv_lhs => rw [hsum]
      rw [Finset.smul_sum]
    have hdec : (DirectSum.decompose Xdeg (a • h0 q) (i + j) : X) =
        ∑ k ∈ d.support, (DirectSum.decompose Xdeg (a • (d k : X)) (i + j) : X) := by
      rw [hmul]
      let φ : X →ₗ[ℚ] X :=
        (Xdeg (i + j)).subtype.comp ((DirectSum.component ℚ ℕ (fun l => Xdeg l) (i + j)).comp
          (DirectSum.decomposeLinearEquiv Xdeg).toLinearMap)
      exact map_sum φ _ _
    rw [hdec]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · exact DirectSum.decompose_of_mem_same Xdeg (hXsmul.smul_mem ha (d j).2)
      · intro k _ hkj
        exact DirectSum.decompose_of_mem_ne Xdeg (hXsmul.smul_mem ha (d k).2)
          (show i +ᵥ k ≠ i + j from by change i + k ≠ i + j; omega)
      · intro hnot; exact (hnot hj).elim
    · have hdj : (d j : X) = 0 := by
        have h0' : d j = 0 := by simpa [DFinsupp.mem_support_toFun] using hj
        exact congrArg Subtype.val h0'
      rw [hdj, smul_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      exact DirectSum.decompose_of_mem_ne Xdeg (hXsmul.smul_mem ha (d k).2)
        (show i +ᵥ k ≠ i + j from by change i + k ≠ i + j; omega)
  have hLin_smul : ∀ (a : Alg) (q : Q), hLin (a • q) = a • hLin q := by
    intro a q
    have hq_sum : q = ∑ j ∈ (DirectSum.decompose Qdeg q).support,
        (DirectSum.decompose Qdeg q j : Q) := (DirectSum.sum_support_decompose Qdeg q).symm
    conv_lhs => rw [← proj_sum a, hq_sum, Finset.smul_sum, map_sum]
    conv_rhs => rw [← proj_sum a, hq_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (DirectSum.decompose Qdeg q j).2
    rw [add_smul, add_smul, map_add, map_add, add_smul, add_smul,
      hLin_smul_homog (proj0_mem a) hj, hLin_smul_homog (proj1_mem a) hj,
      hLin_smul_homog (proj2_mem a) hj]
  have hp_eq : ∀ q : Q, p (hLin q) = g q := by
    intro q
    have hq_sum : q = ∑ j ∈ (DirectSum.decompose Qdeg q).support,
        (DirectSum.decompose Qdeg q j : Q) := (DirectSum.sum_support_decompose Qdeg q).symm
    conv_lhs => rw [hq_sum, map_sum, map_sum]
    conv_rhs => rw [hq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let qj : Q := (DirectSum.decompose Qdeg q j : Q)
    have hqj : qj ∈ Qdeg j := (DirectSum.decompose Qdeg q j).2
    rw [hLin_homog hqj]
    let d := DirectSum.decompose Xdeg (h0 qj)
    have hsum : h0 qj = ∑ k ∈ d.support, (d k : X) :=
      (DirectSum.sum_support_decompose Xdeg (h0 qj)).symm
    have hgp : g qj = ∑ k ∈ d.support, p (d k : X) := by
      rw [← hph0 qj, hsum, map_sum]
    have hdec_lhs : (DirectSum.decompose Ydeg (g qj) j : Y) = g qj :=
      DirectSum.decompose_of_mem_same Ydeg (hg_deg j qj hqj)
    have hdec_rhs : (DirectSum.decompose Ydeg (g qj) j : Y) =
        ∑ k ∈ d.support, (DirectSum.decompose Ydeg (p (d k : X)) j : Y) := by
      rw [hgp]
      let φ : Y →ₗ[ℚ] Y :=
        (Ydeg j).subtype.comp ((DirectSum.component ℚ ℕ (fun l => Ydeg l) j).comp
          (DirectSum.decomposeLinearEquiv Ydeg).toLinearMap)
      exact map_sum φ _ _
    rw [← hdec_lhs, hdec_rhs]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · exact (DirectSum.decompose_of_mem_same Ydeg (hp_deg j _ (d j).2)).symm
      · intro k _ hkj
        exact DirectSum.decompose_of_mem_ne Ydeg (hp_deg k _ (d k).2) hkj
      · intro hnot; exact (hnot hj).elim
    · have hdj : (d j : X) = 0 := by
        have h0' : d j = 0 := by simpa [DFinsupp.mem_support_toFun] using hj
        exact congrArg Subtype.val h0'
      rw [hdj, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      exact DirectSum.decompose_of_mem_ne Ydeg (hp_deg k _ (d k).2) hkj
  refine ⟨{
    toFun := hLin
    map_add' := hLin.map_add
    map_smul' := hLin_smul }, hLin_deg, hp_eq⟩

/-! Explicit graded modules `BE1`, `BE2`, `S1` for the minimal resolution of `S₁` -/

private structure BE1 where
  x1 : ℚ
  xb : ℚ
  xab : ℚ

private lemma BE1.ext {x y : BE1} (h1 : x.x1 = y.x1) (h2 : x.xb = y.xb)
    (h3 : x.xab = y.xab) : x = y := by
  cases x; cases y; congr

private instance : Zero BE1 := ⟨⟨0, 0, 0⟩⟩
private instance : Add BE1 := ⟨fun x y => ⟨x.x1 + y.x1, x.xb + y.xb, x.xab + y.xab⟩⟩
private instance : Neg BE1 := ⟨fun x => ⟨-x.x1, -x.xb, -x.xab⟩⟩
private instance : Sub BE1 := ⟨fun x y => ⟨x.x1 - y.x1, x.xb - y.xb, x.xab - y.xab⟩⟩
private instance : SMul ℚ BE1 := ⟨fun q x => ⟨q * x.x1, q * x.xb, q * x.xab⟩⟩
private instance : SMul Alg BE1 :=
  ⟨fun r x => ⟨r.1.e1 * x.x1, r.1.e2 * x.xb + r.1.b * x.x1,
    r.1.e1 * x.xab + r.1.ab * x.x1 + r.1.a * x.xb⟩⟩

@[local simp] private lemma BE1.zero_x1 : (0 : BE1).x1 = 0 := rfl
@[local simp] private lemma BE1.zero_xb : (0 : BE1).xb = 0 := rfl
@[local simp] private lemma BE1.zero_xab : (0 : BE1).xab = 0 := rfl
@[local simp] private lemma BE1.add_x1 (x y : BE1) : (x + y).x1 = x.x1 + y.x1 := rfl
@[local simp] private lemma BE1.add_xb (x y : BE1) : (x + y).xb = x.xb + y.xb := rfl
@[local simp] private lemma BE1.add_xab (x y : BE1) : (x + y).xab = x.xab + y.xab := rfl
@[local simp] private lemma BE1.neg_x1 (x : BE1) : (-x).x1 = -x.x1 := rfl
@[local simp] private lemma BE1.neg_xb (x : BE1) : (-x).xb = -x.xb := rfl
@[local simp] private lemma BE1.neg_xab (x : BE1) : (-x).xab = -x.xab := rfl
@[local simp] private lemma BE1.sub_x1 (x y : BE1) : (x - y).x1 = x.x1 - y.x1 := rfl
@[local simp] private lemma BE1.sub_xb (x y : BE1) : (x - y).xb = x.xb - y.xb := rfl
@[local simp] private lemma BE1.sub_xab (x y : BE1) : (x - y).xab = x.xab - y.xab := rfl
@[local simp] private lemma BE1.qsmul_x1 (q : ℚ) (x : BE1) : (q • x).x1 = q * x.x1 := rfl
@[local simp] private lemma BE1.qsmul_xb (q : ℚ) (x : BE1) : (q • x).xb = q * x.xb := rfl
@[local simp] private lemma BE1.qsmul_xab (q : ℚ) (x : BE1) : (q • x).xab = q * x.xab := rfl
@[local simp] private lemma BE1.smul_x1 (r : Alg) (x : BE1) : (r • x).x1 = r.1.e1 * x.x1 := rfl
@[local simp] private lemma BE1.smul_xb (r : Alg) (x : BE1) : (r • x).xb = r.1.e2 * x.xb + r.1.b * x.x1 := rfl
@[local simp] private lemma BE1.smul_xab (r : Alg) (x : BE1) : (r • x).xab = r.1.e1 * x.xab + r.1.ab * x.x1 + r.1.a * x.xb := rfl

private instance : AddCommGroup BE1 where
  add_assoc x y z := by apply BE1.ext <;> simp [add_assoc]
  zero_add x := by apply BE1.ext <;> simp
  add_zero x := by apply BE1.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply BE1.ext <;> simp
  add_comm x y := by apply BE1.ext <;> simp [add_comm]
  sub_eq_add_neg x y := by apply BE1.ext <;> simp [sub_eq_add_neg]

private instance : Module ℚ BE1 where
  one_smul x := by apply BE1.ext <;> simp
  mul_smul r s x := by apply BE1.ext <;> simp <;> ring
  smul_zero r := by apply BE1.ext <;> simp
  smul_add r x y := by apply BE1.ext <;> simp <;> ring
  add_smul r s x := by apply BE1.ext <;> simp <;> ring
  zero_smul x := by apply BE1.ext <;> simp

private instance : Module Alg BE1 where
  one_smul x := by apply BE1.ext <;> simp
  mul_smul r s x := by apply BE1.ext <;> simp <;> ring
  smul_zero r := by apply BE1.ext <;> simp
  smul_add r x y := by apply BE1.ext <;> simp <;> ring
  add_smul r s x := by apply BE1.ext <;> simp <;> ring
  zero_smul x := by apply BE1.ext <;> simp

private instance : IsScalarTower ℚ Alg BE1 where
  smul_assoc q r x := by apply BE1.ext <;> simp [mul_add]

private def be1Deg (s k : ℕ) : Submodule ℚ BE1 :=
  if k = s then
    { carrier := { x | x.xb = 0 ∧ x.xab = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else if k = s + 1 then
    { carrier := { x | x.x1 = 0 ∧ x.xab = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else if k = s + 2 then
    { carrier := { x | x.x1 = 0 ∧ x.xb = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else ⊥

private abbrev be1Decomp (s : ℕ) : DirectSum.Decomposition (be1Deg s) where
  decompose' x :=
    DirectSum.of (fun k => be1Deg s k) s ⟨⟨x.x1, 0, 0⟩, by simp [be1Deg]⟩ +
    DirectSum.of (fun k => be1Deg s k) (s + 1) ⟨⟨0, x.xb, 0⟩, by simp [be1Deg]⟩ +
    DirectSum.of (fun k => be1Deg s k) (s + 2) ⟨⟨0, 0, x.xab⟩, by simp [be1Deg]⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    apply BE1.ext <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      have h0 : (⟨⟨0, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s s) = 0 := rfl
      have h1 : (⟨⟨0, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s (s + 1)) = 0 := rfl
      have h2 : (⟨⟨0, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s (s + 2)) = 0 := rfl
      simp [h0, h1, h2]
    | of k x =>
      rcases x with ⟨x, hx⟩
      by_cases h0 : k = s
      · subst h0
        simp only [be1Deg, ↓reduceIte] at hx
        rcases hx with ⟨hxb, hxab⟩
        have h1 : (⟨⟨0, x.xb, 0⟩, by simp [be1Deg]⟩ : be1Deg k (k + 1)) = 0 := by
          apply Subtype.ext; apply BE1.ext <;> simp [hxb]
        have h2 : (⟨⟨0, 0, x.xab⟩, by simp [be1Deg]⟩ : be1Deg k (k + 2)) = 0 := by
          apply Subtype.ext; apply BE1.ext <;> simp [hxab]
        have h0' : (⟨⟨x.x1, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg k k) = ⟨x, by simp [be1Deg, hxb, hxab]⟩ := by
          apply Subtype.ext; apply BE1.ext <;> simp [hxb, hxab]
        simp [h1, h2, h0']
      · by_cases h1 : k = s + 1
        · subst h1
          simp only [be1Deg, Nat.add_eq_left, ↓reduceIte] at hx
          rcases hx with ⟨hx1, hxab⟩
          have h00 : (⟨⟨x.x1, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s s) = 0 := by
            apply Subtype.ext; apply BE1.ext <;> simp [hx1]
          have h20 : (⟨⟨0, 0, x.xab⟩, by simp [be1Deg]⟩ : be1Deg s (s + 2)) = 0 := by
            apply Subtype.ext; apply BE1.ext <;> simp [hxab]
          have h1' : (⟨⟨0, x.xb, 0⟩, by simp [be1Deg]⟩ : be1Deg s (s + 1)) =
              ⟨x, by simp [be1Deg, hx1, hxab]⟩ := by
            apply Subtype.ext; apply BE1.ext <;> simp [hx1, hxab]
          simp [h00, h20, h1']
        · by_cases h2 : k = s + 2
          · subst h2
            simp only [be1Deg, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
              ↓reduceIte] at hx
            rcases hx with ⟨hx1, hxb⟩
            have h00 : (⟨⟨x.x1, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s s) = 0 := by
              apply Subtype.ext; apply BE1.ext <;> simp [hx1]
            have h10 : (⟨⟨0, x.xb, 0⟩, by simp [be1Deg]⟩ : be1Deg s (s + 1)) = 0 := by
              apply Subtype.ext; apply BE1.ext <;> simp [hxb]
            have h2' : (⟨⟨0, 0, x.xab⟩, by simp [be1Deg]⟩ : be1Deg s (s + 2)) =
                ⟨x, by simp [be1Deg, hx1, hxb]⟩ := by
              apply Subtype.ext; apply BE1.ext <;> simp [hx1, hxb]
            simp [h00, h10, h2']
          · simp only [be1Deg, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hx
            subst hx
            have h0' : (⟨⟨0, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s s) = 0 := rfl
            have h1' : (⟨⟨0, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s (s + 1)) = 0 := rfl
            have h2' : (⟨⟨0, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s (s + 2)) = 0 := rfl
            have hk0 : (⟨0, hx⟩ : be1Deg s k) = 0 := rfl
            simp [h0', h1', h2', hk0]
    | add d1 d2 ih1 ih2 =>
      rw [map_add]
      have hadd : ∀ a b : BE1,
          (DirectSum.of (fun k => be1Deg s k) s ⟨⟨(a + b).x1, 0, 0⟩, by simp [be1Deg]⟩ +
           DirectSum.of (fun k => be1Deg s k) (s + 1) ⟨⟨0, (a + b).xb, 0⟩, by simp [be1Deg]⟩ +
           DirectSum.of (fun k => be1Deg s k) (s + 2) ⟨⟨0, 0, (a + b).xab⟩, by simp [be1Deg]⟩) =
          (DirectSum.of (fun k => be1Deg s k) s ⟨⟨a.x1, 0, 0⟩, by simp [be1Deg]⟩ +
           DirectSum.of (fun k => be1Deg s k) (s + 1) ⟨⟨0, a.xb, 0⟩, by simp [be1Deg]⟩ +
           DirectSum.of (fun k => be1Deg s k) (s + 2) ⟨⟨0, 0, a.xab⟩, by simp [be1Deg]⟩) +
          (DirectSum.of (fun k => be1Deg s k) s ⟨⟨b.x1, 0, 0⟩, by simp [be1Deg]⟩ +
           DirectSum.of (fun k => be1Deg s k) (s + 1) ⟨⟨0, b.xb, 0⟩, by simp [be1Deg]⟩ +
           DirectSum.of (fun k => be1Deg s k) (s + 2) ⟨⟨0, 0, b.xab⟩, by simp [be1Deg]⟩) := by
        intro a b
        have hp0 : (⟨⟨(a + b).x1, 0, 0⟩, by simp [be1Deg]⟩ : be1Deg s s) =
            ⟨⟨a.x1, 0, 0⟩, by simp [be1Deg]⟩ + ⟨⟨b.x1, 0, 0⟩, by simp [be1Deg]⟩ := by
          apply Subtype.ext; apply BE1.ext <;> simp
        have hp1 : (⟨⟨0, (a + b).xb, 0⟩, by simp [be1Deg]⟩ : be1Deg s (s + 1)) =
            ⟨⟨0, a.xb, 0⟩, by simp [be1Deg]⟩ + ⟨⟨0, b.xb, 0⟩, by simp [be1Deg]⟩ := by
          apply Subtype.ext; apply BE1.ext <;> simp
        have hp2 : (⟨⟨0, 0, (a + b).xab⟩, by simp [be1Deg]⟩ : be1Deg s (s + 2)) =
            ⟨⟨0, 0, a.xab⟩, by simp [be1Deg]⟩ + ⟨⟨0, 0, b.xab⟩, by simp [be1Deg]⟩ := by
          apply Subtype.ext; apply BE1.ext <;> simp
        rw [hp0, hp1, hp2, map_add, map_add, map_add]
        abel
      exact (hadd _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private lemma be1_gradedSMul (s : ℕ) : SetLike.GradedSMul algDeg (be1Deg s) := by
  refine ⟨fun {i j a x} ha hx => ?_⟩
  change a • x ∈ be1Deg s (i + j)
  by_cases hj0 : j = s
  · subst hj0
    simp only [be1Deg, ↓reduceIte] at hx
    rcases hx with ⟨hxb, hxab⟩
    rcases i with _ | _ | _ | i
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
      simp only [zero_add, be1Deg, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxb, hxab, ha1, ha2, ha4]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
      simp only [show 1 + j = j + 1 by omega, be1Deg, show j + 1 ≠ j by omega, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxb, hxab, ha1, ha3]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
      simp only [show 2 + j = j + 2 by omega, be1Deg, show j + 2 ≠ j by omega,
        show j + 2 ≠ j + 1 by omega, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxb, ha1, ha2, ha4]
    · have : a = 0 := ha; subst this; simp
  · by_cases hj1 : j = s + 1
    · subst hj1
      simp only [be1Deg, show s + 1 ≠ s by omega, ↓reduceIte] at hx
      rcases hx with ⟨hx1, hxab⟩
      rcases i with _ | _ | _ | i
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
        simp only [zero_add, be1Deg, show s + 1 ≠ s by omega, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> simp [hx1, hxab, ha1, ha4]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
        simp only [show 1 + (s + 1) = s + 2 by omega, be1Deg, show s + 2 ≠ s by omega,
          show s + 2 ≠ s + 1 by omega, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> simp [hx1, ha1, ha2]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
        have h0 : a • x = 0 := by
          apply BE1.ext <;> simp [hx1, hxab, ha1, ha2, ha3]
        rw [h0]; exact Submodule.zero_mem _
      · have : a = 0 := ha; subst this; simp
    · by_cases hj2 : j = s + 2
      · subst hj2
        simp only [be1Deg, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega, ↓reduceIte] at hx
        rcases hx with ⟨hx1, hxb⟩
        rcases i with _ | _ | _ | i
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
          simp only [zero_add, be1Deg, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
            ↓reduceIte]
          refine ⟨?_, ?_⟩ <;> simp [hx1, hxb]
        · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
          have h0 : a • x = 0 := by
            apply BE1.ext <;> simp [hx1, hxb, ha1]
          rw [h0]; exact Submodule.zero_mem _
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
          have h0 : a • x = 0 := by
            apply BE1.ext <;> simp [hx1, hxb, ha1]
          rw [h0]; exact Submodule.zero_mem _
        · have : a = 0 := ha; subst this; simp
      · simp only [be1Deg, hj0, hj1, hj2, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp

private structure BE2 where
  x2 : ℚ
  xa : ℚ
  xc : ℚ
  xc2 : ℚ

private lemma BE2.ext {x y : BE2} (h1 : x.x2 = y.x2) (h2 : x.xa = y.xa)
    (h3 : x.xc = y.xc) (h4 : x.xc2 = y.xc2) : x = y := by
  cases x; cases y; congr

private instance : Zero BE2 := ⟨⟨0, 0, 0, 0⟩⟩
private instance : Add BE2 := ⟨fun x y => ⟨x.x2 + y.x2, x.xa + y.xa, x.xc + y.xc, x.xc2 + y.xc2⟩⟩
private instance : Neg BE2 := ⟨fun x => ⟨-x.x2, -x.xa, -x.xc, -x.xc2⟩⟩
private instance : Sub BE2 := ⟨fun x y => ⟨x.x2 - y.x2, x.xa - y.xa, x.xc - y.xc, x.xc2 - y.xc2⟩⟩
private instance : SMul ℚ BE2 := ⟨fun q x => ⟨q * x.x2, q * x.xa, q * x.xc, q * x.xc2⟩⟩
private instance : SMul Alg BE2 :=
  ⟨fun r x => ⟨r.1.e2 * x.x2, r.1.e1 * x.xa + r.1.a * x.x2, r.1.e2 * x.xc + r.1.c * x.x2,
    r.1.e2 * x.xc2 + r.1.c2 * x.x2 + r.1.b * x.xa + r.1.c * x.xc⟩⟩

@[local simp] private lemma BE2.zero_x2 : (0 : BE2).x2 = 0 := rfl
@[local simp] private lemma BE2.zero_xa : (0 : BE2).xa = 0 := rfl
@[local simp] private lemma BE2.zero_xc : (0 : BE2).xc = 0 := rfl
@[local simp] private lemma BE2.zero_xc2 : (0 : BE2).xc2 = 0 := rfl
@[local simp] private lemma BE2.add_x2 (x y : BE2) : (x + y).x2 = x.x2 + y.x2 := rfl
@[local simp] private lemma BE2.add_xa (x y : BE2) : (x + y).xa = x.xa + y.xa := rfl
@[local simp] private lemma BE2.add_xc (x y : BE2) : (x + y).xc = x.xc + y.xc := rfl
@[local simp] private lemma BE2.add_xc2 (x y : BE2) : (x + y).xc2 = x.xc2 + y.xc2 := rfl
@[local simp] private lemma BE2.neg_x2 (x : BE2) : (-x).x2 = -x.x2 := rfl
@[local simp] private lemma BE2.neg_xa (x : BE2) : (-x).xa = -x.xa := rfl
@[local simp] private lemma BE2.neg_xc (x : BE2) : (-x).xc = -x.xc := rfl
@[local simp] private lemma BE2.neg_xc2 (x : BE2) : (-x).xc2 = -x.xc2 := rfl
@[local simp] private lemma BE2.sub_x2 (x y : BE2) : (x - y).x2 = x.x2 - y.x2 := rfl
@[local simp] private lemma BE2.sub_xa (x y : BE2) : (x - y).xa = x.xa - y.xa := rfl
@[local simp] private lemma BE2.sub_xc (x y : BE2) : (x - y).xc = x.xc - y.xc := rfl
@[local simp] private lemma BE2.sub_xc2 (x y : BE2) : (x - y).xc2 = x.xc2 - y.xc2 := rfl
@[local simp] private lemma BE2.qsmul_x2 (q : ℚ) (x : BE2) : (q • x).x2 = q * x.x2 := rfl
@[local simp] private lemma BE2.qsmul_xa (q : ℚ) (x : BE2) : (q • x).xa = q * x.xa := rfl
@[local simp] private lemma BE2.qsmul_xc (q : ℚ) (x : BE2) : (q • x).xc = q * x.xc := rfl
@[local simp] private lemma BE2.qsmul_xc2 (q : ℚ) (x : BE2) : (q • x).xc2 = q * x.xc2 := rfl
@[local simp] private lemma BE2.smul_x2 (r : Alg) (x : BE2) : (r • x).x2 = r.1.e2 * x.x2 := rfl
@[local simp] private lemma BE2.smul_xa (r : Alg) (x : BE2) : (r • x).xa = r.1.e1 * x.xa + r.1.a * x.x2 := rfl
@[local simp] private lemma BE2.smul_xc (r : Alg) (x : BE2) : (r • x).xc = r.1.e2 * x.xc + r.1.c * x.x2 := rfl
@[local simp] private lemma BE2.smul_xc2 (r : Alg) (x : BE2) : (r • x).xc2 = r.1.e2 * x.xc2 + r.1.c2 * x.x2 + r.1.b * x.xa + r.1.c * x.xc := rfl

private instance : AddCommGroup BE2 where
  add_assoc x y z := by apply BE2.ext <;> simp [add_assoc]
  zero_add x := by apply BE2.ext <;> simp
  add_zero x := by apply BE2.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply BE2.ext <;> simp
  add_comm x y := by apply BE2.ext <;> simp [add_comm]
  sub_eq_add_neg x y := by apply BE2.ext <;> simp [sub_eq_add_neg]

private instance : Module ℚ BE2 where
  one_smul x := by apply BE2.ext <;> simp
  mul_smul r s x := by apply BE2.ext <;> simp <;> ring
  smul_zero r := by apply BE2.ext <;> simp
  smul_add r x y := by apply BE2.ext <;> simp <;> ring
  add_smul r s x := by apply BE2.ext <;> simp <;> ring
  zero_smul x := by apply BE2.ext <;> simp

private instance : Module Alg BE2 where
  one_smul x := by apply BE2.ext <;> simp
  mul_smul r s x := by apply BE2.ext <;> simp <;> ring
  smul_zero r := by apply BE2.ext <;> simp
  smul_add r x y := by apply BE2.ext <;> simp <;> ring
  add_smul r s x := by apply BE2.ext <;> simp <;> ring
  zero_smul x := by apply BE2.ext <;> simp

private instance : IsScalarTower ℚ Alg BE2 where
  smul_assoc q r x := by apply BE2.ext <;> simp [mul_add]

private def be2Deg (s k : ℕ) : Submodule ℚ BE2 :=
  if k = s then
    { carrier := { x | x.xa = 0 ∧ x.xc = 0 ∧ x.xc2 = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2.1, hy.2.1], by change _ + _ = 0; simp [hx.2.2, hy.2.2]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2.1], by change q * _ = 0; simp [hx.2.2]⟩ }
  else if k = s + 1 then
    { carrier := { x | x.x2 = 0 ∧ x.xc2 = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2]⟩ }
  else if k = s + 2 then
    { carrier := { x | x.x2 = 0 ∧ x.xa = 0 ∧ x.xc = 0 }
      add_mem' := fun hx hy => ⟨by change _ + _ = 0; simp [hx.1, hy.1],
        by change _ + _ = 0; simp [hx.2.1, hy.2.1], by change _ + _ = 0; simp [hx.2.2, hy.2.2]⟩
      zero_mem' := ⟨rfl, rfl, rfl⟩
      smul_mem' := fun q _ hx => ⟨by change q * _ = 0; simp [hx.1],
        by change q * _ = 0; simp [hx.2.1], by change q * _ = 0; simp [hx.2.2]⟩ }
  else ⊥

private abbrev be2Decomp (s : ℕ) : DirectSum.Decomposition (be2Deg s) where
  decompose' x :=
    DirectSum.of (fun k => be2Deg s k) s ⟨⟨x.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ +
    DirectSum.of (fun k => be2Deg s k) (s + 1) ⟨⟨0, x.xa, x.xc, 0⟩, by simp [be2Deg]⟩ +
    DirectSum.of (fun k => be2Deg s k) (s + 2) ⟨⟨0, 0, 0, x.xc2⟩, by simp [be2Deg]⟩
  left_inv x := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of]
    apply BE2.ext <;> simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      have h0 : (⟨⟨0, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s s) = 0 := rfl
      have h1 : (⟨⟨0, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s (s + 1)) = 0 := rfl
      have h2 : (⟨⟨0, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s (s + 2)) = 0 := rfl
      simp [h0, h1, h2]
    | of k x =>
      rcases x with ⟨x, hx⟩
      by_cases h0 : k = s
      · subst h0
        simp only [be2Deg, ↓reduceIte] at hx
        rcases hx with ⟨hxa, hxc, hxc2⟩
        have h1 : (⟨⟨0, x.xa, x.xc, 0⟩, by simp [be2Deg]⟩ : be2Deg k (k + 1)) = 0 := by
          apply Subtype.ext; apply BE2.ext <;> simp [hxa, hxc]
        have h2 : (⟨⟨0, 0, 0, x.xc2⟩, by simp [be2Deg]⟩ : be2Deg k (k + 2)) = 0 := by
          apply Subtype.ext; apply BE2.ext <;> simp [hxc2]
        have h0' : (⟨⟨x.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg k k) =
            ⟨x, by simp [be2Deg, hxa, hxc, hxc2]⟩ := by
          apply Subtype.ext; apply BE2.ext <;> simp [hxa, hxc, hxc2]
        simp [h1, h2, h0']
      · by_cases h1 : k = s + 1
        · subst h1
          simp only [be2Deg, show s + 1 ≠ s by omega, ↓reduceIte] at hx
          rcases hx with ⟨hx2, hxc2⟩
          have h00 : (⟨⟨x.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s s) = 0 := by
            apply Subtype.ext; apply BE2.ext <;> simp [hx2]
          have h20 : (⟨⟨0, 0, 0, x.xc2⟩, by simp [be2Deg]⟩ : be2Deg s (s + 2)) = 0 := by
            apply Subtype.ext; apply BE2.ext <;> simp [hxc2]
          have h1' : (⟨⟨0, x.xa, x.xc, 0⟩, by simp [be2Deg]⟩ : be2Deg s (s + 1)) =
              ⟨x, by simp [be2Deg, hx2, hxc2]⟩ := by
            apply Subtype.ext; apply BE2.ext <;> simp [hx2, hxc2]
          simp [h00, h20, h1']
        · by_cases h2 : k = s + 2
          · subst h2
            simp only [be2Deg, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
              ↓reduceIte] at hx
            rcases hx with ⟨hx2, hxa, hxc⟩
            have h00 : (⟨⟨x.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s s) = 0 := by
              apply Subtype.ext; apply BE2.ext <;> simp [hx2]
            have h10 : (⟨⟨0, x.xa, x.xc, 0⟩, by simp [be2Deg]⟩ : be2Deg s (s + 1)) = 0 := by
              apply Subtype.ext; apply BE2.ext <;> simp [hxa, hxc]
            have h2' : (⟨⟨0, 0, 0, x.xc2⟩, by simp [be2Deg]⟩ : be2Deg s (s + 2)) =
                ⟨x, by simp [be2Deg, hx2, hxa, hxc]⟩ := by
              apply Subtype.ext; apply BE2.ext <;> simp [hx2, hxa, hxc]
            simp [h00, h10, h2']
          · simp only [be2Deg, h0, h1, h2, ↓reduceIte, Submodule.mem_bot] at hx
            subst hx
            have h0' : (⟨⟨0, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s s) = 0 := rfl
            have h1' : (⟨⟨0, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s (s + 1)) = 0 := rfl
            have h2' : (⟨⟨0, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s (s + 2)) = 0 := rfl
            have hk0 : (⟨0, hx⟩ : be2Deg s k) = 0 := rfl
            simp [h0', h1', h2', hk0]
    | add d1 d2 ih1 ih2 =>
      rw [map_add]
      have hadd : ∀ a b : BE2,
          (DirectSum.of (fun k => be2Deg s k) s ⟨⟨(a + b).x2, 0, 0, 0⟩, by simp [be2Deg]⟩ +
           DirectSum.of (fun k => be2Deg s k) (s + 1) ⟨⟨0, (a + b).xa, (a + b).xc, 0⟩, by simp [be2Deg]⟩ +
           DirectSum.of (fun k => be2Deg s k) (s + 2) ⟨⟨0, 0, 0, (a + b).xc2⟩, by simp [be2Deg]⟩) =
          (DirectSum.of (fun k => be2Deg s k) s ⟨⟨a.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ +
           DirectSum.of (fun k => be2Deg s k) (s + 1) ⟨⟨0, a.xa, a.xc, 0⟩, by simp [be2Deg]⟩ +
           DirectSum.of (fun k => be2Deg s k) (s + 2) ⟨⟨0, 0, 0, a.xc2⟩, by simp [be2Deg]⟩) +
          (DirectSum.of (fun k => be2Deg s k) s ⟨⟨b.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ +
           DirectSum.of (fun k => be2Deg s k) (s + 1) ⟨⟨0, b.xa, b.xc, 0⟩, by simp [be2Deg]⟩ +
           DirectSum.of (fun k => be2Deg s k) (s + 2) ⟨⟨0, 0, 0, b.xc2⟩, by simp [be2Deg]⟩) := by
        intro a b
        have hp0 : (⟨⟨(a + b).x2, 0, 0, 0⟩, by simp [be2Deg]⟩ : be2Deg s s) =
            ⟨⟨a.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ + ⟨⟨b.x2, 0, 0, 0⟩, by simp [be2Deg]⟩ := by
          apply Subtype.ext; apply BE2.ext <;> simp
        have hp1 : (⟨⟨0, (a + b).xa, (a + b).xc, 0⟩, by simp [be2Deg]⟩ : be2Deg s (s + 1)) =
            ⟨⟨0, a.xa, a.xc, 0⟩, by simp [be2Deg]⟩ + ⟨⟨0, b.xa, b.xc, 0⟩, by simp [be2Deg]⟩ := by
          apply Subtype.ext; apply BE2.ext <;> simp
        have hp2 : (⟨⟨0, 0, 0, (a + b).xc2⟩, by simp [be2Deg]⟩ : be2Deg s (s + 2)) =
            ⟨⟨0, 0, 0, a.xc2⟩, by simp [be2Deg]⟩ + ⟨⟨0, 0, 0, b.xc2⟩, by simp [be2Deg]⟩ := by
          apply Subtype.ext; apply BE2.ext <;> simp
        rw [hp0, hp1, hp2, map_add, map_add, map_add]
        abel
      exact (hadd _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private lemma be2_gradedSMul (s : ℕ) : SetLike.GradedSMul algDeg (be2Deg s) := by
  refine ⟨fun {i j a x} ha hx => ?_⟩
  change a • x ∈ be2Deg s (i + j)
  by_cases hj0 : j = s
  · subst hj0
    simp only [be2Deg, ↓reduceIte] at hx
    rcases hx with ⟨hxa, hxc, hxc2⟩
    rcases i with _ | _ | _ | i
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
      simp only [zero_add, be2Deg, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hxa, hxc, hxc2, ha1, ha3, ha5]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
      simp only [show 1 + j = j + 1 by omega, be2Deg, show j + 1 ≠ j by omega, ↓reduceIte]
      refine ⟨?_, ?_⟩ <;> simp [hxa, hxc, hxc2, ha2, ha4]
    · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
      simp only [show 2 + j = j + 2 by omega, be2Deg, show j + 2 ≠ j by omega,
        show j + 2 ≠ j + 1 by omega, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩ <;> simp [hxa, hxc, ha2, ha3, ha5]
    · have : a = 0 := ha; subst this; simp
  · by_cases hj1 : j = s + 1
    · subst hj1
      simp only [be2Deg, show s + 1 ≠ s by omega, ↓reduceIte] at hx
      rcases hx with ⟨hx2, hxc2⟩
      rcases i with _ | _ | _ | i
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
        simp only [zero_add, be2Deg, show s + 1 ≠ s by omega, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> simp [hx2, hxc2, ha2, ha3]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
        simp only [show 1 + (s + 1) = s + 2 by omega, be2Deg, show s + 2 ≠ s by omega,
          show s + 2 ≠ s + 1 by omega, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩ <;> simp [hx2, ha1, ha2]
      · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
        have h0 : a • x = 0 := by
          apply BE2.ext <;> simp [hx2, hxc2, ha1, ha2, ha4, ha5]
        rw [h0]; exact Submodule.zero_mem _
      · have : a = 0 := ha; subst this; simp
    · by_cases hj2 : j = s + 2
      · subst hj2
        simp only [be2Deg, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega, ↓reduceIte] at hx
        rcases hx with ⟨hx2, hxa, hxc⟩
        rcases i with _ | _ | _ | i
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _⟩
          simp only [zero_add, be2Deg, show s + 2 ≠ s by omega, show s + 2 ≠ s + 1 by omega,
            ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩ <;> simp [hx2, hxa, hxc]
        · rcases ha with ⟨ha1, ha2, ha3, ha4, _, _, _⟩
          have h0 : a • x = 0 := by
            apply BE2.ext <;> simp [hx2, hxa, hxc, ha2]
          rw [h0]; exact Submodule.zero_mem _
        · rcases ha with ⟨ha1, ha2, ha3, ha4, ha5, _, _, _, _, _⟩
          have h0 : a • x = 0 := by
            apply BE2.ext <;> simp [hx2, hxa, hxc, ha2]
          rw [h0]; exact Submodule.zero_mem _
        · have : a = 0 := ha; subst this; simp
      · simp only [be2Deg, hj0, hj1, hj2, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp

private structure S1 where
  val : ℚ

private lemma S1.ext {x y : S1} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero S1 := ⟨⟨0⟩⟩
private instance : Add S1 := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg S1 := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub S1 := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul ℚ S1 := ⟨fun q x => ⟨q * x.val⟩⟩
private instance : SMul Alg S1 := ⟨fun r x => ⟨r.1.e1 * x.val⟩⟩

@[local simp] private lemma S1.zero_val : (0 : S1).val = 0 := rfl
@[local simp] private lemma S1.add_val (x y : S1) : (x + y).val = x.val + y.val := rfl
@[local simp] private lemma S1.neg_val (x : S1) : (-x).val = -x.val := rfl
@[local simp] private lemma S1.sub_val (x y : S1) : (x - y).val = x.val - y.val := rfl
@[local simp] private lemma S1.qsmul_val (q : ℚ) (x : S1) : (q • x).val = q * x.val := rfl
@[local simp] private lemma S1.smul_val (r : Alg) (x : S1) : (r • x).val = r.1.e1 * x.val := rfl

private instance : AddCommGroup S1 where
  add_assoc x y z := by apply S1.ext; simp [add_assoc]
  zero_add x := by apply S1.ext; simp
  add_zero x := by apply S1.ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply S1.ext; simp
  add_comm x y := by apply S1.ext; simp [add_comm]
  sub_eq_add_neg x y := by apply S1.ext; simp [sub_eq_add_neg]

private instance : Module ℚ S1 where
  one_smul x := by apply S1.ext; simp
  mul_smul r s x := by apply S1.ext; simp; ring
  smul_zero r := by apply S1.ext; simp
  smul_add r x y := by apply S1.ext; simp; ring
  add_smul r s x := by apply S1.ext; simp; ring
  zero_smul x := by apply S1.ext; simp

private instance : Module Alg S1 where
  one_smul x := by apply S1.ext; simp
  mul_smul r s x := by apply S1.ext; simp; ring
  smul_zero r := by apply S1.ext; simp
  smul_add r x y := by apply S1.ext; simp; ring
  add_smul r s x := by apply S1.ext; simp; ring
  zero_smul x := by apply S1.ext; simp

private instance : IsScalarTower ℚ Alg S1 where
  smul_assoc q r x := by apply S1.ext; simp

private abbrev s1Deg : ℕ → Submodule ℚ S1
  | 0 => ⊤
  | _ + 1 => ⊥

private abbrev s1Decomp : DirectSum.Decomposition s1Deg where
  decompose' x := DirectSum.of (fun k => s1Deg k) 0 ⟨x, trivial⟩
  left_inv x := by simp
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero => have h0 : (⟨0, trivial⟩ : s1Deg 0) = 0 := rfl; simp [h0]
    | of k x =>
      rcases k with _ | k
      · simp
      · rcases x with ⟨x, hx⟩
        have : x = 0 := hx
        subst this
        have h0 : (⟨0, trivial⟩ : s1Deg 0) = 0 := rfl; have hk0 : (⟨0, hx⟩ : s1Deg (k + 1)) = 0 := rfl; simp [h0, hk0]
    | add d1 d2 ih1 ih2 =>
      rw [map_add]
      have h : ∀ a b : S1, DirectSum.of (fun k => s1Deg k) 0 ⟨a + b, trivial⟩ =
          DirectSum.of (fun k => s1Deg k) 0 ⟨a, trivial⟩ +
          DirectSum.of (fun k => s1Deg k) 0 ⟨b, trivial⟩ := fun a b => by
        rw [← map_add]; rfl
      exact (h _ _).trans (congrArg₂ (· + ·) ih1 ih2)

private lemma not_isKoszul_Alg : ¬ IsKoszul Alg algDeg := by
  classical
  rintro ⟨Q, _, _, _, _, Qdeg, _, d, ε, hQsmul, hQproj, hQgen, hd_deg, hε_deg, hε_surj,
    hex0, hex⟩
  -- Explicit maps in `BE1(3) -(d3)→ BE2(2) -(d2)→ BE2(1) -(d1)→ BE1(0) -(piP)→ S1`
  let piP : BE1 →ₗ[Alg] S1 :=
    { toFun := fun x => ⟨x.x1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d1 : BE2 →ₗ[Alg] BE1 :=
    { toFun := fun x => ⟨0, x.x2, x.xa⟩
      map_add' := fun _ _ => by apply BE1.ext <;> simp
      map_smul' := fun r x => by apply BE1.ext <;> simp }
  let d2 : BE2 →ₗ[Alg] BE2 :=
    { toFun := fun x => ⟨0, 0, x.x2, x.xc⟩
      map_add' := fun _ _ => by apply BE2.ext <;> simp
      map_smul' := fun r x => by apply BE2.ext <;> simp }
  let d3 : BE1 →ₗ[Alg] BE2 :=
    { toFun := fun x => ⟨0, x.x1, 0, x.xb⟩
      map_add' := fun _ _ => by apply BE2.ext <;> simp
      map_smul' := fun r x => by apply BE2.ext <;> simp }
  -- Projection `p1 : Alg ⧸ posIdeal algDeg →ₗ[Alg] S1`
  let p1Raw : Alg →ₗ[Alg] S1 :=
    { toFun := fun x => ⟨x.1.e1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp1_ker : posIdeal algDeg ≤ LinearMap.ker p1Raw := by
    rw [posIdeal, Submodule.span_le]
    rintro x hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨n, hn⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases n with _ | _ | n
    · apply S1.ext; exact hn.1
    · apply S1.ext; exact hn.1
    · have : x = 0 := hn; subst this; rfl
  let p1 : (Alg ⧸ posIdeal algDeg) →ₗ[Alg] S1 := (posIdeal algDeg).liftQ p1Raw hp1_ker
  let e1A : Alg := (⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  let e2A : Alg := (⟨0, 1, 0, 0, 0, 0, 0⟩, 0)
  -- Helper: if `d n q = y ∈ Qdeg n k`, then `d n (decompose q k) = y`
  have deg_part_d : ∀ (n k : ℕ) (q : Q (n + 1)) (y : Q n),
      y ∈ Qdeg n k → d n q = y → d n (DirectSum.decompose (Qdeg (n + 1)) q k : Q (n + 1)) = y := by
    intro n k q y hy hdy
    let dq := DirectSum.decompose (Qdeg (n + 1)) q
    have hsum : q = ∑ j ∈ dq.support, (dq j : Q (n + 1)) :=
      (DirectSum.sum_support_decompose (Qdeg (n + 1)) q).symm
    have hy_sum : y = ∑ j ∈ dq.support, d n (dq j : Q (n + 1)) := by
      rw [← hdy, hsum, map_sum]
    have hlhs : (DirectSum.decompose (Qdeg n) y k : Q n) = y :=
      DirectSum.decompose_of_mem_same (Qdeg n) hy
    have hrhs : (DirectSum.decompose (Qdeg n) y k : Q n) =
        ∑ j ∈ dq.support, (DirectSum.decompose (Qdeg n) (d n (dq j : Q (n + 1))) k : Q n) := by
      rw [hy_sum]
      let φ : Q n →ₗ[ℚ] Q n :=
        (Qdeg n k).subtype.comp ((DirectSum.component ℚ ℕ (fun i => Qdeg n i) k).comp
          (DirectSum.decomposeLinearEquiv (Qdeg n)).toLinearMap)
      exact map_sum φ _ _
    rw [← hlhs, hrhs]
    by_cases hk : k ∈ dq.support
    · rw [Finset.sum_eq_single k]
      · exact (DirectSum.decompose_of_mem_same (Qdeg n) (hd_deg n k _ (dq k).2)).symm
      · intro j _ hjk
        exact DirectSum.decompose_of_mem_ne (Qdeg n) (hd_deg n j _ (dq j).2) hjk
      · intro hnot; exact (hnot hk).elim
    · have hdk : (dq k : Q (n + 1)) = 0 := by
        have h0' : dq k = 0 := by simpa [DFinsupp.mem_support_toFun] using hk
        exact congrArg Subtype.val h0'
      rw [hdk, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      exact DirectSum.decompose_of_mem_ne (Qdeg n) (hd_deg n j _ (dq j).2) hjk
  -- Construct `f0 : BE1 →ₗ[Alg] Q 0` (shift 0)
  rcases hε_surj (Submodule.Quotient.mk e1A) with ⟨q0', hq0'⟩
  have hq0_ε : ε (DirectSum.decompose (Qdeg 0) q0' 0 : Q 0) = Submodule.Quotient.mk e1A := by
    let dq := DirectSum.decompose (Qdeg 0) q0'
    have hsum : q0' = ∑ j ∈ dq.support, (dq j : Q 0) :=
      (DirectSum.sum_support_decompose (Qdeg 0) q0').symm
    have h1 : ε q0' = ∑ j ∈ dq.support, ε (dq j : Q 0) := by
      conv_lhs => rw [hsum]
      exact map_sum ε _ _
    rw [← hq0', h1]
    by_cases h0 : (0 : ℕ) ∈ dq.support
    · rw [Finset.sum_eq_single 0]
      · intro j _ hj0
        rcases j with _ | j
        · exact (hj0 rfl).elim
        · exact hε_deg j _ (dq (j + 1)).2
      · intro hnot; exact (hnot h0).elim
    · have hd0 : (dq 0 : Q 0) = 0 := by
        have h0' : dq 0 = 0 := by simpa [DFinsupp.mem_support_toFun] using h0
        exact congrArg Subtype.val h0'
      rw [hd0, map_zero]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rcases j with _ | j
      · exact (h0 hj).elim
      · exact hε_deg j _ (dq (j + 1)).2
  let q0 : Q 0 := e1A • (DirectSum.decompose (Qdeg 0) q0' 0 : Q 0)
  have hq0_deg : q0 ∈ Qdeg 0 0 :=
    (hQsmul 0).smul_mem (show e1A ∈ algDeg 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 0) q0' 0).2
  have hq0_eq : ε q0 = Submodule.Quotient.mk e1A := by
    dsimp only [q0]
    rw [ε.map_smul, hq0_ε]
    change Submodule.Quotient.mk (e1A * e1A) = Submodule.Quotient.mk e1A
    congr 1
    apply Alg.ext <;> simp [e1A]
  let toAlg1 (x : BE1) : Alg := (⟨x.x1, 0, 0, x.xb, 0, x.xab, 0⟩, 0)
  let f0 : BE1 →ₗ[Alg] Q 0 :=
    { toFun := fun x => toAlg1 x • q0
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply Alg.ext <;> simp [toAlg1]
      map_smul' := fun r x => by
        have h : toAlg1 (r • x) = r * toAlg1 x := by apply Alg.ext <;> simp [toAlg1]
        change toAlg1 (r • x) • q0 = r • (toAlg1 x • q0)
        rw [h, mul_smul] }
  have hf0_deg : ∀ k x, x ∈ be1Deg 0 k → f0 x ∈ Qdeg 0 k := by
    intro k x hx
    rcases k with _ | _ | _ | k
    · simp only [be1Deg, ↓reduceIte] at hx
      have h1 : toAlg1 x ∈ algDeg 0 := ⟨rfl, hx.1, rfl, hx.2, rfl, rfl, rfl⟩
      exact (hQsmul 0).smul_mem h1 hq0_deg
    · simp only [be1Deg, Nat.add_eq_left, ↓reduceIte] at hx
      have h1 : toAlg1 x ∈ algDeg 1 := ⟨hx.1, rfl, hx.2, rfl, rfl, rfl, rfl⟩
      change toAlg1 x • q0 ∈ Qdeg 0 (1 +ᵥ 0)
      exact (hQsmul 0).smul_mem h1 hq0_deg
    · simp only [be1Deg, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
      have h1 : toAlg1 x ∈ algDeg 2 := ⟨hx.1, rfl, rfl, hx.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
      change toAlg1 x • q0 ∈ Qdeg 0 (2 +ᵥ 0)
      exact (hQsmul 0).smul_mem h1 hq0_deg
    · simp only [be1Deg, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
        show k + 3 ≠ 2 by omega, ↓reduceIte, Submodule.mem_bot] at hx
      subst hx; simp
  have hf0_ε : ∀ x : BE1, p1 (ε (f0 x)) = piP x := by
    intro x
    change p1 (ε (toAlg1 x • q0)) = ⟨x.x1⟩
    rw [ε.map_smul, hq0_eq, p1.map_smul]
    have h1 : p1 (Submodule.Quotient.mk e1A) = ⟨1⟩ := rfl
    rw [h1]
    apply S1.ext; simp [toAlg1]
  -- Construct `f1 : BE2 →ₗ[Alg] Q 1` (shift 1)
  have hf0_b_ker : f0 ⟨0, 1, 0⟩ ∈ LinearMap.range (d 0) := by
    rw [← hex0, LinearMap.mem_ker]
    exact hε_deg 0 _ (hf0_deg 1 ⟨0, 1, 0⟩ (by simp [be1Deg]))
  rcases hf0_b_ker with ⟨q1', hq1'⟩
  let q1 : Q 1 := e2A • (DirectSum.decompose (Qdeg 1) q1' 1 : Q 1)
  have hq1_deg : q1 ∈ Qdeg 1 1 :=
    (hQsmul 1).smul_mem (show e2A ∈ algDeg 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 1) q1' 1).2
  have hq1_d0 : d 0 q1 = f0 ⟨0, 1, 0⟩ := by
    dsimp only [q1]
    rw [(d 0).map_smul, deg_part_d 0 1 q1' (f0 ⟨0, 1, 0⟩)
      (hf0_deg 1 _ (by simp [be1Deg])) hq1', ← f0.map_smul]
    congr 1; apply BE1.ext <;> simp [e2A]
  let toAlg2 (x : BE2) : Alg := (⟨0, x.x2, x.xa, 0, x.xc, 0, x.xc2⟩, 0)
  let f1 : BE2 →ₗ[Alg] Q 1 :=
    { toFun := fun x => toAlg2 x • q1
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply Alg.ext <;> simp [toAlg2]
      map_smul' := fun r x => by
        have h : toAlg2 (r • x) = r * toAlg2 x := by apply Alg.ext <;> simp [toAlg2]
        change toAlg2 (r • x) • q1 = r • (toAlg2 x • q1)
        rw [h, mul_smul] }
  have hf1_deg : ∀ k x, x ∈ be2Deg 1 k → f1 x ∈ Qdeg 1 k := by
    intro k x hx
    by_cases h1 : k = 1
    · subst h1
      simp only [be2Deg, ↓reduceIte] at hx
      have h0 : toAlg2 x ∈ algDeg 0 := ⟨hx.1, rfl, hx.2.1, rfl, hx.2.2, rfl, rfl⟩
      change toAlg2 x • q1 ∈ Qdeg 1 (0 +ᵥ 1)
      exact (hQsmul 1).smul_mem h0 hq1_deg
    · by_cases h2 : k = 2
      · subst h2
        simp only [be2Deg, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
        have h0 : toAlg2 x ∈ algDeg 1 := ⟨rfl, hx.1, rfl, hx.2, rfl, rfl, rfl⟩
        change toAlg2 x • q1 ∈ Qdeg 1 (1 +ᵥ 1)
        exact (hQsmul 1).smul_mem h0 hq1_deg
      · by_cases h3 : k = 3
        · subst h3
          simp only [be2Deg, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hx
          have h0 : toAlg2 x ∈ algDeg 2 := ⟨rfl, hx.1, hx.2.1, rfl, hx.2.2, rfl, rfl, rfl, rfl, rfl⟩
          change toAlg2 x • q1 ∈ Qdeg 1 (2 +ᵥ 1)
          exact (hQsmul 1).smul_mem h0 hq1_deg
        · simp only [be2Deg, h1, h2, h3, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hf1_comm : ∀ x : BE2, d 0 (f1 x) = f0 (d1 x) := by
    intro x
    change d 0 (toAlg2 x • q1) = f0 (d1 x)
    rw [(d 0).map_smul, hq1_d0, ← f0.map_smul]
    congr 1; apply BE1.ext <;> simp [toAlg2, d1]
  -- Construct `f2 : BE2 →ₗ[Alg] Q 2` (shift 2)
  have hf1_c_ker : f1 ⟨0, 0, 1, 0⟩ ∈ LinearMap.range (d 1) := by
    rw [← hex 0, LinearMap.mem_ker, hf1_comm]
    change f0 ⟨0, 0, 0⟩ = 0
    exact map_zero f0
  rcases hf1_c_ker with ⟨q2', hq2'⟩
  let q2 : Q 2 := e2A • (DirectSum.decompose (Qdeg 2) q2' 2 : Q 2)
  have hq2_deg : q2 ∈ Qdeg 2 2 :=
    (hQsmul 2).smul_mem (show e2A ∈ algDeg 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 2) q2' 2).2
  have hq2_d1 : d 1 q2 = f1 ⟨0, 0, 1, 0⟩ := by
    dsimp only [q2]
    rw [(d 1).map_smul, deg_part_d 1 2 q2' (f1 ⟨0, 0, 1, 0⟩)
      (hf1_deg 2 _ (by simp [be2Deg])) hq2', ← f1.map_smul]
    congr 1; apply BE2.ext <;> simp [e2A]
  let f2 : BE2 →ₗ[Alg] Q 2 :=
    { toFun := fun x => toAlg2 x • q2
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply Alg.ext <;> simp [toAlg2]
      map_smul' := fun r x => by
        have h : toAlg2 (r • x) = r * toAlg2 x := by apply Alg.ext <;> simp [toAlg2]
        change toAlg2 (r • x) • q2 = r • (toAlg2 x • q2)
        rw [h, mul_smul] }
  have hf2_deg : ∀ k x, x ∈ be2Deg 2 k → f2 x ∈ Qdeg 2 k := by
    intro k x hx
    by_cases h2 : k = 2
    · subst h2
      simp only [be2Deg, ↓reduceIte] at hx
      have h0 : toAlg2 x ∈ algDeg 0 := ⟨hx.1, rfl, hx.2.1, rfl, hx.2.2, rfl, rfl⟩
      change toAlg2 x • q2 ∈ Qdeg 2 (0 +ᵥ 2)
      exact (hQsmul 2).smul_mem h0 hq2_deg
    · by_cases h3 : k = 3
      · subst h3
        simp only [be2Deg, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hx
        have h0 : toAlg2 x ∈ algDeg 1 := ⟨rfl, hx.1, rfl, hx.2, rfl, rfl, rfl⟩
        change toAlg2 x • q2 ∈ Qdeg 2 (1 +ᵥ 2)
        exact (hQsmul 2).smul_mem h0 hq2_deg
      · by_cases h4 : k = 4
        · subst h4
          simp only [be2Deg, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hx
          have h0 : toAlg2 x ∈ algDeg 2 := ⟨rfl, hx.1, hx.2.1, rfl, hx.2.2, rfl, rfl, rfl, rfl, rfl⟩
          change toAlg2 x • q2 ∈ Qdeg 2 (2 +ᵥ 2)
          exact (hQsmul 2).smul_mem h0 hq2_deg
        · simp only [be2Deg, h2, h3, h4, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hf2_comm : ∀ x : BE2, d 1 (f2 x) = f1 (d2 x) := by
    intro x
    change d 1 (toAlg2 x • q2) = f1 (d2 x)
    rw [(d 1).map_smul, hq2_d1, ← f1.map_smul]
    congr 1; apply BE2.ext <;> simp [toAlg2, d2]
  -- Construct `f3 : BE1 →ₗ[Alg] Q 3` (shift 3)
  have hf2_a_ker : f2 ⟨0, 1, 0, 0⟩ ∈ LinearMap.range (d 2) := by
    rw [← hex 1, LinearMap.mem_ker, hf2_comm]
    change f1 ⟨0, 0, 0, 0⟩ = 0
    exact map_zero f1
  rcases hf2_a_ker with ⟨q3', hq3'⟩
  let q3 : Q 3 := e1A • (DirectSum.decompose (Qdeg 3) q3' 3 : Q 3)
  have hq3_deg : q3 ∈ Qdeg 3 3 :=
    (hQsmul 3).smul_mem (show e1A ∈ algDeg 0 from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (DirectSum.decompose (Qdeg 3) q3' 3).2
  have hq3_d2 : d 2 q3 = f2 ⟨0, 1, 0, 0⟩ := by
    dsimp only [q3]
    rw [(d 2).map_smul, deg_part_d 2 3 q3' (f2 ⟨0, 1, 0, 0⟩)
      (hf2_deg 3 _ (by simp [be2Deg])) hq3', ← f2.map_smul]
    congr 1; apply BE2.ext <;> simp [e1A]
  let f3 : BE1 →ₗ[Alg] Q 3 :=
    { toFun := fun x => toAlg1 x • q3
      map_add' := fun x y => by
        rw [← add_smul]; congr 1; apply Alg.ext <;> simp [toAlg1]
      map_smul' := fun r x => by
        have h : toAlg1 (r • x) = r * toAlg1 x := by apply Alg.ext <;> simp [toAlg1]
        change toAlg1 (r • x) • q3 = r • (toAlg1 x • q3)
        rw [h, mul_smul] }
  have hf3_comm : ∀ x : BE1, d 2 (f3 x) = f2 (d3 x) := by
    intro x
    change d 2 (toAlg1 x • q3) = f2 (d3 x)
    rw [(d 2).map_smul, hq3_d2, ← f2.map_smul]
    congr 1; apply BE2.ext <;> simp [toAlg1, d3]
  -- Construct reverse degree-0 lifts `g0, g1, g2, g3` via `graded_projective_lift`
  have : DirectSum.Decomposition s1Deg := s1Decomp
  have : DirectSum.Decomposition (be1Deg 0) := be1Decomp 0
  have : DirectSum.Decomposition (be2Deg 1) := be2Decomp 1
  have : DirectSum.Decomposition (be2Deg 2) := be2Decomp 2
  have : DirectSum.Decomposition (be1Deg 3) := be1Decomp 3
  have := hQproj 0
  have := hQproj 1
  have := hQproj 2
  have := hQproj 3
  have hpiP_deg : ∀ k x, x ∈ be1Deg 0 k → piP x ∈ s1Deg k := by
    intro k x hx
    rcases k with _ | k
    · trivial
    · rcases k with _ | _ | k
      · simp only [be1Deg, Nat.add_eq_left, ↓reduceIte] at hx
        change piP x = 0; apply S1.ext; exact hx.1
      · simp only [be1Deg, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
        change piP x = 0; apply S1.ext; exact hx.1
      · simp only [be1Deg, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
          show k + 3 ≠ 2 by omega, ↓reduceIte, Submodule.mem_bot] at hx
        subst hx; simp
  have hp1ε_deg : ∀ k q, q ∈ Qdeg 0 k → p1 (ε q) ∈ s1Deg k := by
    intro k q hq
    rcases k with _ | k
    · trivial
    · change p1 (ε q) = 0; rw [hε_deg k q hq, map_zero]
  rcases graded_projective_lift (Qdeg := Qdeg 0) (Xdeg := be1Deg 0) (Ydeg := s1Deg)
    (hQsmul 0) (be1_gradedSMul 0) piP hpiP_deg (p1.comp ε) hp1ε_deg
    (fun q => ⟨⟨(p1 (ε q)).val, 0, 0⟩, rfl⟩) with ⟨g0, hg0_deg, hg0_eq⟩
  have hd1_deg : ∀ k x, x ∈ be2Deg 1 k → d1 x ∈ be1Deg 0 k := by
    intro k x hx
    by_cases h1 : k = 1
    · subst h1; simp only [be2Deg, ↓reduceIte] at hx
      simp only [be1Deg, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      exact ⟨rfl, hx.1⟩
    · by_cases h2 : k = 2
      · subst h2; simp only [be2Deg, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hx
        simp only [be1Deg, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        exact ⟨rfl, hx.1⟩
      · by_cases h3 : k = 3
        · subst h3; simp only [be2Deg, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
            ↓reduceIte] at hx
          have h0 : d1 x = 0 := by apply BE1.ext <;> simp [d1, hx.1, hx.2.1]
          rw [h0]; exact Submodule.zero_mem _
        · simp only [be2Deg, h1, h2, h3, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hg0d0_range : ∀ q : Q 1, g0 (d 0 q) ∈ LinearMap.range d1 := by
    intro q
    have hker : piP (g0 (d 0 q)) = 0 := by
      rw [hg0_eq]
      change p1 (ε (d 0 q)) = 0
      have : d 0 q ∈ LinearMap.ker ε := by rw [hex0]; exact ⟨q, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hx1 : (g0 (d 0 q)).x1 = 0 := congrArg S1.val hker
    refine ⟨⟨(g0 (d 0 q)).xb, (g0 (d 0 q)).xab, 0, 0⟩, ?_⟩
    apply BE1.ext <;> simp [d1, hx1]
  rcases graded_projective_lift (Qdeg := Qdeg 1) (Xdeg := be2Deg 1) (Ydeg := be1Deg 0)
    (hQsmul 1) (be2_gradedSMul 1) d1 hd1_deg (g0.comp (d 0))
    (fun k q hq => hg0_deg k _ (hd_deg 0 k q hq)) hg0d0_range with ⟨g1, hg1_deg, hg1_eq⟩
  have hd2_deg : ∀ k x, x ∈ be2Deg 2 k → d2 x ∈ be2Deg 1 k := by
    intro k x hx
    by_cases h2 : k = 2
    · subst h2; simp only [be2Deg, ↓reduceIte] at hx
      simp only [be2Deg, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      exact ⟨rfl, hx.2.1⟩
    · by_cases h3 : k = 3
      · subst h3; simp only [be2Deg, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hx
        simp only [be2Deg, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        exact ⟨rfl, rfl, hx.1⟩
      · by_cases h4 : k = 4
        · subst h4; simp only [be2Deg, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega,
            ↓reduceIte] at hx
          have h0 : d2 x = 0 := by apply BE2.ext <;> simp [d2, hx.1, hx.2.2]
          rw [h0]; exact Submodule.zero_mem _
        · simp only [be2Deg, h2, h3, h4, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hg1d1_range : ∀ q : Q 2, g1 (d 1 q) ∈ LinearMap.range d2 := by
    intro q
    have hker : d1 (g1 (d 1 q)) = 0 := by
      rw [hg1_eq]
      change g0 (d 0 (d 1 q)) = 0
      have : d 1 q ∈ LinearMap.ker (d 0) := by rw [hex 0]; exact ⟨q, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hx2 : (g1 (d 1 q)).x2 = 0 := congrArg BE1.xb hker
    have hxa : (g1 (d 1 q)).xa = 0 := congrArg BE1.xab hker
    refine ⟨⟨(g1 (d 1 q)).xc, 0, (g1 (d 1 q)).xc2, 0⟩, ?_⟩
    apply BE2.ext <;> simp [d2, hx2, hxa]
  rcases graded_projective_lift (Qdeg := Qdeg 2) (Xdeg := be2Deg 2) (Ydeg := be2Deg 1)
    (hQsmul 2) (be2_gradedSMul 2) d2 hd2_deg (g1.comp (d 1))
    (fun k q hq => hg1_deg k _ (hd_deg 1 k q hq)) hg1d1_range with ⟨g2, hg2_deg, hg2_eq⟩
  have hd3_deg : ∀ k x, x ∈ be1Deg 3 k → d3 x ∈ be2Deg 2 k := by
    intro k x hx
    by_cases h3 : k = 3
    · subst h3; simp only [be1Deg, ↓reduceIte] at hx
      simp only [be2Deg, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      exact ⟨rfl, hx.1⟩
    · by_cases h4 : k = 4
      · subst h4; simp only [be1Deg, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hx
        simp only [be2Deg, show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
        exact ⟨rfl, hx.1, rfl⟩
      · by_cases h5 : k = 5
        · subst h5; simp only [be1Deg, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega,
            ↓reduceIte] at hx
          have h0 : d3 x = 0 := by apply BE2.ext <;> simp [d3, hx.1, hx.2]
          rw [h0]; exact Submodule.zero_mem _
        · simp only [be1Deg, h3, h4, h5, ↓reduceIte, Submodule.mem_bot] at hx
          subst hx; simp
  have hg2d2_range : ∀ q : Q 3, g2 (d 2 q) ∈ LinearMap.range d3 := by
    intro q
    have hker : d2 (g2 (d 2 q)) = 0 := by
      rw [hg2_eq]
      change g1 (d 1 (d 2 q)) = 0
      have : d 2 q ∈ LinearMap.ker (d 1) := by rw [hex 1]; exact ⟨q, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hx2 : (g2 (d 2 q)).x2 = 0 := congrArg BE2.xc hker
    have hxc : (g2 (d 2 q)).xc = 0 := congrArg BE2.xc2 hker
    refine ⟨⟨(g2 (d 2 q)).xa, (g2 (d 2 q)).xc2, 0⟩, ?_⟩
    apply BE2.ext <;> simp [d3, hx2, hxc]
  rcases graded_projective_lift (Qdeg := Qdeg 3) (Xdeg := be1Deg 3) (Ydeg := be2Deg 2)
    (hQsmul 3) (be1_gradedSMul 3) d3 hd3_deg (g2.comp (d 2))
    (fun k q hq => hg2_deg k _ (hd_deg 2 k q hq)) hg2d2_range with ⟨g3, hg3_deg, hg3_eq⟩
  -- Prove `g0 ∘ f0 = id`, `g1 ∘ f1 = id`, `g2 ∘ f2 = id`, `g3 ∘ f3 = id` (zero chain homotopies!)
  have hgf0_gen : g0 (f0 ⟨1, 0, 0⟩) = ⟨1, 0, 0⟩ := by
    have hdeg := hg0_deg 0 _ (hf0_deg 0 ⟨1, 0, 0⟩ (by simp [be1Deg]))
    simp only [be1Deg, ↓reduceIte] at hdeg
    have hpi : piP (g0 (f0 ⟨1, 0, 0⟩)) = ⟨1⟩ := by
      rw [hg0_eq]; exact hf0_ε ⟨1, 0, 0⟩
    apply BE1.ext
    · exact congrArg S1.val hpi
    · exact hdeg.1
    · exact hdeg.2
  have hgf0 : ∀ x : BE1, g0 (f0 x) = x := by
    intro x
    have hx : toAlg1 x • (⟨1, 0, 0⟩ : BE1) = x := by
      apply BE1.ext <;> simp [toAlg1]
    rw [← hx, f0.map_smul, g0.map_smul, hgf0_gen]
  have hgf1_gen : g1 (f1 ⟨1, 0, 0, 0⟩) = ⟨1, 0, 0, 0⟩ := by
    have hdeg := hg1_deg 1 _ (hf1_deg 1 ⟨1, 0, 0, 0⟩ (by simp [be2Deg]))
    simp only [be2Deg, ↓reduceIte] at hdeg
    have hd : d1 (g1 (f1 ⟨1, 0, 0, 0⟩)) = ⟨0, 1, 0⟩ := by
      rw [hg1_eq]; change g0 (d 0 (f1 ⟨1, 0, 0, 0⟩)) = _
      rw [hf1_comm, hgf0]; rfl
    apply BE2.ext
    · exact congrArg BE1.xb hd
    · exact hdeg.1
    · exact hdeg.2.1
    · exact hdeg.2.2
  have hgf1 : ∀ x : BE2, g1 (f1 x) = x := by
    intro x
    have hx : toAlg2 x • (⟨1, 0, 0, 0⟩ : BE2) = x := by
      apply BE2.ext <;> simp [toAlg2]
    rw [← hx, f1.map_smul, g1.map_smul, hgf1_gen]
  have hgf2_gen : g2 (f2 ⟨1, 0, 0, 0⟩) = ⟨1, 0, 0, 0⟩ := by
    have hdeg := hg2_deg 2 _ (hf2_deg 2 ⟨1, 0, 0, 0⟩ (by simp [be2Deg]))
    simp only [be2Deg, ↓reduceIte] at hdeg
    have hd : d2 (g2 (f2 ⟨1, 0, 0, 0⟩)) = ⟨0, 0, 1, 0⟩ := by
      rw [hg2_eq]; change g1 (d 1 (f2 ⟨1, 0, 0, 0⟩)) = _
      rw [hf2_comm, hgf1]; rfl
    apply BE2.ext
    · exact congrArg BE2.xc hd
    · exact hdeg.1
    · exact hdeg.2.1
    · exact hdeg.2.2
  have hgf2 : ∀ x : BE2, g2 (f2 x) = x := by
    intro x
    have hx : toAlg2 x • (⟨1, 0, 0, 0⟩ : BE2) = x := by
      apply BE2.ext <;> simp [toAlg2]
    rw [← hx, f2.map_smul, g2.map_smul, hgf2_gen]
  have hgf3_gen : g3 (f3 ⟨1, 0, 0⟩) = ⟨1, 0, 0⟩ := by
    have hf3_gen_deg : f3 ⟨1, 0, 0⟩ ∈ Qdeg 3 3 := by
      have h0 : toAlg1 ⟨1, 0, 0⟩ ∈ algDeg 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      change toAlg1 ⟨1, 0, 0⟩ • q3 ∈ Qdeg 3 (0 +ᵥ 3)
      exact (hQsmul 3).smul_mem h0 hq3_deg
    have hdeg := hg3_deg 3 _ hf3_gen_deg
    simp only [be1Deg, ↓reduceIte] at hdeg
    have hd : d3 (g3 (f3 ⟨1, 0, 0⟩)) = ⟨0, 1, 0, 0⟩ := by
      rw [hg3_eq]; change g2 (d 2 (f3 ⟨1, 0, 0⟩)) = _
      rw [hf3_comm, hgf2]; rfl
    apply BE1.ext
    · exact congrArg BE2.xa hd
    · exact hdeg.1
    · exact hdeg.2
  have hgf3 : ∀ x : BE1, g3 (f3 x) = x := by
    intro x
    have hx : toAlg1 x • (⟨1, 0, 0⟩ : BE1) = x := by
      apply BE1.ext <;> simp [toAlg1]
    rw [← hx, f3.map_smul, g3.map_smul, hgf3_gen]
  -- Show `g3 ∘ d 3 = 0` on ALL of `Q 4` because `Q 4` is generated in degree `4` and `ker d3 ∩ (P3)_4 = 0`!
  have hg3d3_zero : ∀ q : Q 4, g3 (d 3 q) = 0 := by
    intro q
    have hmem : q ∈ Submodule.span Alg (Qdeg 4 4 : Set (Q 4)) := by rw [hQgen 4]; trivial
    refine Submodule.span_induction (p := fun w _ => g3 (d 3 w) = 0) ?_ (by simp)
      (fun w1 w2 _ _ h1 h2 => by rw [map_add, map_add, h1, h2, add_zero])
      (fun r w _ hw => by rw [(d 3).map_smul, g3.map_smul, hw, smul_zero]) hmem
    intro r hr
    have hdeg := hg3_deg 4 _ (hd_deg 3 4 r hr)
    simp only [be1Deg, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hdeg
    have hker : d3 (g3 (d 3 r)) = 0 := by
      rw [hg3_eq]
      change g2 (d 2 (d 3 r)) = 0
      have : d 3 r ∈ LinearMap.ker (d 2) := by rw [hex 2]; exact ⟨r, rfl⟩
      rw [LinearMap.mem_ker.mp this, map_zero]
    have hxb : (g3 (d 3 r)).xb = 0 := congrArg BE2.xc2 hker
    apply BE1.ext
    · exact hdeg.1
    · exact hxb
    · exact hdeg.2
  -- Yet `f3 ⟨0, 0, 1⟩ ∈ ker (d 2) = range (d 3)` and `g3 (f3 ⟨0, 0, 1⟩) = ⟨0, 0, 1⟩ ≠ 0`!
  have hab_ker : f3 ⟨0, 0, 1⟩ ∈ LinearMap.range (d 3) := by
    rw [← hex 2, LinearMap.mem_ker, hf3_comm]
    change f2 ⟨0, 0, 0, 0⟩ = 0
    exact map_zero f2
  rcases hab_ker with ⟨q, hq⟩
  have hcontr : (⟨0, 0, 1⟩ : BE1) = 0 := by
    rw [← hgf3 ⟨0, 0, 1⟩, ← hq, hg3d3_zero q]
  have h10 : (1 : ℚ) = 0 := congrArg BE1.xab hcontr
  norm_num at h10

end MO330033

theorem OMA.solution : type_of% @OMA.S_mo_330033.main :=
  ⟨Alg, inferInstance, inferInstance, algDeg, inferInstance, ⟨inferInstance⟩,
    isQuadratic_alg, hasGorensteinDimTwo_Alg, not_isKoszul_Alg⟩
