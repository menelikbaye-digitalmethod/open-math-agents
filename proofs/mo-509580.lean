import OMAStatements.S_mo_509580

namespace MO509580

structure Oct where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

theorem Oct.ext {x y : Oct}
    (h0 : x.b0 = y.b0) (h1 : x.b1 = y.b1) (h2 : x.b2 = y.b2) (h3 : x.b3 = y.b3)
    (h4 : x.b4 = y.b4) (h5 : x.b5 = y.b5) (h6 : x.b6 = y.b6) (h7 : x.b7 = y.b7) : x = y := by
  cases x; cases y; subst_vars; rfl

def octEquivBool8 : Oct ≃ ((Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) where
  toFun x := ((x.b0, x.b1, x.b2, x.b3), (x.b4, x.b5, x.b6, x.b7))
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv t := by rcases t with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl

instance : Fintype Oct := Fintype.ofEquiv _ octEquivBool8.symm

def Oct.ofNat (n : Nat) : Oct :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3,
   n.testBit 4, n.testBit 5, n.testBit 6, n.testBit 7⟩

def Oct.zero : Oct := ⟨false, false, false, false, false, false, false, false⟩
def Oct.e : Oct := ⟨true, true, false, false, false, false, false, false⟩
def u0 : Oct := ⟨true, false, false, false, false, false, false, false⟩
def u1 : Oct := ⟨false, true, false, false, false, false, false, false⟩

def Oct.xor (x y : Oct) : Oct :=
  ⟨bne x.b0 y.b0, bne x.b1 y.b1, bne x.b2 y.b2, bne x.b3 y.b3,
   bne x.b4 y.b4, bne x.b5 y.b5, bne x.b6 y.b6, bne x.b7 y.b7⟩

def Oct.bar (x : Oct) : Oct :=
  ⟨x.b1, x.b0, x.b2, x.b3, x.b4, x.b5, x.b6, x.b7⟩

def Oct.q (x : Oct) : Bool :=
  bne (bne (x.b0 && x.b1) (x.b2 && x.b5))
      (bne (x.b3 && x.b6) (x.b4 && x.b7))

def Oct.b (x y : Oct) : Bool :=
  bne (bne (x.xor y).q x.q) y.q

def Oct.mul (x y : Oct) : Oct :=
  let d_uv := bne (bne (x.b2 && y.b5) (x.b3 && y.b6)) (x.b4 && y.b7)
  let d_vu := bne (bne (x.b5 && y.b2) (x.b6 && y.b3)) (x.b7 && y.b4)
  let na := bne (x.b0 && y.b0) d_uv
  let nb := bne (x.b1 && y.b1) d_vu
  let nu0 := bne (bne (x.b0 && y.b2) (y.b1 && x.b2)) (bne (x.b6 && y.b7) (x.b7 && y.b6))
  let nu1 := bne (bne (x.b0 && y.b3) (y.b1 && x.b3)) (bne (x.b7 && y.b5) (x.b5 && y.b7))
  let nu2 := bne (bne (x.b0 && y.b4) (y.b1 && x.b4)) (bne (x.b5 && y.b6) (x.b6 && y.b5))
  let nv0 := bne (bne (y.b0 && x.b5) (x.b1 && y.b5)) (bne (x.b3 && y.b4) (x.b4 && y.b3))
  let nv1 := bne (bne (y.b0 && x.b6) (x.b1 && y.b6)) (bne (x.b4 && y.b2) (x.b2 && y.b4))
  let nv2 := bne (bne (y.b0 && x.b7) (x.b1 && y.b7)) (bne (x.b2 && y.b3) (x.b3 && y.b2))
  ⟨na, nb, nu0, nu1, nu2, nv0, nv1, nv2⟩

private lemma bne_assoc_b (a b c : Bool) : bne (bne a b) c = bne a (bne b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bne_comm_b (a b : Bool) : bne a b = bne b a := by
  cases a <;> cases b <;> rfl

private lemma bne_self_b (a : Bool) : bne a a = false := by
  cases a <;> rfl

private lemma bne_false_r (a : Bool) : bne a false = a := by
  cases a <;> rfl

private lemma bne_false_l (a : Bool) : bne false a = a := by
  cases a <;> rfl

private lemma bne_and_r (a b c : Bool) : (bne a b && c) = bne (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bne_and_l (a b c : Bool) : (a && bne b c) = bne (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma bne_swap4 (a b c d : Bool) : bne (bne a b) (bne c d) = bne (bne a c) (bne b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem Oct.xor_comm (x y : Oct) : x.xor y = y.xor x := by
  cases x; cases y; simp only [Oct.xor, bne_comm_b]

theorem Oct.xor_assoc (x y z : Oct) : (x.xor y).xor z = x.xor (y.xor z) := by
  cases x; cases y; cases z; simp only [Oct.xor, bne_assoc_b]

theorem Oct.xor_self (x : Oct) : x.xor x = Oct.zero := by
  cases x; simp only [Oct.xor, Oct.zero, bne_self_b]

theorem Oct.xor_zero (x : Oct) : x.xor Oct.zero = x := by
  cases x; simp only [Oct.xor, Oct.zero, bne_false_r]

theorem Oct.zero_xor (x : Oct) : Oct.zero.xor x = x := by
  cases x; simp only [Oct.xor, Oct.zero, bne_false_l]

theorem Oct.bar_bar (x : Oct) : x.bar.bar = x := by
  cases x; rfl

theorem Oct.bar_xor (x y : Oct) : (x.xor y).bar = x.bar.xor y.bar := by
  cases x; cases y; rfl

theorem Oct.q_bar (x : Oct) : x.bar.q = x.q := by
  cases x; simp only [Oct.bar, Oct.q, Bool.and_comm]

theorem Oct.bar_mul (x y : Oct) : (x.mul y).bar = y.bar.mul x.bar := by
  cases x; cases y; simp only [Oct.bar, Oct.mul, Bool.and_comm, bne_comm_b]

theorem Oct.mul_e (x : Oct) : x.mul Oct.e = x := by
  cases x; simp [Oct.mul, Oct.e]

theorem Oct.e_mul (x : Oct) : Oct.e.mul x = x := by
  cases x; simp [Oct.mul, Oct.e]

theorem Oct.mul_zero (x : Oct) : x.mul Oct.zero = Oct.zero := by
  cases x; simp [Oct.mul, Oct.zero]

theorem Oct.zero_mul (x : Oct) : Oct.zero.mul x = Oct.zero := by
  cases x; simp [Oct.mul, Oct.zero]

private lemma mul_comp_01_l : ∀ a1 a2 a3 a4 b1 b2 b3 b4 c0 c1 c2 c3 : Bool,
    bne (bne (bne a1 b1 && c0) (bne (bne (bne a2 b2 && c1) (bne a3 b3 && c2)) (bne a4 b4 && c3))) false =
    bne (bne (a1 && c0) (bne (bne (a2 && c1) (a3 && c2)) (a4 && c3)))
        (bne (b1 && c0) (bne (bne (b2 && c1) (b3 && c2)) (b4 && c3))) := by decide +kernel

private lemma mul_comp_27_l : ∀ a0 a2 a6 a7 b0 b2 b6 b7 c1 c2 c6 c7 : Bool,
    bne (bne (bne a0 b0 && c2) (c1 && bne a2 b2)) (bne (bne a6 b6 && c7) (bne a7 b7 && c6)) =
    bne (bne (bne (a0 && c2) (c1 && a2)) (bne (a6 && c7) (a7 && c6)))
        (bne (bne (b0 && c2) (c1 && b2)) (bne (b6 && c7) (b7 && c6))) := by decide +kernel

private lemma mul_comp_57_l : ∀ a1 a5 a3 a4 b1 b5 b3 b4 c0 c5 c3 c4 : Bool,
    bne (bne (c0 && bne a5 b5) (bne a1 b1 && c5)) (bne (bne a3 b3 && c4) (bne a4 b4 && c3)) =
    bne (bne (bne (c0 && a5) (a1 && c5)) (bne (a3 && c4) (a4 && c3)))
        (bne (bne (c0 && b5) (b1 && c5)) (bne (b3 && c4) (b4 && c3))) := by decide +kernel

theorem Oct.mul_xor_left (x1 x2 y : Oct) : (x1.xor x2).mul y = (x1.mul y).xor (x2.mul y) := by
  apply Oct.ext
  · simpa [Oct.xor, Oct.mul, bne_false_r] using mul_comp_01_l x1.b0 x1.b2 x1.b3 x1.b4 x2.b0 x2.b2 x2.b3 x2.b4 y.b0 y.b5 y.b6 y.b7
  · simpa [Oct.xor, Oct.mul, bne_false_r] using mul_comp_01_l x1.b1 x1.b5 x1.b6 x1.b7 x2.b1 x2.b5 x2.b6 x2.b7 y.b1 y.b2 y.b3 y.b4
  · exact mul_comp_27_l x1.b0 x1.b2 x1.b6 x1.b7 x2.b0 x2.b2 x2.b6 x2.b7 y.b1 y.b2 y.b6 y.b7
  · exact mul_comp_27_l x1.b0 x1.b3 x1.b7 x1.b5 x2.b0 x2.b3 x2.b7 x2.b5 y.b1 y.b3 y.b7 y.b5
  · exact mul_comp_27_l x1.b0 x1.b4 x1.b5 x1.b6 x2.b0 x2.b4 x2.b5 x2.b6 y.b1 y.b4 y.b5 y.b6
  · exact mul_comp_57_l x1.b1 x1.b5 x1.b3 x1.b4 x2.b1 x2.b5 x2.b3 x2.b4 y.b0 y.b5 y.b3 y.b4
  · exact mul_comp_57_l x1.b1 x1.b6 x1.b4 x1.b2 x2.b1 x2.b6 x2.b4 x2.b2 y.b0 y.b6 y.b4 y.b2
  · exact mul_comp_57_l x1.b1 x1.b7 x1.b2 x1.b3 x2.b1 x2.b7 x2.b2 x2.b3 y.b0 y.b7 y.b2 y.b3

theorem Oct.mul_xor_right (x y1 y2 : Oct) : x.mul (y1.xor y2) = (x.mul y1).xor (x.mul y2) := by
  have h := congrArg Oct.bar (Oct.mul_xor_left y1.bar y2.bar x.bar)
  simpa only [← Oct.bar_xor, ← Oct.bar_mul, Oct.bar_bar] using h

structure Mat8 where
  c0 : Oct
  c1 : Oct
  c2 : Oct
  c3 : Oct
  c4 : Oct
  c5 : Oct
  c6 : Oct
  c7 : Oct
  deriving DecidableEq

theorem Mat8.ext {m1 m2 : Mat8}
    (h0 : m1.c0 = m2.c0) (h1 : m1.c1 = m2.c1) (h2 : m1.c2 = m2.c2) (h3 : m1.c3 = m2.c3)
    (h4 : m1.c4 = m2.c4) (h5 : m1.c5 = m2.c5) (h6 : m1.c6 = m2.c6) (h7 : m1.c7 = m2.c7) :
    m1 = m2 := by
  cases m1; cases m2; subst_vars; rfl

def mat8EquivOct8 : Mat8 ≃ ((Oct × Oct × Oct × Oct) × (Oct × Oct × Oct × Oct)) where
  toFun m := ((m.c0, m.c1, m.c2, m.c3), (m.c4, m.c5, m.c6, m.c7))
  invFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv m := by cases m; rfl
  right_inv t := by rcases t with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl

instance : Fintype Mat8 := Fintype.ofEquiv _ mat8EquivOct8.symm

def Mat8.eval (m : Mat8) (x : Oct) : Oct :=
  let r0 := cond x.b0 m.c0 Oct.zero
  let r1 := cond x.b1 m.c1 Oct.zero
  let r2 := cond x.b2 m.c2 Oct.zero
  let r3 := cond x.b3 m.c3 Oct.zero
  let r4 := cond x.b4 m.c4 Oct.zero
  let r5 := cond x.b5 m.c5 Oct.zero
  let r6 := cond x.b6 m.c6 Oct.zero
  let r7 := cond x.b7 m.c7 Oct.zero
  (((r0.xor r1).xor (r2.xor r3)).xor ((r4.xor r5).xor (r6.xor r7)))

def basisOct : Fin 8 → Oct
  | 0 => ⟨true,false,false,false,false,false,false,false⟩
  | 1 => ⟨false,true,false,false,false,false,false,false⟩
  | 2 => ⟨false,false,true,false,false,false,false,false⟩
  | 3 => ⟨false,false,false,true,false,false,false,false⟩
  | 4 => ⟨false,false,false,false,true,false,false,false⟩
  | 5 => ⟨false,false,false,false,false,true,false,false⟩
  | 6 => ⟨false,false,false,false,false,false,true,false⟩
  | 7 => ⟨false,false,false,false,false,false,false,true⟩

def Mat8.ofFn (f : Oct → Oct) : Mat8 :=
  ⟨f (basisOct 0), f (basisOct 1), f (basisOct 2), f (basisOct 3),
   f (basisOct 4), f (basisOct 5), f (basisOct 6), f (basisOct 7)⟩

def Mat8.mul (m1 m2 : Mat8) : Mat8 :=
  ⟨m1.eval m2.c0, m1.eval m2.c1, m1.eval m2.c2, m1.eval m2.c3,
   m1.eval m2.c4, m1.eval m2.c5, m1.eval m2.c6, m1.eval m2.c7⟩

def Mat8.id : Mat8 := Mat8.ofFn (fun x => x)

private lemma cond_bne_oct (a b : Bool) (c : Oct) :
    cond (bne a b) c Oct.zero = (cond a c Oct.zero).xor (cond b c Oct.zero) := by
  cases a <;> cases b <;> simp [Oct.xor_zero, Oct.zero_xor, Oct.xor_self]

private lemma xor_swap4 (a b c d : Oct) :
    (a.xor b).xor (c.xor d) = (a.xor c).xor (b.xor d) := by
  rw [Oct.xor_assoc, ← Oct.xor_assoc b c d, Oct.xor_comm b c, Oct.xor_assoc, ← Oct.xor_assoc]

theorem Mat8.eval_zero (m : Mat8) : m.eval Oct.zero = Oct.zero := rfl

theorem Mat8.eval_xor (m : Mat8) (x y : Oct) :
    m.eval (x.xor y) = (m.eval x).xor (m.eval y) := by
  unfold Mat8.eval
  dsimp only
  have h0 : (x.xor y).b0 = bne x.b0 y.b0 := rfl
  have h1 : (x.xor y).b1 = bne x.b1 y.b1 := rfl
  have h2 : (x.xor y).b2 = bne x.b2 y.b2 := rfl
  have h3 : (x.xor y).b3 = bne x.b3 y.b3 := rfl
  have h4 : (x.xor y).b4 = bne x.b4 y.b4 := rfl
  have h5 : (x.xor y).b5 = bne x.b5 y.b5 := rfl
  have h6 : (x.xor y).b6 = bne x.b6 y.b6 := rfl
  have h7 : (x.xor y).b7 = bne x.b7 y.b7 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [cond_bne_oct]
  rw [xor_swap4 (cond x.b0 m.c0 Oct.zero) (cond y.b0 m.c0 Oct.zero),
      xor_swap4 (cond x.b2 m.c2 Oct.zero) (cond y.b2 m.c2 Oct.zero),
      xor_swap4 (cond x.b4 m.c4 Oct.zero) (cond y.b4 m.c4 Oct.zero),
      xor_swap4 (cond x.b6 m.c6 Oct.zero) (cond y.b6 m.c6 Oct.zero),
      xor_swap4 ((cond x.b0 m.c0 Oct.zero).xor (cond x.b1 m.c1 Oct.zero)),
      xor_swap4 ((cond x.b4 m.c4 Oct.zero).xor (cond x.b5 m.c5 Oct.zero)),
      xor_swap4 (((cond x.b0 m.c0 Oct.zero).xor (cond x.b1 m.c1 Oct.zero)).xor
                 ((cond x.b2 m.c2 Oct.zero).xor (cond x.b3 m.c3 Oct.zero)))]

private lemma eval_cond (m : Mat8) (b : Bool) (c : Oct) :
    m.eval (cond b c Oct.zero) = cond b (m.eval c) Oct.zero := by
  cases b <;> simp [Mat8.eval_zero]

theorem Mat8.eval_mul (m1 m2 : Mat8) (x : Oct) :
    (m1.mul m2).eval x = m1.eval (m2.eval x) := by
  calc (m1.mul m2).eval x
      = (((cond x.b0 (m1.eval m2.c0) Oct.zero).xor (cond x.b1 (m1.eval m2.c1) Oct.zero)).xor
         ((cond x.b2 (m1.eval m2.c2) Oct.zero).xor (cond x.b3 (m1.eval m2.c3) Oct.zero))).xor
        (((cond x.b4 (m1.eval m2.c4) Oct.zero).xor (cond x.b5 (m1.eval m2.c5) Oct.zero)).xor
         ((cond x.b6 (m1.eval m2.c6) Oct.zero).xor (cond x.b7 (m1.eval m2.c7) Oct.zero))) := rfl
    _ = m1.eval ((((cond x.b0 m2.c0 Oct.zero).xor (cond x.b1 m2.c1 Oct.zero)).xor
                  ((cond x.b2 m2.c2 Oct.zero).xor (cond x.b3 m2.c3 Oct.zero))).xor
                 (((cond x.b4 m2.c4 Oct.zero).xor (cond x.b5 m2.c5 Oct.zero)).xor
                  ((cond x.b6 m2.c6 Oct.zero).xor (cond x.b7 m2.c7 Oct.zero)))) := by
          simp only [Mat8.eval_xor, eval_cond]
    _ = m1.eval (m2.eval x) := rfl

theorem Mat8.eval_id (x : Oct) : Mat8.id.eval x = x := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  apply Oct.ext <;>
    simp [Mat8.id, Mat8.ofFn, Mat8.eval, basisOct, Oct.zero, Oct.xor] <;>
    (try cases b0) <;> (try cases b1) <;> (try cases b2) <;> (try cases b3) <;>
    (try cases b4) <;> (try cases b5) <;> (try cases b6) <;> (try cases b7) <;> rfl

theorem Mat8.ext_eval {m1 m2 : Mat8} (h : ∀ i : Fin 8, m1.eval (basisOct i) = m2.eval (basisOct i)) :
    m1 = m2 := by
  apply Mat8.ext
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 0
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 1
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 2
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 3
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 4
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 5
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 6
  · simpa [Mat8.eval, basisOct, Oct.xor_zero, Oct.zero_xor] using h 7

instance : Monoid Mat8 where
  mul := Mat8.mul
  one := Mat8.id
  mul_assoc a b c := Mat8.ext_eval fun i => by
    change ((a.mul b).mul c).eval (basisOct i) = (a.mul (b.mul c)).eval (basisOct i)
    simp only [Mat8.eval_mul]
  one_mul a := Mat8.ext_eval fun i => by
    change (Mat8.id.mul a).eval (basisOct i) = a.eval (basisOct i)
    rw [Mat8.eval_mul, Mat8.eval_id]
  mul_one a := Mat8.ext_eval fun i => by
    change (a.mul Mat8.id).eval (basisOct i) = a.eval (basisOct i)
    rw [Mat8.eval_mul, Mat8.eval_id]

@[simp] theorem Mat8.one_val : (1 : Mat8) = Mat8.id := rfl
@[simp] theorem Mat8.mul_val (a b : Mat8) : a * b = a.mul b := rfl

lemma Mat8.units_eval_inv (u : Mat8ˣ) (x : Oct) : u⁻¹.val.eval (u.val.eval x) = x := by
  rw [← Mat8.eval_mul, ← Mat8.mul_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Mat8.one_val, Mat8.eval_id]

lemma Mat8.units_eval_inv' (u : Mat8ˣ) (x : Oct) : u.val.eval (u⁻¹.val.eval x) = x := by
  rw [← Mat8.eval_mul, ← Mat8.mul_val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Mat8.one_val, Mat8.eval_id]

lemma Mat8.units_eval_injective (u : Mat8ˣ) : Function.Injective u.val.eval := by
  intro x y h
  rw [← Mat8.units_eval_inv u x, h, Mat8.units_eval_inv]

theorem octDecomp (x : Oct) :
    x = (((cond x.b0 (basisOct 0) Oct.zero).xor (cond x.b1 (basisOct 1) Oct.zero)).xor
         ((cond x.b2 (basisOct 2) Oct.zero).xor (cond x.b3 (basisOct 3) Oct.zero))).xor
        (((cond x.b4 (basisOct 4) Oct.zero).xor (cond x.b5 (basisOct 5) Oct.zero)).xor
         ((cond x.b6 (basisOct 6) Oct.zero).xor (cond x.b7 (basisOct 7) Oct.zero))) := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  apply Oct.ext <;>
    (try cases b0) <;> (try cases b1) <;> (try cases b2) <;> (try cases b3) <;>
    (try cases b4) <;> (try cases b5) <;> (try cases b6) <;> (try cases b7) <;> rfl

abbrev Amb := Mat8ˣ × Mat8ˣ × Mat8ˣ

def IsQIsom (m : Mat8) : Prop := ∀ x : Oct, (m.eval x).q = x.q

lemma IsQIsom.preserve_b {m : Mat8} (hm : IsQIsom m) (x y : Oct) :
    Oct.b (m.eval x) (m.eval y) = Oct.b x y := by
  dsimp only [Oct.b]
  rw [← Mat8.eval_xor, hm (x.xor y), hm x, hm y]

def G : Subgroup Amb where
  carrier := { g | IsQIsom g.1.val ∧ IsQIsom g.2.1.val ∧ IsQIsom g.2.2.val ∧
    ∀ x y : Oct, (g.1.val.eval x).mul (g.2.1.val.eval y) = (g.2.2.val.eval (x.mul y).bar).bar }
  one_mem' := by
    refine ⟨fun x => by simp [Mat8.eval_id], fun x => by simp [Mat8.eval_id],
      fun x => by simp [Mat8.eval_id], fun x y => ?_⟩
    simp [Mat8.eval_id, Oct.bar_bar]
  mul_mem' := by
    rintro g h ⟨hg1, hg2, hg3, hgt⟩ ⟨hh1, hh2, hh3, hht⟩
    refine ⟨fun x => by dsimp; rw [Mat8.eval_mul, hg1, hh1],
            fun x => by dsimp; rw [Mat8.eval_mul, hg2, hh2],
            fun x => by dsimp; rw [Mat8.eval_mul, hg3, hh3], fun x y => ?_⟩
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Mat8.mul_val, Mat8.eval_mul]
    rw [hgt, hht, Oct.bar_bar]
  inv_mem' := by
    rintro ⟨g1, g2, g3⟩ ⟨hg1, hg2, hg3, hgt⟩
    refine ⟨fun x => by dsimp; rw [← hg1 (g1⁻¹.val.eval x), Mat8.units_eval_inv'],
            fun x => by dsimp; rw [← hg2 (g2⁻¹.val.eval x), Mat8.units_eval_inv'],
            fun x => by dsimp; rw [← hg3 (g3⁻¹.val.eval x), Mat8.units_eval_inv'], fun x y => ?_⟩
    dsimp only [Prod.inv_mk]
    have hxy := hgt (g1⁻¹.val.eval x) (g2⁻¹.val.eval y)
    simp only [Mat8.units_eval_inv'] at hxy
    have hxy2 := congrArg Oct.bar hxy
    rw [Oct.bar_bar] at hxy2
    have hxy3 := congrArg g3⁻¹.val.eval hxy2
    rw [Mat8.units_eval_inv] at hxy3
    have hxy4 := congrArg Oct.bar hxy3
    rw [Oct.bar_bar] at hxy4
    exact hxy4.symm

def barMat : Mat8 := Mat8.ofFn Oct.bar

lemma barMat_eval (x : Oct) : barMat.eval x = x.bar := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  apply Oct.ext <;>
    simp [barMat, Mat8.ofFn, Mat8.eval, basisOct, Oct.bar, Oct.zero, Oct.xor] <;>
    (try cases b0) <;> (try cases b1) <;> (try cases b2) <;> (try cases b3) <;>
    (try cases b4) <;> (try cases b5) <;> (try cases b6) <;> (try cases b7) <;> rfl

lemma barMat_mul_self : barMat * barMat = 1 := by
  apply Mat8.ext_eval; intro i; simp [Mat8.eval_mul, barMat_eval, Oct.bar_bar, Mat8.eval_id]

def barUnit : Mat8ˣ := ⟨barMat, barMat, barMat_mul_self, barMat_mul_self⟩

@[simp] lemma barUnit_val : (barUnit : Mat8) = barMat := rfl

def sigmaAmb (g : Amb) : Amb :=
  (barUnit * g.2.1 * barUnit, barUnit * g.1 * barUnit, barUnit * g.2.2 * barUnit)

lemma sigmaAmb_invol (g : Amb) : sigmaAmb (sigmaAmb g) = g := by
  have hb : barUnit * barUnit = 1 := Units.ext barMat_mul_self
  rcases g with ⟨g1, g2, g3⟩
  simp only [sigmaAmb, mul_assoc, hb, mul_one]
  simp only [← mul_assoc, hb, one_mul]

lemma sigmaAmb_mul (g h : Amb) : sigmaAmb (g * h) = sigmaAmb g * sigmaAmb h := by
  have hb : barUnit * barUnit = 1 := Units.ext barMat_mul_self
  rcases g with ⟨g1, g2, g3⟩; rcases h with ⟨h1, h2, h3⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [sigmaAmb, Prod.fst_mul, Prod.snd_mul, mul_assoc] <;>
    rw [← mul_assoc barUnit _ (barUnit * _), ← mul_assoc barUnit barUnit _, hb, one_mul, mul_assoc]

lemma sigmaAmb_mem {g : Amb} (hg : g ∈ G) : sigmaAmb g ∈ G := by
  rcases hg with ⟨hg1, hg2, hg3, hgt⟩
  have hq : ∀ (u : Mat8ˣ), IsQIsom u.val → IsQIsom (barUnit * u * barUnit).val := by
    intro u hu x
    simp only [Units.val_mul, barUnit_val, Mat8.mul_val, Mat8.eval_mul, barMat_eval, Oct.q_bar]
    exact (hu x.bar).trans (Oct.q_bar x)
  refine ⟨hq g.2.1 hg2, hq g.1 hg1, hq g.2.2 hg3, fun x y => ?_⟩
  simp only [sigmaAmb, Units.val_mul, barUnit_val, Mat8.mul_val, Mat8.eval_mul, barMat_eval, Oct.bar_bar]
  rw [← Oct.bar_mul, hgt y.bar x.bar, Oct.bar_bar, Oct.bar_mul, Oct.bar_bar, Oct.bar_bar]

def sigmaEquiv : ↥G ≃* ↥G where
  toFun g := ⟨sigmaAmb g.1, sigmaAmb_mem g.2⟩
  invFun g := ⟨sigmaAmb g.1, sigmaAmb_mem g.2⟩
  left_inv g := Subtype.ext (sigmaAmb_invol g.1)
  right_inv g := Subtype.ext (sigmaAmb_invol g.1)
  map_mul' g h := Subtype.ext (sigmaAmb_mul g.1 h.1)

-- Explicit spinPair construction and fast boolean checker for membership in G!
def spinPairRaw (u v : Oct) : Mat8 × Mat8 × Mat8 :=
  let bu := u.bar
  let bv := v.bar
  (Mat8.ofFn (fun x => (u.mul ((bv.mul x).mul bv)).mul u),
   Mat8.ofFn (fun y => bu.mul (v.mul y)),
   Mat8.ofFn (fun z => (z.mul v).mul bu))

def allOct : List Oct :=
  let bs := [false, true]
  bs.flatMap fun b7 => bs.flatMap fun b6 => bs.flatMap fun b5 => bs.flatMap fun b4 =>
  bs.flatMap fun b3 => bs.flatMap fun b2 => bs.flatMap fun b1 => bs.map fun b0 =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

lemma mem_allOct (x : Oct) : x ∈ allOct := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  have hb : ∀ b : Bool, b ∈ ([false, true] : List Bool) := by intro b; cases b <;> simp
  simp only [allOct, List.mem_flatMap, List.mem_map]
  exact ⟨b7, hb b7, b6, hb b6, b5, hb b5, b4, hb b4, b3, hb b3, b2, hb b2, b1, hb b1, b0, hb b0, rfl⟩

def basisList : List Oct :=
  [basisOct 0, basisOct 1, basisOct 2, basisOct 3, basisOct 4, basisOct 5, basisOct 6, basisOct 7]

def checkSpinPair (u v : Oct) : Bool :=
  let (m1, m2, m3) := spinPairRaw u v
  let (n1, n2, n3) := spinPairRaw v u
  (m1.mul n1 == Mat8.id) && (n1.mul m1 == Mat8.id) &&
  (m2.mul n2 == Mat8.id) && (n2.mul m2 == Mat8.id) &&
  (m3.mul n3 == Mat8.id) && (n3.mul m3 == Mat8.id) &&
  allOct.all (fun x => ((m1.eval x).q == x.q) && ((m2.eval x).q == x.q) && ((m3.eval x).q == x.q)) &&
  basisList.all (fun x => basisList.all (fun y =>
    (m1.eval x).mul (m2.eval y) == (m3.eval (x.mul y).bar).bar))

private lemma bilinear_on_basis (m1 m2 m3 : Mat8)
    (hb : ∀ i j : Fin 8,
      (m1.eval (basisOct i)).mul (m2.eval (basisOct j)) =
        (m3.eval ((basisOct i).mul (basisOct j)).bar).bar) :
    ∀ x y : Oct, (m1.eval x).mul (m2.eval y) = (m3.eval (x.mul y).bar).bar := by
  have hlin_l : ∀ x1 x2 y,
      (m1.eval x1).mul (m2.eval y) = (m3.eval (x1.mul y).bar).bar →
      (m1.eval x2).mul (m2.eval y) = (m3.eval (x2.mul y).bar).bar →
      (m1.eval (x1.xor x2)).mul (m2.eval y) = (m3.eval ((x1.xor x2).mul y).bar).bar := by
    intro x1 x2 y e1 e2
    rw [Mat8.eval_xor, Oct.mul_xor_left, e1, e2, Oct.mul_xor_left, Oct.bar_xor, Mat8.eval_xor, Oct.bar_xor]
  have hlin_r : ∀ x y1 y2,
      (m1.eval x).mul (m2.eval y1) = (m3.eval (x.mul y1).bar).bar →
      (m1.eval x).mul (m2.eval y2) = (m3.eval (x.mul y2).bar).bar →
      (m1.eval x).mul (m2.eval (y1.xor y2)) = (m3.eval (x.mul (y1.xor y2)).bar).bar := by
    intro x y1 y2 e1 e2
    rw [Mat8.eval_xor, Oct.mul_xor_right, e1, e2, Oct.mul_xor_right, Oct.bar_xor, Mat8.eval_xor, Oct.bar_xor]
  have hzero_l : ∀ y, (m1.eval Oct.zero).mul (m2.eval y) = (m3.eval (Oct.zero.mul y).bar).bar := by
    intro y; rw [Mat8.eval_zero, Oct.zero_mul, Oct.zero_mul]; rfl
  have hzero_r : ∀ x, (m1.eval x).mul (m2.eval Oct.zero) = (m3.eval (x.mul Oct.zero).bar).bar := by
    intro x; rw [Mat8.eval_zero, Oct.mul_zero, Oct.mul_zero]; rfl
  have hcond_r : ∀ (i : Fin 8) (b : Bool) (j : Fin 8),
      (m1.eval (basisOct i)).mul (m2.eval (cond b (basisOct j) Oct.zero)) =
        (m3.eval ((basisOct i).mul (cond b (basisOct j) Oct.zero)).bar).bar := by
    intro i b j; cases b
    · exact hzero_r _
    · exact hb i j
  have hbasis_y : ∀ (i : Fin 8) (y : Oct),
      (m1.eval (basisOct i)).mul (m2.eval y) = (m3.eval ((basisOct i).mul y).bar).bar := by
    intro i y; rw [octDecomp y]
    exact hlin_r _ _ _
      (hlin_r _ _ _ (hlin_r _ _ _ (hcond_r i y.b0 0) (hcond_r i y.b1 1))
                    (hlin_r _ _ _ (hcond_r i y.b2 2) (hcond_r i y.b3 3)))
      (hlin_r _ _ _ (hlin_r _ _ _ (hcond_r i y.b4 4) (hcond_r i y.b5 5))
                    (hlin_r _ _ _ (hcond_r i y.b6 6) (hcond_r i y.b7 7)))
  have hcond_l : ∀ (b : Bool) (i : Fin 8) (y : Oct),
      (m1.eval (cond b (basisOct i) Oct.zero)).mul (m2.eval y) =
        (m3.eval ((cond b (basisOct i) Oct.zero).mul y).bar).bar := by
    intro b i y; cases b
    · exact hzero_l y
    · exact hbasis_y i y
  intro x y; rw [octDecomp x]
  exact hlin_l _ _ _
    (hlin_l _ _ _ (hlin_l _ _ _ (hcond_l x.b0 0 y) (hcond_l x.b1 1 y))
                  (hlin_l _ _ _ (hcond_l x.b2 2 y) (hcond_l x.b3 3 y)))
    (hlin_l _ _ _ (hlin_l _ _ _ (hcond_l x.b4 4 y) (hcond_l x.b5 5 y))
                  (hlin_l _ _ _ (hcond_l x.b6 6 y) (hcond_l x.b7 7 y)))

def mkSpinElem (u v : Oct) (h : checkSpinPair u v = true) : ↥G :=
  ⟨(⟨(spinPairRaw u v).1, (spinPairRaw v u).1,
     by simp only [checkSpinPair, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1,
     by simp only [checkSpinPair, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2⟩,
    ⟨(spinPairRaw u v).2.1, (spinPairRaw v u).2.1,
     by simp only [checkSpinPair, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2,
     by simp only [checkSpinPair, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2⟩,
    ⟨(spinPairRaw u v).2.2, (spinPairRaw v u).2.2,
     by simp only [checkSpinPair, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2,
     by simp only [checkSpinPair, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2⟩),
   by
    simp only [checkSpinPair, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨_, hq⟩, hb⟩
    have hqx := fun x => List.all_eq_true.mp hq x (mem_allOct x)
    simp only [Bool.and_eq_true, beq_iff_eq] at hqx
    refine ⟨fun x => (hqx x).1.1, fun x => (hqx x).1.2, fun x => (hqx x).2, ?_⟩
    apply bilinear_on_basis
    intro i j
    have hi : basisOct i ∈ basisList := by fin_cases i <;> simp [basisList]
    have hj : basisOct j ∈ basisList := by fin_cases j <;> simp [basisList]
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hb _ hi) _ hj)⟩

-- First-projection faithfulness and exclusion of barMat!
theorem G_fst_injective : Function.Injective (fun g : ↥G => g.1.1) := by
  rintro ⟨⟨g1, g2, g3⟩, hg1, hg2, hg3, hgt⟩ ⟨⟨h1, h2, h3⟩, hh1, hh2, hh3, hht⟩ (heq : g1 = h1)
  suffices ∀ k : ↥G, k.1.1 = 1 → k = 1 by
    have hk : (⟨(g1, g2, g3), hg1, hg2, hg3, hgt⟩ * ⟨(h1, h2, h3), hh1, hh2, hh3, hht⟩⁻¹ : ↥G).1.1 = 1 := by
      simp [heq]
    exact mul_inv_eq_one.mp (this _ hk)
  rintro ⟨⟨k1, k2, k3⟩, _, hk2, _, hkt⟩ rfl
  have hg23 : ∀ y : Oct, k2.val.eval y = (k3.val.eval y.bar).bar := by
    intro y
    have := hkt Oct.e y
    simpa [Mat8.eval_id, Oct.e_mul, Oct.bar_bar] using this
  have hmul : ∀ x y : Oct, x.mul (k2.val.eval y) = k2.val.eval (x.mul y) := by
    intro x y
    have := hkt x y
    simpa [Mat8.eval_id, ← hg23 (x.mul y)] using this
  let c := k2.val.eval Oct.e
  have hc_eq : ∀ x : Oct, k2.val.eval x = x.mul c := by
    intro x; simpa [Oct.mul_e] using (hmul x Oct.e).symm
  have hc_q : c.q = true := by
    have := hk2 Oct.e
    simpa [c, Oct.e, Oct.q] using this
  have hassoc : ∀ x y : Oct, x.mul (y.mul c) = (x.mul y).mul c := by
    intro x y; rw [← hc_eq y, hmul, hc_eq]
  have hc_is_e : c = Oct.e := by
    have h1 := hassoc (Oct.ofNat 1) (Oct.ofNat 36)
    have h2 := hassoc (Oct.ofNat 8) (Oct.ofNat 20)
    have hcheck : allOct.all (fun w =>
        !(w.q) ||
        !(((Oct.ofNat 1).mul ((Oct.ofNat 36).mul w)) == (((Oct.ofNat 1).mul (Oct.ofNat 36)).mul w)) ||
        !(((Oct.ofNat 8).mul ((Oct.ofNat 20).mul w)) == (((Oct.ofNat 8).mul (Oct.ofNat 20)).mul w)) ||
        (w == Oct.e)) = true := by decide +kernel
    have hcw := List.all_eq_true.mp hcheck c (mem_allOct c)
    simp [hc_q, h1, h2] at hcw
    exact hcw
  have hk2_id : k2 = 1 := Units.ext (Mat8.ext_eval fun i => by
    rw [hc_eq, hc_is_e, Oct.mul_e, Units.val_one, Mat8.one_val, Mat8.eval_id])
  have hk3_id : k3 = 1 := Units.ext (Mat8.ext_eval fun i => by
    have := congrArg Oct.bar (hg23 (basisOct i).bar)
    rw [Oct.bar_bar, Oct.bar_bar, hk2_id, Units.val_one, Mat8.one_val, Mat8.eval_id, Oct.bar_bar] at this
    rw [Units.val_one, Mat8.one_val, Mat8.eval_id]
    exact this.symm)
  exact Subtype.ext (Prod.ext rfl (Prod.ext hk2_id hk3_id))

theorem G_fst_ne_bar (g : ↥G) : g.1.1.val ≠ barMat := by
  rcases g with ⟨⟨g1, g2, g3⟩, _, hg2, _, hgt⟩
  dsimp only at hg2 hgt ⊢
  intro hbar
  have hg23 : ∀ y : Oct, g2.val.eval y = (g3.val.eval y.bar).bar := by
    intro y
    have := hgt Oct.e y
    have he : Oct.e.bar = Oct.e := rfl
    simpa [hbar, barMat_eval, he, Oct.e_mul, Oct.bar_bar] using this
  have hmul : ∀ x y : Oct, x.bar.mul (g2.val.eval y) = g2.val.eval (x.mul y) := by
    intro x y
    have := hgt x y
    simpa [hbar, barMat_eval, ← hg23 (x.mul y)] using this
  let c := g2.val.eval Oct.e
  have hc_eq : ∀ x : Oct, g2.val.eval x = x.bar.mul c := by
    intro x; simpa [Oct.mul_e] using (hmul x Oct.e).symm
  have hc_q : c.q = true := by
    have := hg2 Oct.e
    simpa [c, Oct.e, Oct.q] using this
  have h1 : (Oct.ofNat 1).bar.mul ((Oct.ofNat 4).bar.mul c) = ((Oct.ofNat 1).mul (Oct.ofNat 4)).bar.mul c := by
    rw [← hc_eq (Oct.ofNat 4), hmul, hc_eq]
  have h2 : (Oct.ofNat 1).bar.mul ((Oct.ofNat 80).bar.mul c) = ((Oct.ofNat 1).mul (Oct.ofNat 80)).bar.mul c := by
    rw [← hc_eq (Oct.ofNat 80), hmul, hc_eq]
  have hno : allOct.all (fun w =>
      !(w.q) ||
      !(((Oct.ofNat 1).bar.mul ((Oct.ofNat 4).bar.mul w)) == (((Oct.ofNat 1).mul (Oct.ofNat 4)).bar.mul w)) ||
      !(((Oct.ofNat 1).bar.mul ((Oct.ofNat 80).bar.mul w)) == (((Oct.ofNat 1).mul (Oct.ofNat 80)).bar.mul w))) = true := by
    decide +kernel
  have hcw := List.all_eq_true.mp hno c (mem_allOct c)
  simp [hc_q, h1, h2] at hcw

end MO509580


namespace MO509580

-- 1. General Orbit-Stabilizer Cardinality Lemma
theorem orbit_stab_card {H X : Type*} [Group H] [Finite H] [Fintype X]
    (act : H → X → X) (h1 : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (x0 : X) (S : Subgroup H) (hS : ∀ g, g ∈ S ↔ act g x0 = x0)
    (htrans : ∀ x : X, ∃ g : H, act g x0 = x) :
    S.index = Fintype.card X ∧ Nat.card H = Nat.card ↥S * Fintype.card X := by
  have hwd : ∀ a b : H, QuotientGroup.leftRel S a b → act a x0 = act b x0 := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have := (hS (a⁻¹ * b)).mp hab
    calc act a x0 = act a (act (a⁻¹ * b) x0) := by rw [this]
      _ = act (a * (a⁻¹ * b)) x0 := (hmul _ _ _).symm
      _ = act b x0 := by simp
  let f : H ⧸ S → X := Quotient.lift (fun g => act g x0) hwd
  have hinj : Function.Injective f := by
    intro q1 q2 hq
    refine Quotient.inductionOn₂ q1 q2 (fun a b hab => ?_) hq
    have hab' : act a x0 = act b x0 := hab
    apply Quotient.sound
    change QuotientGroup.leftRel S a b
    rw [QuotientGroup.leftRel_apply, hS]
    calc act (a⁻¹ * b) x0 = act a⁻¹ (act b x0) := hmul _ _ _
      _ = act a⁻¹ (act a x0) := by rw [hab']
      _ = act (a⁻¹ * a) x0 := (hmul _ _ _).symm
      _ = x0 := by simp [h1]
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨g, hg⟩ := htrans x
    exact ⟨QuotientGroup.mk g, hg⟩
  have heq : S.index = Fintype.card X := by
    change Nat.card (H ⧸ S) = Fintype.card X
    rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card]
  exact ⟨heq, by rw [← Subgroup.card_mul_index S, heq]⟩

-- 2. Alternating Group Generation & Cardinality on Fin 9
theorem alt_fin9_le_of_three_cycles (R : Subgroup (Equiv.Perm (Fin 9)))
    (h3 : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → Equiv.swap 0 1 * Equiv.swap 1 k ∈ R) :
    alternatingGroup (Fin 9) ≤ R := by
  have hsw_eq : ∀ z : Fin 9, z ≠ 0 → z ≠ 1 →
      Equiv.swap 0 z * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 1 z := by
    decide +kernel
  have hpair_i0 : ∀ x y : Fin 9, x ≠ 0 → y ≠ 0 → Equiv.swap 0 x * Equiv.swap 0 y ∈ R := by
    intro x y hx hy
    have hsw : ∀ z : Fin 9, z ≠ 0 → z ≠ 1 → Equiv.swap 0 z * Equiv.swap 0 1 ∈ R := by
      intro z hz0 hz1; rw [hsw_eq z hz0 hz1]; exact h3 z hz0 hz1
    by_cases hx1 : x = 1
    · subst hx1
      by_cases hy1 : y = 1
      · subst hy1; simp [R.one_mem]
      · simpa [mul_inv_rev] using R.inv_mem (hsw y hy hy1)
    · by_cases hy1 : y = 1
      · subst hy1; exact hsw x hx hx1
      · simpa [mul_inv_rev, mul_assoc] using R.mul_mem (hsw x hx hx1) (R.inv_mem (hsw y hy hy1))
  have h_to_i0 : ∀ a b : Fin 9, a ≠ b →
      (∃ x : Fin 9, x ≠ 0 ∧ Equiv.swap a b = Equiv.swap 0 x) ∨
      (∃ x y z : Fin 9, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
        Equiv.swap a b = Equiv.swap 0 x * (Equiv.swap 0 y * Equiv.swap 0 z)) := by
    decide +kernel
  have hpair_any : ∀ a b c d : Fin 9, a ≠ b → c ≠ d → Equiv.swap a b * Equiv.swap c d ∈ R := by
    intro a b c d hab hcd
    rcases h_to_i0 a b hab with ⟨x1, hx1, he1⟩ | ⟨x1, y1, z1, hx1, hy1, hz1, he1⟩ <;>
    rcases h_to_i0 c d hcd with ⟨x2, hx2, he2⟩ | ⟨x2, y2, z2, hx2, hy2, hz2, he2⟩
    · rw [he1, he2]; exact hpair_i0 x1 x2 hx1 hx2
    · rw [he1, he2, ← mul_assoc]
      exact R.mul_mem (hpair_i0 x1 x2 hx1 hx2) (hpair_i0 y2 z2 hy2 hz2)
    · rw [he1, he2]
      have : Equiv.swap 0 x1 * (Equiv.swap 0 y1 * Equiv.swap 0 z1) * Equiv.swap 0 x2 =
          (Equiv.swap 0 x1 * Equiv.swap 0 y1) * (Equiv.swap 0 z1 * Equiv.swap 0 x2) := by
        simp [mul_assoc]
      rw [this]
      exact R.mul_mem (hpair_i0 x1 y1 hx1 hy1) (hpair_i0 z1 x2 hz1 hx2)
    · rw [he1, he2]
      have p1 := hpair_i0 x1 y1 hx1 hy1
      have p2 := hpair_i0 z1 x2 hz1 hx2
      have p3 := hpair_i0 y2 z2 hy2 hz2
      simpa [mul_assoc] using R.mul_mem (R.mul_mem p1 p2) p3
  have hdecomp : ∀ σ : Equiv.Perm (Fin 9),
      (Equiv.Perm.sign σ = 1 ∧ σ ∈ R) ∨ (Equiv.Perm.sign σ = -1 ∧ Equiv.swap 0 1 * σ ∈ R) := by
    intro σ
    refine Equiv.Perm.swap_induction_on σ (Or.inl ⟨by simp, R.one_mem⟩) ?_
    intro τ x y hxy ih
    rcases ih with ⟨hs, hτ⟩ | ⟨hs, hτ⟩
    · right
      refine ⟨by simp [Equiv.Perm.sign_swap hxy, hs], ?_⟩
      rw [← mul_assoc]
      exact R.mul_mem (hpair_any 0 1 x y (by decide) hxy) hτ
    · left
      refine ⟨by simp [Equiv.Perm.sign_swap hxy, hs], ?_⟩
      have : Equiv.swap x y * τ = (Equiv.swap x y * Equiv.swap 0 1) * (Equiv.swap 0 1 * τ) := by
        simp [← mul_assoc]
      rw [this]
      exact R.mul_mem (hpair_any x y 0 1 hxy (by decide)) hτ
  intro σ hσ
  rw [Equiv.Perm.mem_alternatingGroup] at hσ
  rcases hdecomp σ with ⟨_, h⟩ | ⟨hs, _⟩
  · exact h
  · rw [hσ] at hs; norm_num at hs

theorem card_alternating_fin9 : Nat.card ↥(alternatingGroup (Fin 9)) = 181440 := by
  let s : Equiv.Perm (Fin 9) := Equiv.swap 0 1
  have hs_sign : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
  let e : ↥(alternatingGroup (Fin 9)) ⊕ ↥(alternatingGroup (Fin 9)) ≃ Equiv.Perm (Fin 9) :=
    Equiv.ofBijective
      (fun x => match x with | Sum.inl a => a.1 | Sum.inr a => s * a.1)
      ⟨by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exfalso
          have ha := Equiv.Perm.mem_alternatingGroup.mp a.2
          have hb := Equiv.Perm.mem_alternatingGroup.mp b.2
          have := congrArg Equiv.Perm.sign h
          simp [hs_sign, ha, hb] at this
        · exfalso
          have ha := Equiv.Perm.mem_alternatingGroup.mp a.2
          have hb := Equiv.Perm.mem_alternatingGroup.mp b.2
          have := congrArg Equiv.Perm.sign h
          simp [hs_sign, ha, hb] at this
        · exact congrArg Sum.inr (Subtype.ext (mul_left_cancel h)),
       by
        intro σ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · exact ⟨Sum.inl ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr h1⟩, rfl⟩
        · refine ⟨Sum.inr ⟨s * σ, Equiv.Perm.mem_alternatingGroup.mpr ?_⟩, by simp [s, ← mul_assoc]⟩
          simp [hs_sign, hm1]⟩
  have hc := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 9)), Fintype.card_perm,
      Fintype.card_fin] at hc
  have hfac : Nat.factorial 9 = 362880 := by decide
  omega

-- 3. Base Clique C0 and Subgroup A1 ≃* A_9
def c0Vec : Fin 9 → Oct
  | 0 => Oct.ofNat 1
  | 1 => Oct.ofNat 2
  | 2 => Oct.ofNat 39
  | 3 => Oct.ofNat 79
  | 4 => Oct.ofNat 123
  | 5 => Oct.ofNat 159
  | 6 => Oct.ofNat 179
  | 7 => Oct.ofNat 215
  | 8 => Oct.ofNat 235

def c0List : List Oct :=
  [c0Vec 0, c0Vec 1, c0Vec 2, c0Vec 3, c0Vec 4, c0Vec 5, c0Vec 6, c0Vec 7, c0Vec 8]

lemma c0Vec_injective : Function.Injective c0Vec := by decide +kernel

lemma mem_c0List_iff (x : Oct) : x ∈ c0List ↔ ∃ i : Fin 9, c0Vec i = x := by
  constructor
  · intro hx
    simp only [c0List, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [c0List]

def A1 : Subgroup ↥G where
  carrier := { g | ∀ x : Oct, x ∈ c0List ↔ g.1.1.val.eval x ∈ c0List }
  one_mem' := fun x => by
    change x ∈ c0List ↔ Mat8.id.eval x ∈ c0List
    rw [Mat8.eval_id]
  mul_mem' := fun {g h} hg hh x => by
    simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, Mat8.mul_val, Mat8.eval_mul]
    exact (hh x).trans (hg (h.1.1.val.eval x))
  inv_mem' := fun {g} hg x => by
    simp only [Subgroup.coe_inv, Prod.fst_inv]
    have := hg (g.1.1⁻¹.val.eval x)
    rw [Mat8.units_eval_inv'] at this
    exact this.symm

noncomputable def phiFun (g : ↥A1) (i : Fin 9) : Fin 9 :=
  Classical.choose ((mem_c0List_iff _).mp ((g.2 (c0Vec i)).mp ((mem_c0List_iff _).mpr ⟨i, rfl⟩)))

lemma c0Vec_phiFun (g : ↥A1) (i : Fin 9) : c0Vec (phiFun g i) = g.1.1.1.val.eval (c0Vec i) :=
  Classical.choose_spec ((mem_c0List_iff _).mp ((g.2 (c0Vec i)).mp ((mem_c0List_iff _).mpr ⟨i, rfl⟩)))

noncomputable def phiA1 : ↥A1 →* Equiv.Perm (Fin 9) where
  toFun g :=
    { toFun := phiFun g
      invFun := phiFun g⁻¹
      left_inv := fun i => c0Vec_injective (by
        rw [c0Vec_phiFun, c0Vec_phiFun]
        exact Mat8.units_eval_inv g.1.1.1 (c0Vec i))
      right_inv := fun i => c0Vec_injective (by
        rw [c0Vec_phiFun, c0Vec_phiFun]
        exact Mat8.units_eval_inv' g.1.1.1 (c0Vec i)) }
  map_one' := Equiv.ext fun i => c0Vec_injective (by
    change c0Vec (phiFun 1 i) = c0Vec i
    rw [c0Vec_phiFun]
    exact Mat8.eval_id (c0Vec i))
  map_mul' g h := Equiv.ext fun i => c0Vec_injective (by
    change c0Vec (phiFun (g * h) i) = c0Vec (phiFun g (phiFun h i))
    rw [c0Vec_phiFun, c0Vec_phiFun, c0Vec_phiFun]
    exact Mat8.eval_mul g.1.1.1.val h.1.1.1.val (c0Vec i))

lemma phiA1_spec (g : ↥A1) (i : Fin 9) : c0Vec (phiA1 g i) = g.1.1.1.val.eval (c0Vec i) :=
  c0Vec_phiFun g i

private lemma c0_basis_formulas :
    basisOct 0 = c0Vec 0 ∧
    basisOct 1 = c0Vec 1 ∧
    basisOct 2 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 3).xor (c0Vec 5))).xor (c0Vec 7) ∧
    basisOct 3 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 2).xor (c0Vec 5))).xor (c0Vec 6) ∧
    basisOct 4 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 2).xor (c0Vec 3))).xor (c0Vec 4) ∧
    basisOct 5 = ((c0Vec 2).xor (c0Vec 3)).xor ((c0Vec 5).xor (c0Vec 7)) ∧
    basisOct 6 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 2).xor (c0Vec 6))).xor (c0Vec 7) ∧
    basisOct 7 = ((c0Vec 4).xor (c0Vec 5)).xor ((c0Vec 6).xor (c0Vec 7)) := by
  decide +kernel

theorem phiA1_injective : Function.Injective phiA1 := by
  suffices ∀ g : ↥A1, phiA1 g = 1 → g = 1 by
    intro g h heq
    have hg1 : phiA1 (g * h⁻¹) = 1 := by simp [heq]
    exact mul_inv_eq_one.mp (this _ hg1)
  intro g hg
  have hfix : ∀ i : Fin 9, g.1.1.1.val.eval (c0Vec i) = c0Vec i := by
    intro i; rw [← phiA1_spec, hg]; rfl
  rcases c0_basis_formulas with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  have hfin8 : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  have hm : g.1.1.1 = 1 := Units.ext (Mat8.ext_eval fun i => by
    rcases hfin8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e0, hfix 0, Units.val_one, Mat8.one_val, Mat8.eval_id]
    · rw [e1, hfix 1, Units.val_one, Mat8.one_val, Mat8.eval_id]
    · rw [e2]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
    · rw [e3]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
    · rw [e4]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
    · rw [e5]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
    · rw [e6]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
    · rw [e7]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id])
  exact Subtype.ext (G_fst_injective hm)

theorem swap01_not_mem_phiA1_range : Equiv.swap (0 : Fin 9) 1 ∉ phiA1.range := by
  rintro ⟨g, hg⟩
  have h0 : g.1.1.1.val.eval (c0Vec 0) = c0Vec 1 := by rw [← phiA1_spec, hg]; decide
  have h1 : g.1.1.1.val.eval (c0Vec 1) = c0Vec 0 := by rw [← phiA1_spec, hg]; decide
  have hk : ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → g.1.1.1.val.eval (c0Vec i) = c0Vec i := by
    intro i hi0 hi1; rw [← phiA1_spec, hg, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
  have hk2 := hk 2 (by decide) (by decide)
  have hk3 := hk 3 (by decide) (by decide)
  have hk4 := hk 4 (by decide) (by decide)
  have hk5 := hk 5 (by decide) (by decide)
  have hk6 := hk 6 (by decide) (by decide)
  have hk7 := hk 7 (by decide) (by decide)
  have h01 : (g.1.1.1.val.eval (c0Vec 0)).xor (g.1.1.1.val.eval (c0Vec 1)) = (c0Vec 0).xor (c0Vec 1) := by
    rw [h0, h1, Oct.xor_comm]
  rcases c0_basis_formulas with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  have hfin8 : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  have hbar : g.1.1.1.val = barMat := Mat8.ext_eval fun i => by
    rcases hfin8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [e0, h0]; rfl
    · rw [e1, h1]; rfl
    · rw [e2]; simp only [Mat8.eval_xor, h01, hk3, hk5, hk7]; rfl
    · rw [e3]; simp only [Mat8.eval_xor, h01, hk2, hk5, hk6]; rfl
    · rw [e4]; simp only [Mat8.eval_xor, h01, hk2, hk3, hk4]; rfl
    · rw [e5]; simp only [Mat8.eval_xor, hk2, hk3, hk5, hk7]; rfl
    · rw [e6]; simp only [Mat8.eval_xor, h01, hk2, hk6, hk7]; rfl
    · rw [e7]; simp only [Mat8.eval_xor, hk4, hk5, hk6, hk7]; rfl
  exact G_fst_ne_bar g.1 hbar

private lemma check_a1_gen (k : Fin 9) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    checkSpinPair ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec k)) = true := by
  revert k hk0 hk1; decide +kernel

def a1GenG (k : Fin 9) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : ↥G :=
  mkSpinElem ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec k)) (check_a1_gen k hk0 hk1)

private lemma a1Gen_act_c0 (k : Fin 9) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (i : Fin 9) :
    (a1GenG k hk0 hk1).1.1.val.eval (c0Vec i) =
      c0Vec ((Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 k) i) := by
  have hall : ∀ (k' i' : Fin 9), k' ≠ 0 → k' ≠ 1 →
      (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec k'))).1.eval (c0Vec i') =
        c0Vec ((Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 k') i') := by decide +kernel
  exact hall k i hk0 hk1

def a1Gen (k : Fin 9) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : ↥A1 :=
  ⟨a1GenG k hk0 hk1, fun x => by
    constructor
    · rintro hx
      obtain ⟨i, rfl⟩ := (mem_c0List_iff x).mp hx
      rw [a1Gen_act_c0 k hk0 hk1 i]
      exact (mem_c0List_iff _).mpr ⟨_, rfl⟩
    · intro hx
      obtain ⟨j, hj⟩ := (mem_c0List_iff _).mp hx
      let σ : Equiv.Perm (Fin 9) := Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 k
      have hσ_app : (Equiv.swap (0 : Fin 9) 1 * Equiv.swap 1 k) (σ⁻¹ j) = j :=
        σ.apply_symm_apply j
      have hj' : (a1GenG k hk0 hk1).1.1.val.eval (c0Vec (σ⁻¹ j)) = (a1GenG k hk0 hk1).1.1.val.eval x := by
        rw [a1Gen_act_c0 k hk0 hk1 (σ⁻¹ j), hσ_app, hj]
      have hx_eq := Mat8.units_eval_injective (a1GenG k hk0 hk1).1.1 hj'
      rw [← hx_eq]
      exact (mem_c0List_iff _).mpr ⟨_, rfl⟩⟩

theorem phiA1_range_eq : phiA1.range = alternatingGroup (Fin 9) := by
  have hle : alternatingGroup (Fin 9) ≤ phiA1.range := by
    apply alt_fin9_le_of_three_cycles
    intro k hk0 hk1
    refine ⟨a1Gen k hk0 hk1, Equiv.ext fun i => c0Vec_injective ?_⟩
    rw [phiA1_spec]
    exact a1Gen_act_c0 k hk0 hk1 i
  apply le_antisymm _ hle
  rintro σ ⟨g, rfl⟩
  rw [Equiv.Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (phiA1 g)) with h1 | hm1
  · exact h1
  · exfalso
    have hprod : Equiv.swap (0 : Fin 9) 1 * phiA1 g ∈ alternatingGroup (Fin 9) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 9) ≠ 1), hm1]
    have hmem := phiA1.range.mul_mem (hle hprod) (phiA1.range.inv_mem ⟨g, rfl⟩)
    rw [mul_assoc, mul_inv_cancel, mul_one] at hmem
    exact swap01_not_mem_phiA1_range hmem

noncomputable def equivA1Alt9 : ↥A1 ≃* ↥(alternatingGroup (Fin 9)) :=
  MulEquiv.ofBijective
    (phiA1.codRestrict (alternatingGroup (Fin 9)) (fun g => by rw [← phiA1_range_eq]; exact ⟨g, rfl⟩))
    ⟨fun a b h => phiA1_injective (congrArg Subtype.val h),
     fun ⟨σ, hσ⟩ => by
       have hmem : σ ∈ phiA1.range := by rwa [phiA1_range_eq]
       obtain ⟨g, hg⟩ := hmem
       exact ⟨g, Subtype.ext hg⟩⟩

lemma phiA1_equiv_symm (σ : ↥(alternatingGroup (Fin 9))) : phiA1 (equivA1Alt9.symm σ) = σ.1 := by
  have h := equivA1Alt9.apply_symm_apply σ
  exact congrArg Subtype.val h

theorem card_A1 : Nat.card ↥A1 = 181440 := by
  rw [Nat.card_congr equivA1Alt9.toEquiv, card_alternating_fin9]

theorem isSimple_A1 : IsSimpleGroup ↥A1 := by
  have hs : IsSimpleGroup ↥(alternatingGroup (Fin 9)) :=
    alternatingGroup.isSimpleGroup (by simp)
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top_of_normal := ?_ }
  · obtain ⟨x, y, hxy⟩ := hs.exists_pair_ne
    exact ⟨equivA1Alt9.symm x, equivA1Alt9.symm y, fun h => hxy (equivA1Alt9.symm.injective h)⟩
  · intro N hN
    let M : Subgroup ↥(alternatingGroup (Fin 9)) := N.map equivA1Alt9.toMonoidHom
    have hM : M.Normal := ⟨fun m hm g => by
      obtain ⟨a, rfl⟩ := equivA1Alt9.surjective g
      obtain ⟨n, hn, rfl⟩ := hm
      exact ⟨a * n * a⁻¹, hN.conj_mem n hn a, by simp⟩⟩
    rcases hs.eq_bot_or_eq_top_of_normal M hM with hbot | htop
    · left
      rw [eq_bot_iff]; intro n hn
      have : equivA1Alt9 n ∈ M := ⟨n, hn, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact equivA1Alt9.injective (this.trans equivA1Alt9.map_one.symm)
    · right
      rw [eq_top_iff]; intro g _
      have : equivA1Alt9 g ∈ M := by rw [htop]; exact Subgroup.mem_top _
      obtain ⟨n, hn, heq⟩ := this
      exact equivA1Alt9.injective heq ▸ hn

-- 4. Parabolic Subgroups P1, P12 and Intersections Lsub, Ksub
def P1 : Subgroup ↥G where
  carrier := { g | g.1.1.val.eval u0 = u0 }
  one_mem' := Mat8.eval_id u0
  mul_mem' := fun {g h} hg hh => by
    change (g.1.1.val.mul h.1.1.val).eval u0 = u0
    rw [Mat8.eval_mul, hh, hg]
  inv_mem' := fun {g} hg => by
    change g.1.1⁻¹.val.eval u0 = u0
    have := congrArg g.1.1⁻¹.val.eval hg
    rw [Mat8.units_eval_inv] at this
    exact this.symm

def P12 : Subgroup ↥G where
  carrier := { g | g.1.1.val.eval u0 = u0 ∧ g.1.1.val.eval u1 = u1 }
  one_mem' := ⟨Mat8.eval_id u0, Mat8.eval_id u1⟩
  mul_mem' := fun {g h} ⟨hg0, hg1⟩ ⟨hh0, hh1⟩ =>
    ⟨by change (g.1.1.val.mul h.1.1.val).eval u0 = u0; rw [Mat8.eval_mul, hh0, hg0],
     by change (g.1.1.val.mul h.1.1.val).eval u1 = u1; rw [Mat8.eval_mul, hh1, hg1]⟩
  inv_mem' := fun {g} ⟨hg0, hg1⟩ =>
    ⟨by change g.1.1⁻¹.val.eval u0 = u0; have := congrArg g.1.1⁻¹.val.eval hg0; rw [Mat8.units_eval_inv] at this; exact this.symm,
     by change g.1.1⁻¹.val.eval u1 = u1; have := congrArg g.1.1⁻¹.val.eval hg1; rw [Mat8.units_eval_inv] at this; exact this.symm⟩

def Lsub : Subgroup ↥G := A1 ⊓ P1
def Ksub : Subgroup ↥G := A1 ⊓ P12

theorem card_Lsub : Nat.card ↥Lsub = 20160 := by
  let S : Subgroup ↥A1 := Lsub.subgroupOf A1
  have hS : ∀ g : ↥A1, g ∈ S ↔ phiA1 g 0 = 0 := by
    intro g
    change (g.1 ∈ A1 ∧ g.1.1.1.val.eval u0 = u0) ↔ phiA1 g 0 = 0
    simp only [g.2, true_and]
    have hu0 : u0 = c0Vec 0 := rfl
    rw [hu0, ← phiA1_spec]
    exact c0Vec_injective.eq_iff
  have htrans : ∀ x : Fin 9, ∃ g : ↥A1, phiA1 g 0 = x := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨1, by simp⟩
    · by_cases hx1 : x = 1
      · subst hx1
        let σ : Equiv.Perm (Fin 9) := Equiv.swap 0 1 * Equiv.swap 1 2
        have hσ : σ ∈ alternatingGroup (Fin 9) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
        have hσ0 : σ 0 = 1 := by decide
        exact ⟨equivA1Alt9.symm ⟨σ, hσ⟩, by rw [phiA1_equiv_symm]; exact hσ0⟩
      · let σ : Equiv.Perm (Fin 9) := Equiv.swap 1 x * Equiv.swap 0 1
        have hσ : σ ∈ alternatingGroup (Fin 9) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul,
              Equiv.Perm.sign_swap (Ne.symm hx1), Equiv.Perm.sign_swap (by decide : (0 : Fin 9) ≠ 1)]
          decide
        refine ⟨equivA1Alt9.symm ⟨σ, hσ⟩, ?_⟩
        rw [phiA1_equiv_symm]
        have h01 : (Equiv.swap (0 : Fin 9) 1) 0 = 1 := by decide
        change (Equiv.swap 1 x) ((Equiv.swap (0 : Fin 9) 1) 0) = x
        rw [h01, Equiv.swap_apply_left]
  have hcard := (orbit_stab_card (fun g x => phiA1 g x) (fun x => by simp)
    (fun g h x => by simp) 0 S hS htrans).2
  rw [card_A1, Fintype.card_fin] at hcard
  have heq : Nat.card ↥S = Nat.card ↥Lsub :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : Lsub ≤ A1)).toEquiv
  omega

theorem card_Ksub : Nat.card ↥Ksub = 2520 := by
  let X8 := { i : Fin 9 // i ≠ 0 }
  let actL : ↥Lsub → X8 → X8 := fun g x =>
    ⟨phiA1 ⟨g.1, g.2.1⟩ x.1, by
      intro h0
      have hg0 : phiA1 ⟨g.1, g.2.1⟩ 0 = 0 := c0Vec_injective (by
        rw [phiA1_spec]; exact g.2.2)
      exact x.2 ((phiA1 ⟨g.1, g.2.1⟩).injective (h0.trans hg0.symm))⟩
  let S : Subgroup ↥Lsub := Ksub.subgroupOf Lsub
  have hS : ∀ g : ↥Lsub, g ∈ S ↔ actL g ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
    intro g
    constructor
    · intro hg
      apply Subtype.ext
      apply c0Vec_injective
      change c0Vec (phiA1 ⟨g.1, g.2.1⟩ 1) = u1
      rw [phiA1_spec]
      exact hg.2.2
    · intro hg
      refine ⟨g.2.1, g.2.2, ?_⟩
      have h1 : phiA1 ⟨g.1, g.2.1⟩ 1 = 1 := congrArg Subtype.val hg
      exact (phiA1_spec ⟨g.1, g.2.1⟩ 1).symm.trans (congrArg c0Vec h1)
  have htrans : ∀ x : X8, ∃ g : ↥Lsub, actL g ⟨1, by decide⟩ = x := by
    rintro ⟨x, hx0⟩
    by_cases hx1 : x = 1
    · subst hx1; exact ⟨1, Subtype.ext (by change phiA1 1 1 = 1; simp)⟩
    · by_cases hx2 : x = 2
      · subst hx2
        let σ : Equiv.Perm (Fin 9) := Equiv.swap 1 2 * Equiv.swap 2 3
        have hσ : σ ∈ alternatingGroup (Fin 9) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
        have hσ0 : σ 0 = 0 := by decide
        have hσ1 : σ 1 = 2 := by decide
        let a := equivA1Alt9.symm ⟨σ, hσ⟩
        have ha0 : a.1 ∈ P1 := by
          change a.1.1.1.val.eval (c0Vec 0) = c0Vec 0
          rw [← phiA1_spec, phiA1_equiv_symm, hσ0]
        refine ⟨⟨a.1, a.2, ha0⟩, Subtype.ext ?_⟩
        change phiA1 a 1 = 2
        rw [phiA1_equiv_symm]; exact hσ1
      · let σ : Equiv.Perm (Fin 9) := Equiv.swap 2 x * Equiv.swap 1 2
        have hσ : σ ∈ alternatingGroup (Fin 9) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul,
              Equiv.Perm.sign_swap (Ne.symm hx2), Equiv.Perm.sign_swap (by decide : (1 : Fin 9) ≠ 2)]
          decide
        let a := equivA1Alt9.symm ⟨σ, hσ⟩
        have ha0 : a.1 ∈ P1 := by
          change a.1.1.1.val.eval (c0Vec 0) = c0Vec 0
          rw [← phiA1_spec, phiA1_equiv_symm]
          have hσ0 : σ 0 = (Equiv.swap 2 x) ((Equiv.swap (1 : Fin 9) 2) 0) := rfl
          have h12_0 : (Equiv.swap (1 : Fin 9) 2) 0 = 0 := by decide
          rw [show (⟨σ, hσ⟩ : ↥(alternatingGroup (Fin 9))).1 0 = σ 0 from rfl, hσ0, h12_0,
              Equiv.swap_apply_of_ne_of_ne (by decide) hx0.symm]
        refine ⟨⟨a.1, a.2, ha0⟩, Subtype.ext ?_⟩
        change phiA1 a 1 = x
        rw [phiA1_equiv_symm]
        have hσ1 : σ 1 = (Equiv.swap 2 x) ((Equiv.swap (1 : Fin 9) 2) 1) := rfl
        have h12_1 : (Equiv.swap (1 : Fin 9) 2) 1 = 2 := by decide
        rw [show (⟨σ, hσ⟩ : ↥(alternatingGroup (Fin 9))).1 1 = σ 1 from rfl, hσ1, h12_1,
            Equiv.swap_apply_left]
  have hmulL : ∀ (g h : ↥Lsub) (x : X8), actL (g * h) x = actL g (actL h x) := by
    intro g h x
    apply Subtype.ext
    have hm : (⟨(g * h).1, (g * h).2.1⟩ : ↥A1) = ⟨g.1, g.2.1⟩ * ⟨h.1, h.2.1⟩ := rfl
    change phiA1 ⟨(g * h).1, (g * h).2.1⟩ x.1 = phiA1 ⟨g.1, g.2.1⟩ (phiA1 ⟨h.1, h.2.1⟩ x.1)
    rw [hm, map_mul]; rfl
  have hcard := (orbit_stab_card actL
    (fun x => Subtype.ext (by change phiA1 1 x.1 = x.1; simp))
    hmulL ⟨1, by decide⟩ S hS htrans).2
  have hcX : Fintype.card X8 = 8 := by decide
  have hk_le : Ksub ≤ Lsub := inf_le_inf_left A1 (fun g hg => hg.1)
  have heq : Nat.card ↥S = Nat.card ↥Ksub :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk_le).toEquiv
  rw [card_Lsub, hcX] at hcard
  omega

-- 5. Action of P12 on the 8 7-cliques in S28 (`card_P12 = 20160`)
def isS28 (x : Oct) : Bool := (!x.q) && Oct.b u0 x && Oct.b u1 x
def s28List : List Oct := allOct.filter isS28

def bucketS28 (x : Oct) : Fin 7 :=
  ⟨((cond x.b5 1 0) + (cond x.b6 2 0) + (cond x.b7 4 0)) - 1, by
    cases x.b5 <;> cases x.b6 <;> cases x.b7 <;> decide⟩

def clq8Vec : Fin 8 → List Oct
  | 0 => [39, 79, 123, 159, 179, 215, 235].map Oct.ofNat
  | 1 => [39, 95, 107, 151, 187, 207, 243].map Oct.ofNat
  | 2 => [47, 75, 119, 159, 187, 211, 231].map Oct.ofNat
  | 3 => [47, 91, 103, 151, 179, 203, 255].map Oct.ofNat
  | 4 => [55, 79, 107, 155, 167, 211, 255].map Oct.ofNat
  | 5 => [55, 95, 123, 147, 175, 203, 231].map Oct.ofNat
  | 6 => [63, 75, 103, 155, 175, 215, 243].map Oct.ofNat
  | 7 => [63, 91, 119, 147, 167, 207, 235].map Oct.ofNat

private lemma clq8_vec_ok (i : Fin 8) :
    (clq8Vec i).length = 7 ∧ (clq8Vec i).Nodup ∧
    (∀ x ∈ clq8Vec i, isS28 x = true) ∧
    (∀ x ∈ clq8Vec i, ∀ y ∈ clq8Vec i, x ≠ y → Oct.b x y = true) := by
  revert i; decide +kernel

private lemma clq8_uniq (i j : Fin 8) (h : ∀ x : Oct, x ∈ clq8Vec i ↔ x ∈ clq8Vec j) : i = j := by
  have hne : ∀ a b : Fin 8, a ≠ b → ∃ x ∈ clq8Vec a, x ∉ clq8Vec b := by decide +kernel
  by_contra hij
  obtain ⟨x, hxa, hxb⟩ := hne i j hij
  exact hxb ((h x).mp hxa)

private lemma s28_bucket_indep :
    ∀ x ∈ s28List, ∀ y ∈ s28List, bucketS28 x = bucketS28 y → Oct.b x y = false := by
  have hb : s28List.all (fun x => s28List.all (fun y =>
      !(bucketS28 x == bucketS28 y) || !(Oct.b x y))) = true := by decide +kernel
  intro x hx y hy heq
  have hxy := List.all_eq_true.mp (List.all_eq_true.mp hb x hx) y hy
  simpa [heq] using hxy

private lemma s28_triple_pins_clq8 :
    s28List.all (fun x1 =>
      !(bucketS28 x1 == ⟨0, by decide⟩) ||
      s28List.all (fun x2 =>
        !(bucketS28 x2 == ⟨1, by decide⟩) || !(Oct.b x1 x2) ||
        s28List.all (fun x4 =>
          !(bucketS28 x4 == ⟨3, by decide⟩) || !(Oct.b x1 x4) || !(Oct.b x2 x4) ||
          (List.finRange 8).any (fun idx =>
            s28List.all (fun z =>
              !((z == x1) || (z == x2) || (z == x4) || (Oct.b x1 z && Oct.b x2 z && Oct.b x4 z)) ||
              decide (z ∈ clq8Vec idx)))))) = true := by
  decide +kernel

private lemma p12_image_is_clq8 (g : ↥P12) (idx : Fin 8) :
    ∃ idx' : Fin 8, ∀ z : Oct, z ∈ clq8Vec idx' ↔ ∃ w ∈ clq8Vec idx, g.1.1.1.val.eval w = z := by
  rcases clq8_vec_ok idx with ⟨hlen, hnodup, hs28, hadj⟩
  let m := g.1.1.1.val
  have hm_inj : Function.Injective m.eval := Mat8.units_eval_injective g.1.1.1
  have hm_q : IsQIsom m := g.1.2.1
  let L := (clq8Vec idx).map m.eval
  have hL_nodup : L.Nodup := hnodup.map hm_inj
  have hL_len : L.length = 7 := by simp [L, hlen]
  have hL_s28 : ∀ z ∈ L, z ∈ s28List := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    have hws := hs28 w hw
    simp only [isS28, Bool.and_eq_true, Bool.not_eq_true'] at hws
    rw [s28List, List.mem_filter]
    refine ⟨mem_allOct _, ?_⟩
    simp only [isS28, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨by rw [hm_q, hws.1.1], ?_⟩, ?_⟩
    · have hb0 := hm_q.preserve_b u0 w; rw [g.2.1] at hb0; exact hb0.trans hws.1.2
    · have hb1 := hm_q.preserve_b u1 w; rw [g.2.2] at hb1; exact hb1.trans hws.2
  have hL_adj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Oct.b x y = true := by
    intro x hx y hy hxy
    obtain ⟨wx, hwx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨wy, hwy, rfl⟩ := List.mem_map.mp hy
    rw [hm_q.preserve_b]
    exact hadj wx hwx wy hwy (fun h => hxy (congrArg m.eval h))
  let S : Finset Oct := L.toFinset
  have hS_card : S.card = 7 := by rw [List.toFinset_card_of_nodup hL_nodup, hL_len]
  have hbuck_inj : Set.InjOn bucketS28 (S : Set Oct) := by
    intro x hx y hy hbeq
    by_contra hne
    have h1 := hL_adj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hne
    have h2 := s28_bucket_indep x (hL_s28 x (List.mem_toFinset.mp hx)) y (hL_s28 y (List.mem_toFinset.mp hy)) hbeq
    rw [h1] at h2; exact Bool.noConfusion h2
  have himg_card : (S.image bucketS28).card = 7 := by
    rw [Finset.card_image_of_injOn hbuck_inj, hS_card]
  have himg_univ : S.image bucketS28 = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [himg_card, Finset.card_fin])
  have hget : ∀ b : Fin 7, ∃ x ∈ L, bucketS28 x = b := by
    intro b
    have hb : b ∈ S.image bucketS28 := by rw [himg_univ]; exact Finset.mem_univ b
    obtain ⟨x, hx, hbx⟩ := Finset.mem_image.mp hb
    exact ⟨x, List.mem_toFinset.mp hx, hbx⟩
  obtain ⟨x1, hx1, hb1⟩ := hget ⟨0, by decide⟩
  obtain ⟨x2, hx2, hb2⟩ := hget ⟨1, by decide⟩
  obtain ⟨x4, hx4, hb4⟩ := hget ⟨3, by decide⟩
  have h12 : Oct.b x1 x2 = true := hL_adj x1 hx1 x2 hx2 (fun h => by rw [h, hb2] at hb1; exact absurd hb1 (by decide))
  have h14 : Oct.b x1 x4 = true := hL_adj x1 hx1 x4 hx4 (fun h => by rw [h, hb4] at hb1; exact absurd hb1 (by decide))
  have h24 : Oct.b x2 x4 = true := hL_adj x2 hx2 x4 hx4 (fun h => by rw [h, hb4] at hb2; exact absurd hb2 (by decide))
  have hp1 := List.all_eq_true.mp s28_triple_pins_clq8 x1 (hL_s28 x1 hx1)
  simp only [hb1, beq_self_eq_true, Bool.not_true, Bool.false_or] at hp1
  have hp2 := List.all_eq_true.mp hp1 x2 (hL_s28 x2 hx2)
  simp only [hb2, h12, beq_self_eq_true, Bool.not_true, Bool.false_or] at hp2
  have hp4 := List.all_eq_true.mp hp2 x4 (hL_s28 x4 hx4)
  simp only [hb4, h14, h24, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true] at hp4
  obtain ⟨idx', _, hidx'⟩ := hp4
  have hsub : S ⊆ (clq8Vec idx').toFinset := by
    intro z hz
    have hzl : z ∈ L := List.mem_toFinset.mp hz
    have hzs : z ∈ s28List := hL_s28 z hzl
    have hzb := List.all_eq_true.mp hidx' z hzs
    have hcond : ((z == x1) || (z == x2) || (z == x4) || (Oct.b x1 z && Oct.b x2 z && Oct.b x4 z)) = true := by
      by_cases hzx1 : z = x1
      · simp [hzx1]
      · by_cases hzx2 : z = x2
        · simp [hzx2]
        · by_cases hzx4 : z = x4
          · simp [hzx4]
          · simp [hL_adj x1 hx1 z hzl (Ne.symm hzx1), hL_adj x2 hx2 z hzl (Ne.symm hzx2),
                  hL_adj x4 hx4 z hzl (Ne.symm hzx4)]
    simp only [hcond, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hzb
    exact List.mem_toFinset.mpr hzb
  have hc_rhs : (clq8Vec idx').toFinset.card = 7 := by
    rw [List.toFinset_card_of_nodup (clq8_vec_ok idx').2.1, (clq8_vec_ok idx').1]
  have hset_eq : S = (clq8Vec idx').toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc_rhs, hS_card])
  refine ⟨idx', fun z => ?_⟩
  have hmem : z ∈ S ↔ z ∈ (clq8Vec idx').toFinset := by rw [hset_eq]
  simpa only [S, L, List.mem_toFinset, List.mem_map] using hmem.symm

noncomputable def actP12Clq8 (g : ↥P12) (idx : Fin 8) : Fin 8 :=
  Classical.choose (p12_image_is_clq8 g idx)

lemma actP12Clq8_spec (g : ↥P12) (idx : Fin 8) (z : Oct) :
    z ∈ clq8Vec (actP12Clq8 g idx) ↔ ∃ w ∈ clq8Vec idx, g.1.1.1.val.eval w = z :=
  Classical.choose_spec (p12_image_is_clq8 g idx) z

def p12Gen0 : ↥P12 :=
  ⟨mkSpinElem (Oct.ofNat 36) (Oct.ofNat 76) (by decide +kernel),
   by change (spinPairRaw (Oct.ofNat 36) (Oct.ofNat 76)).1.eval u0 = u0 ∧
             (spinPairRaw (Oct.ofNat 36) (Oct.ofNat 76)).1.eval u1 = u1; decide +kernel⟩

def p12Gen1 : ↥P12 :=
  ⟨mkSpinElem (Oct.ofNat 44) (Oct.ofNat 148) (by decide +kernel),
   by change (spinPairRaw (Oct.ofNat 44) (Oct.ofNat 148)).1.eval u0 = u0 ∧
             (spinPairRaw (Oct.ofNat 44) (Oct.ofNat 148)).1.eval u1 = u1; decide +kernel⟩

def p12TargetV : Fin 8 → Oct
  | 0 => Oct.ofNat 36
  | 1 => Oct.ofNat 44
  | 2 => Oct.ofNat 156
  | 3 => Oct.ofNat 176
  | 4 => Oct.ofNat 76
  | 5 => Oct.ofNat 120
  | 6 => Oct.ofNat 212
  | 7 => Oct.ofNat 232

private lemma p12Target_spin_ok (t : Fin 8) :
    checkSpinPair (Oct.ofNat 36) (p12TargetV t) = true := by
  revert t; decide +kernel

private lemma p12Target_mem_ok (t : Fin 8) :
    (spinPairRaw (Oct.ofNat 36) (p12TargetV t)).1.eval u0 = u0 ∧
    (spinPairRaw (Oct.ofNat 36) (p12TargetV t)).1.eval u1 = u1 := by
  revert t; decide +kernel

def p12HitElem (t : Fin 8) : ↥P12 :=
  ⟨mkSpinElem (Oct.ofNat 36) (p12TargetV t) (p12Target_spin_ok t), p12Target_mem_ok t⟩

private lemma p12_words_cover :
    (List.finRange 8).all (fun t =>
      (clq8Vec 0).all (fun w =>
        (clq8Vec t).any (· == (spinPairRaw (Oct.ofNat 36) (p12TargetV t)).1.eval w))) = true := by
  decide +kernel

theorem card_P12 : Nat.card ↥P12 = 20160 := by
  have h1 : ∀ idx, actP12Clq8 1 idx = idx := fun idx => clq8_uniq _ _ fun z => by
    rw [actP12Clq8_spec]
    change (∃ w ∈ clq8Vec idx, Mat8.id.eval w = z) ↔ z ∈ clq8Vec idx
    simp [Mat8.eval_id]
  have hmul : ∀ g h idx, actP12Clq8 (g * h) idx = actP12Clq8 g (actP12Clq8 h idx) :=
    fun g h idx => clq8_uniq _ _ fun z => by
      rw [actP12Clq8_spec, actP12Clq8_spec]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hm : (g * h).1.1.1.val.eval w = g.1.1.1.val.eval (h.1.1.1.val.eval w) :=
          Mat8.eval_mul _ _ w
        rw [hm]
        exact ⟨h.1.1.1.val.eval w, (actP12Clq8_spec h idx _).mpr ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨w, hw, rfl⟩ := (actP12Clq8_spec h idx y).mp hy
        exact ⟨w, hw, Mat8.eval_mul _ _ w⟩
  let S : Subgroup ↥P12 := Ksub.subgroupOf P12
  have hc0_all : allOct.all (fun x =>
      decide (x ∈ c0List) == decide (x = u0 ∨ x = u1 ∨ x ∈ clq8Vec 0)) = true := by decide +kernel
  have hc0_split : ∀ x : Oct, x ∈ c0List ↔ x = u0 ∨ x = u1 ∨ x ∈ clq8Vec 0 := fun x => by
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hc0_all x (mem_allOct x))
    exact decide_eq_decide.mp hx
  have hnot0 : u0 ∉ clq8Vec 0 := by decide
  have hnot1 : u1 ∉ clq8Vec 0 := by decide
  have hS : ∀ g : ↥P12, g ∈ S ↔ actP12Clq8 g 0 = 0 := by
    intro g
    change (g.1 ∈ A1 ∧ g.1 ∈ P12) ↔ actP12Clq8 g 0 = 0
    simp only [g.2, and_true]
    constructor
    · intro hgA1
      apply clq8_uniq; intro z; rw [actP12Clq8_spec]
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_c0 : w ∈ c0List := (hc0_split w).mpr (Or.inr (Or.inr hw))
        have hg_c0 : g.1.1.1.val.eval w ∈ c0List := (hgA1 w).mp hw_c0
        rcases (hc0_split (g.1.1.1.val.eval w)).mp hg_c0 with h0 | h1 | hclq
        · rw [← g.2.1] at h0
          have hw_eq := Mat8.units_eval_injective g.1.1.1 h0
          rw [hw_eq] at hw; exact absurd hw hnot0
        · rw [← g.2.2] at h1
          have hw_eq := Mat8.units_eval_injective g.1.1.1 h1
          rw [hw_eq] at hw; exact absurd hw hnot1
        · exact hclq
      · intro hz
        have hz_c0 : z ∈ c0List := (hc0_split z).mpr (Or.inr (Or.inr hz))
        let w := g.1.1.1⁻¹.val.eval z
        have hw_eval : g.1.1.1.val.eval w = z := Mat8.units_eval_inv' g.1.1.1 z
        have hw_c0 : w ∈ c0List := (hgA1 w).mpr (hw_eval.symm ▸ hz_c0)
        rcases (hc0_split w).mp hw_c0 with hw0 | hw1 | hclq
        · rw [hw0, g.2.1] at hw_eval
          rw [← hw_eval] at hz; exact absurd hz hnot0
        · rw [hw1, g.2.2] at hw_eval
          rw [← hw_eval] at hz; exact absurd hz hnot1
        · exact ⟨w, hclq, hw_eval⟩
    · intro h0 x
      have hx0 : ∀ z, z ∈ clq8Vec 0 ↔ ∃ w ∈ clq8Vec 0, g.1.1.1.val.eval w = z := by
        intro z; simpa [h0] using actP12Clq8_spec g 0 z
      rw [hc0_split x, hc0_split (g.1.1.1.val.eval x)]
      constructor
      · rintro (rfl | rfl | hx)
        · exact Or.inl g.2.1
        · exact Or.inr (Or.inl g.2.2)
        · exact Or.inr (Or.inr ((hx0 _).mpr ⟨x, hx, rfl⟩))
      · rintro (h_u0 | h_u1 | hx)
        · rw [← g.2.1] at h_u0
          exact Or.inl (Mat8.units_eval_injective g.1.1.1 h_u0)
        · rw [← g.2.2] at h_u1
          exact Or.inr (Or.inl (Mat8.units_eval_injective g.1.1.1 h_u1))
        · obtain ⟨w, hw, hweq⟩ := (hx0 _).mp hx
          exact Or.inr (Or.inr ((Mat8.units_eval_injective g.1.1.1 hweq) ▸ hw))
  have htrans : ∀ t : Fin 8, ∃ g : ↥P12, actP12Clq8 g 0 = t := by
    intro t
    have ht := List.all_eq_true.mp p12_words_cover t (List.mem_finRange t)
    refine ⟨p12HitElem t, ?_⟩
    apply clq8_uniq; intro z; rw [actP12Clq8_spec]
    have hval : (p12HitElem t).1.1.1.val = (spinPairRaw (Oct.ofNat 36) (p12TargetV t)).1 := rfl
    let Limg := (clq8Vec 0).map (p12HitElem t).1.1.1.val.eval
    have hsub : Limg.toFinset ⊆ (clq8Vec t).toFinset := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      rw [hval]
      have hw_any := List.all_eq_true.mp ht w hw
      rw [List.any_eq_true] at hw_any
      obtain ⟨u, hu, hu_eq⟩ := hw_any
      rw [← beq_iff_eq.mp hu_eq]
      exact List.mem_toFinset.mpr hu
    have hc1 : Limg.toFinset.card = 7 := by
      rw [List.toFinset_card_of_nodup ((clq8_vec_ok 0).2.1.map (Mat8.units_eval_injective _)),
          List.length_map, (clq8_vec_ok 0).1]
    have hc2 : (clq8Vec t).toFinset.card = 7 := by
      rw [List.toFinset_card_of_nodup (clq8_vec_ok t).2.1, (clq8_vec_ok t).1]
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [hc1, hc2])
    have hmem : z ∈ Limg.toFinset ↔ z ∈ (clq8Vec t).toFinset := by rw [heq_set]
    simpa only [Limg, List.mem_toFinset, List.mem_map] using hmem
  have hcard := (orbit_stab_card actP12Clq8 h1 hmul 0 S hS htrans).2
  have heq : Nat.card ↥S = Nat.card ↥Ksub :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : Ksub ≤ P12)).toEquiv
  rw [heq, card_Ksub, Fintype.card_fin] at hcard
  exact hcard

-- 6. Orb64, Unorm (`card_Unorm = 64`), `card_P1 = 1290240`, `P1 = Unorm * Lsub`, and `card_G = 174182400`
def isOrb64 (x : Oct) : Bool := (!x.q) && Oct.b u0 x
def Orb64 := { x : Oct // isOrb64 x = true }

instance : Fintype Orb64 := Subtype.fintype (fun x => isOrb64 x = true)

lemma card_Orb64 : Fintype.card Orb64 = 64 := by
  have h1 : (Finset.univ.filter (fun x : Oct => isOrb64 x = true)).card = Fintype.card Orb64 :=
    (Fintype.card_subtype _).symm
  have h2 : (allOct.filter isOrb64).length = 64 := by decide +kernel
  have hnodup : allOct.Nodup := by decide +kernel
  have heq : Finset.univ.filter (fun x : Oct => isOrb64 x = true) = (allOct.filter isOrb64).toFinset := by
    ext x; simp [mem_allOct x]
  rw [← h1, heq, List.toFinset_card_of_nodup (hnodup.filter _), h2]

def Unorm : Subgroup ↥G where
  carrier := { g | g ∈ P1 ∧ ∀ x : Oct, Oct.b u0 x = false →
    g.1.1.val.eval x = x ∨ g.1.1.val.eval x = x.xor u0 }
  one_mem' := ⟨P1.one_mem, fun x _ => Or.inl (Mat8.eval_id x)⟩
  mul_mem' := fun {g h} ⟨hg1, hgu⟩ ⟨hh1, hhu⟩ => ⟨P1.mul_mem hg1 hh1, fun x hx => by
    simp only [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, Mat8.mul_val, Mat8.eval_mul]
    rcases hhu x hx with heq | heq
    · rw [heq]; exact hgu x hx
    · rw [heq, Mat8.eval_xor, hg1]
      rcases hgu x hx with hg_eq | hg_eq
      · rw [hg_eq]; exact Or.inr rfl
      · rw [hg_eq, Oct.xor_assoc, Oct.xor_self, Oct.xor_zero]; exact Or.inl rfl⟩
  inv_mem' := fun {g} ⟨hg1, hgu⟩ => ⟨P1.inv_mem hg1, fun x hx => by
    simp only [Subgroup.coe_inv, Prod.fst_inv]
    let y := g.1.1⁻¹.val.eval x
    have hy_eval : g.1.1.val.eval y = x := Mat8.units_eval_inv' g.1.1 x
    have hy_b : Oct.b u0 y = false := by
      have hb := g.2.1.preserve_b u0 y
      rw [hg1, hy_eval] at hb
      exact hb.symm.trans hx
    rcases hgu y hy_b with h1 | h2
    · exact Or.inl (h1.symm.trans hy_eval)
    · have := congrArg (·.xor u0) (h2.symm.trans hy_eval)
      rw [Oct.xor_assoc, Oct.xor_self, Oct.xor_zero] at this
      exact Or.inr this⟩

def uBasisOct : Fin 6 → Oct
  | 0 => Oct.ofNat 36
  | 1 => Oct.ofNat 44
  | 2 => Oct.ofNat 52
  | 3 => Oct.ofNat 72
  | 4 => Oct.ofNat 76
  | 5 => Oct.ofNat 144

private lemma uBasis_spin_ok (i : Fin 6) :
    checkSpinPair (uBasisOct i) ((uBasisOct i).xor u0) = true := by
  revert i; decide +kernel

private lemma uBasis_p1_ok (i : Fin 6) :
    (spinPairRaw (uBasisOct i) ((uBasisOct i).xor u0)).1.eval u0 = u0 := by
  revert i; decide +kernel

private lemma uBasis_act_ok (i : Fin 6) :
    allOct.all (fun x =>
      let m := (spinPairRaw (uBasisOct i) ((uBasisOct i).xor u0)).1
      (Oct.b u0 x) || (m.eval x == x) || (m.eval x == x.xor u0)) = true := by
  revert i; decide +kernel

def uBasisVec (i : Fin 6) : ↥Unorm :=
  ⟨mkSpinElem (uBasisOct i) ((uBasisOct i).xor u0) (uBasis_spin_ok i),
   ⟨uBasis_p1_ok i, fun x hx => by
     have hxx := List.all_eq_true.mp (uBasis_act_ok i) x (mem_allOct x)
     simp only [hx, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hxx
     exact hxx⟩⟩

def uWordMat (mask : Fin 64) : Mat8 :=
  (((((cond (mask.1.testBit 0) (spinPairRaw (uBasisOct 0) ((uBasisOct 0).xor u0)).1 Mat8.id).mul
      (cond (mask.1.testBit 1) (spinPairRaw (uBasisOct 1) ((uBasisOct 1).xor u0)).1 Mat8.id)).mul
     (cond (mask.1.testBit 2) (spinPairRaw (uBasisOct 2) ((uBasisOct 2).xor u0)).1 Mat8.id)).mul
    (cond (mask.1.testBit 3) (spinPairRaw (uBasisOct 3) ((uBasisOct 3).xor u0)).1 Mat8.id)).mul
   (cond (mask.1.testBit 4) (spinPairRaw (uBasisOct 4) ((uBasisOct 4).xor u0)).1 Mat8.id)).mul
  (cond (mask.1.testBit 5) (spinPairRaw (uBasisOct 5) ((uBasisOct 5).xor u0)).1 Mat8.id)

def uWord (mask : Fin 64) : ↥Unorm :=
  (cond (mask.1.testBit 0) (uBasisVec 0) 1) *
  (cond (mask.1.testBit 1) (uBasisVec 1) 1) *
  (cond (mask.1.testBit 2) (uBasisVec 2) 1) *
  (cond (mask.1.testBit 3) (uBasisVec 3) 1) *
  (cond (mask.1.testBit 4) (uBasisVec 4) 1) *
  (cond (mask.1.testBit 5) (uBasisVec 5) 1)

lemma uWord_val (mask : Fin 64) : (uWord mask).1.1.1.val = uWordMat mask := by
  have hc : ∀ (b : Bool) (i : Fin 6),
      (cond b (uBasisVec i) 1).1.1.1.val =
        cond b (spinPairRaw (uBasisOct i) ((uBasisOct i).xor u0)).1 Mat8.id := by
    intro b i; cases b <;> rfl
  simp only [uWord, uWordMat, Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, Mat8.mul_val, hc]

lemma unorm_trans_orb64 : ∀ x : Orb64, ∃ u : ↥Unorm, u.1.1.1.val.eval u1 = x.1 := by
  have hall : (allOct.filter isOrb64).all (fun x =>
      (List.finRange 64).any (fun mask => (uWordMat mask).eval u1 == x)) = true := by
    decide +kernel
  rintro ⟨x, hx⟩
  have hmem : x ∈ allOct.filter isOrb64 := List.mem_filter.mpr ⟨mem_allOct x, hx⟩
  have hx_any := List.all_eq_true.mp hall x hmem
  rw [List.any_eq_true] at hx_any
  obtain ⟨mask, _, hmask⟩ := hx_any
  exact ⟨uWord mask, by rw [uWord_val]; exact beq_iff_eq.mp hmask⟩

def actP1Orb64 (g : ↥P1) (x : Orb64) : Orb64 :=
  ⟨g.1.1.1.val.eval x.1, by
    have hx := x.2
    simp only [isOrb64, Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
    refine ⟨by rw [g.1.2.1, hx.1], ?_⟩
    have hb := g.1.2.1.preserve_b u0 x.1
    rw [g.2] at hb
    exact hb.trans hx.2⟩

theorem card_P1 : Nat.card ↥P1 = 1290240 := by
  let S : Subgroup ↥P1 := P12.subgroupOf P1
  have hu1_orb : isOrb64 u1 = true := by decide
  have hS : ∀ g : ↥P1, g ∈ S ↔ actP1Orb64 g ⟨u1, hu1_orb⟩ = ⟨u1, hu1_orb⟩ := fun g =>
    ⟨fun hg => Subtype.ext hg.2, fun hg => ⟨g.2, congrArg Subtype.val hg⟩⟩
  have htrans : ∀ x : Orb64, ∃ g : ↥P1, actP1Orb64 g ⟨u1, hu1_orb⟩ = x := by
    intro x
    obtain ⟨u, hu⟩ := unorm_trans_orb64 x
    exact ⟨⟨u.1, u.2.1⟩, Subtype.ext hu⟩
  have hcard := (orbit_stab_card actP1Orb64
    (fun x => Subtype.ext (Mat8.eval_id x.1))
    (fun g h x => Subtype.ext (Mat8.eval_mul _ _ x.1))
    ⟨u1, hu1_orb⟩ S hS htrans).2
  have heq : Nat.card ↥S = Nat.card ↥P12 :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (fun g hg => hg.1 : P12 ≤ P1)).toEquiv
  rw [heq, card_P12, card_Orb64] at hcard
  exact hcard

theorem unorm_inf_p12_eq_bot : Unorm ⊓ P12 = ⊥ := by
  rw [eq_bot_iff]
  intro g ⟨⟨hg1, hgu⟩, _, hg2⟩
  have hb_all : ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → Oct.b u0 (u1.xor (c0Vec i)) = false := by decide
  have hq_all : ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → ((c0Vec i).xor u0).q ≠ (c0Vec i).q := by decide
  have hfix : ∀ i : Fin 9, g.1.1.val.eval (c0Vec i) = c0Vec i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; exact hg1
    · by_cases hi1 : i = 1
      · subst hi1; exact hg2
      · rcases hgu (u1.xor (c0Vec i)) (hb_all i hi0 hi1) with h_eq | h_eq
        · rw [Mat8.eval_xor, hg2] at h_eq
          have := congrArg (u1.xor ·) h_eq
          simpa [← Oct.xor_assoc, Oct.xor_self, Oct.zero_xor] using this
        · exfalso
          rw [Mat8.eval_xor, hg2] at h_eq
          have hzi : g.1.1.val.eval (c0Vec i) = (c0Vec i).xor u0 := by
            have := congrArg (u1.xor ·) h_eq
            simpa [← Oct.xor_assoc, Oct.xor_self, Oct.zero_xor] using this
          have hq1 : (g.1.1.val.eval (c0Vec i)).q = (c0Vec i).q := g.2.1 (c0Vec i)
          rw [hzi] at hq1
          exact hq_all i hi0 hi1 hq1
  have hgA1 : g ∈ A1 := by
    intro x
    rw [mem_c0List_iff, mem_c0List_iff]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (hfix i).symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Mat8.units_eval_injective g.1.1 ((hfix i).trans hi)⟩
  have hphi1 : phiA1 ⟨g, hgA1⟩ = 1 := Equiv.ext fun i => c0Vec_injective (by
    rw [phiA1_spec, hfix]; rfl)
  exact congrArg Subtype.val (phiA1_injective (hphi1.trans phiA1.map_one.symm))

theorem card_Unorm : Nat.card ↥Unorm = 64 := by
  let S : Subgroup ↥Unorm := P12.subgroupOf Unorm
  have hu1_orb : isOrb64 u1 = true := by decide
  let actU : ↥Unorm → Orb64 → Orb64 := fun u x => actP1Orb64 ⟨u.1, u.2.1⟩ x
  have hS : ∀ u : ↥Unorm, u ∈ S ↔ actU u ⟨u1, hu1_orb⟩ = ⟨u1, hu1_orb⟩ := fun u =>
    ⟨fun hu => Subtype.ext hu.2, fun hu => ⟨u.2.1, congrArg Subtype.val hu⟩⟩
  have htrans : ∀ x : Orb64, ∃ u : ↥Unorm, actU u ⟨u1, hu1_orb⟩ = x := fun x => by
    obtain ⟨u, hu⟩ := unorm_trans_orb64 x
    exact ⟨u, Subtype.ext hu⟩
  have hcard := (orbit_stab_card actU
    (fun x => Subtype.ext (Mat8.eval_id x.1))
    (fun g h x => Subtype.ext (Mat8.eval_mul _ _ x.1))
    ⟨u1, hu1_orb⟩ S hS htrans).2
  have hS_bot : S = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    have hmem : u.1 ∈ Unorm ⊓ P12 := ⟨u.2, hu⟩
    rw [unorm_inf_p12_eq_bot] at hmem
    exact Subtype.ext hmem
  rw [hS_bot, Subgroup.card_bot, one_mul, card_Orb64] at hcard
  exact hcard

theorem unorm_eq_uWord_range : ∀ u : ↥Unorm, ∃ mask : Fin 64, uWord mask = u := by
  have hinj : Function.Injective uWord := by
    have h64 : ∀ m1 m2 : Fin 64, uWordMat m1 = uWordMat m2 → m1 = m2 := by
      decide +kernel
    intro m1 m2 heq
    have hm := congrArg (fun u : ↥Unorm => u.1.1.1.val) heq
    rw [uWord_val m1, uWord_val m2] at hm
    exact h64 m1 m2 hm
  let _ : Fintype ↥Unorm := Fintype.ofFinite ↥Unorm
  have hcard : Fintype.card (Fin 64) = Fintype.card ↥Unorm := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, card_Unorm]
  exact ((Fintype.bijective_iff_injective_and_card uWord).mpr ⟨hinj, hcard⟩).2

theorem unorm_inf_lsub_eq_bot : Unorm ⊓ Lsub = ⊥ := by
  rw [eq_bot_iff]
  intro g ⟨hgU, hgA1, hgP1⟩
  suffices g ∈ P12 by
    have : g ∈ Unorm ⊓ P12 := ⟨hgU, this⟩
    rwa [unorm_inf_p12_eq_bot] at this
  refine ⟨hgP1, ?_⟩
  generalize hk_def : phiA1 ⟨g, hgA1⟩ 1 = k
  have hk_spec : g.1.1.val.eval u1 = c0Vec k := by
    rw [← hk_def]; exact (phiA1_spec ⟨g, hgA1⟩ 1).symm
  have hk_ne0 : k ≠ 0 := by
    intro hk0; rw [hk0] at hk_spec
    have := Mat8.units_eval_injective g.1.1 (hk_spec.trans hgP1.symm)
    exact absurd this (by decide)
  by_cases hk1 : k = 1
  · rw [hk1] at hk_spec; exact hk_spec
  · exfalso
    let j : Fin 9 := if k = 2 then 3 else 2
    have hj_all : ∀ k' : Fin 9, (if k' = 2 then (3 : Fin 9) else 2) ≠ 0 := by decide
    have hb_all : ∀ k' : Fin 9, Oct.b u0 (u1.xor (c0Vec (if k' = 2 then 3 else 2))) = false := by decide
    have hj_ne0 : j ≠ 0 := hj_all k
    have hb : Oct.b u0 (u1.xor (c0Vec j)) = false := hb_all k
    generalize hm_def : phiA1 ⟨g, hgA1⟩ j = m
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      have hgm : g.1.1.val.eval (c0Vec j) = u0 := by
        rw [← phiA1_spec ⟨g, hgA1⟩ j, hm_def, hm0]; rfl
      have := Mat8.units_eval_injective g.1.1 (hgm.trans hgP1.symm)
      exact hj_ne0 (c0Vec_injective this)
    have heval : g.1.1.val.eval (u1.xor (c0Vec j)) = (c0Vec k).xor (c0Vec m) := by
      rw [Mat8.eval_xor, hk_spec, ← phiA1_spec ⟨g, hgA1⟩ j, hm_def]
    have hdisj := hgU.2 (u1.xor (c0Vec j)) hb
    rw [heval] at hdisj
    have hno : ∀ (k' m' : Fin 9), k' ≠ 0 → k' ≠ 1 → m' ≠ 0 →
        let j' : Fin 9 := if k' = 2 then 3 else 2
        (c0Vec k').xor (c0Vec m') ≠ u1.xor (c0Vec j') ∧
        (c0Vec k').xor (c0Vec m') ≠ (u1.xor (c0Vec j')).xor u0 := by
      decide +kernel
    rcases hdisj with h1 | h2
    · exact (hno k m hk_ne0 hk1 hm_ne0).1 h1
    · exact (hno k m hk_ne0 hk1 hm_ne0).2 h2

theorem p1_eq_unorm_mul_lsub : ∀ p : ↥P1, ∃ u : ↥Unorm, ∃ l : ↥Lsub, p.1 = u.1 * l.1 := by
  let mulMap : ↥Unorm × ↥Lsub → ↥P1 := fun ⟨u, l⟩ => ⟨u.1 * l.1, P1.mul_mem u.2.1 l.2.2⟩
  have hinj : Function.Injective mulMap := by
    rintro ⟨u1, l1⟩ ⟨u2, l2⟩ heq
    have hm : u1.1 * l1.1 = u2.1 * l2.1 := congrArg Subtype.val heq
    have heq2 : u2.1⁻¹ * u1.1 = l2.1 * l1.1⁻¹ := by
      calc u2.1⁻¹ * u1.1 = u2.1⁻¹ * (u1.1 * l1.1) * l1.1⁻¹ := by simp [mul_assoc]
        _ = u2.1⁻¹ * (u2.1 * l2.1) * l1.1⁻¹ := by rw [hm]
        _ = l2.1 * l1.1⁻¹ := by simp [← mul_assoc]
    have hmem : u2.1⁻¹ * u1.1 ∈ Unorm ⊓ Lsub :=
      ⟨Unorm.mul_mem (Unorm.inv_mem u2.2) u1.2, heq2 ▸ Lsub.mul_mem l2.2 (Lsub.inv_mem l1.2)⟩
    rw [unorm_inf_lsub_eq_bot, Subgroup.mem_bot] at hmem
    have hu : u1 = u2 := Subtype.ext (inv_mul_eq_one.mp hmem).symm
    subst hu
    have hl : l1 = l2 := Subtype.ext (mul_left_cancel hm)
    subst hl; rfl
  let _ : Fintype ↥Unorm := Fintype.ofFinite ↥Unorm
  let _ : Fintype ↥Lsub := Fintype.ofFinite ↥Lsub
  let _ : Fintype ↥P1 := Fintype.ofFinite ↥P1
  have hcard : Fintype.card (↥Unorm × ↥Lsub) = Fintype.card ↥P1 := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, card_Unorm, card_Lsub, card_P1]
  have hsurj := ((Fintype.bijective_iff_injective_and_card mulMap).mpr ⟨hinj, hcard⟩).2
  intro p
  obtain ⟨⟨u, l⟩, hp⟩ := hsurj p
  exact ⟨u, l, (congrArg Subtype.val hp).symm⟩

-- 7. Iso135 and `card_G = 174182400`
def isIso135 (x : Oct) : Bool := (!(x == Oct.zero)) && (!x.q)
def Iso135 := { x : Oct // isIso135 x = true }

instance : Fintype Iso135 := Subtype.fintype (fun x => isIso135 x = true)

lemma card_Iso135 : Fintype.card Iso135 = 135 := by
  have h1 : (Finset.univ.filter (fun x : Oct => isIso135 x = true)).card = Fintype.card Iso135 :=
    (Fintype.card_subtype _).symm
  have h2 : (allOct.filter isIso135).length = 135 := by decide +kernel
  have hnodup : allOct.Nodup := by decide +kernel
  have heq : Finset.univ.filter (fun x : Oct => isIso135 x = true) = (allOct.filter isIso135).toFinset := by
    ext x; simp [mem_allOct x]
  rw [← h1, heq, List.toFinset_card_of_nodup (hnodup.filter _), h2]

def actGIso (g : ↥G) (x : Iso135) : Iso135 :=
  ⟨g.1.1.val.eval x.1, by
    have hx := x.2
    simp only [isIso135, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hx ⊢
    refine ⟨fun hz => hx.1 (Mat8.units_eval_injective g.1.1 (hz.trans (Mat8.eval_zero _).symm)), ?_⟩
    rw [g.2.1, hx.2]⟩

def g0Elem : ↥G := mkSpinElem (Oct.ofNat 3) (Oct.ofNat 7) (by decide +kernel)

def stepReach {α γ : Type} [BEq α] (act : γ → α → α) (gens : List γ) (seen : List α) : List α :=
  seen.foldl (fun acc x =>
    gens.foldl (fun acc2 g =>
      let y := act g x
      if acc2.any (· == y) then acc2 else y :: acc2) acc) seen

def iterReach {α γ : Type} [BEq α] (act : γ → α → α) (gens : List γ) : Nat → List α → List α
  | 0, seen => seen
  | fuel + 1, seen => iterReach act gens fuel (stepReach act gens seen)

theorem iterReach_closed {α γ : Type} [BEq α] (act : γ → α → α) (gens : List γ)
    (R : α → Prop) (hstep : ∀ g ∈ gens, ∀ x, R x → R (act g x)) :
    ∀ (fuel : Nat) (seen : List α), (∀ x ∈ seen, R x) → ∀ z ∈ iterReach act gens fuel seen, R z := by
  intro fuel
  induction fuel with
  | zero => intro seen hseen z hz; exact hseen z hz
  | succ fuel ih =>
    intro seen hseen
    apply ih
    have hinner : ∀ (x : α), R x → ∀ (gl : List γ) (acc : List α),
        (∀ g ∈ gl, g ∈ gens) → (∀ w ∈ acc, R w) →
        ∀ w ∈ gl.foldl (fun acc2 g => let y := act g x; if acc2.any (· == y) then acc2 else y :: acc2) acc, R w := by
      intro x hx gl
      induction gl with
      | nil => intro acc _ hacc w hw; exact hacc w hw
      | cons g gls ihg =>
        intro acc hgl hacc
        dsimp only [List.foldl_cons]
        split_ifs
        · exact ihg acc (fun g' hg' => hgl g' (List.mem_cons_of_mem _ hg')) hacc
        · apply ihg _ (fun g' hg' => hgl g' (List.mem_cons_of_mem _ hg'))
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hstep g (hgl g List.mem_cons_self) x hx
          · exact hacc w hw'
    have houter : ∀ (l acc : List α), (∀ x ∈ l, R x) → (∀ w ∈ acc, R w) →
        ∀ w ∈ l.foldl (fun acc x =>
          gens.foldl (fun acc2 g => let y := act g x; if acc2.any (· == y) then acc2 else y :: acc2) acc) acc, R w := by
      intro l
      induction l with
      | nil => intro acc _ hacc w hw; exact hacc w hw
      | cons x xs ihx =>
        intro acc hl hacc
        apply ihx _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        exact hinner x (hl x List.mem_cons_self) gens acc (fun _ h => h) hacc
    exact houter seen seen hseen hseen

def a1GenList : List ↥A1 :=
  [a1Gen 2 (by decide) (by decide),
   a1Gen 3 (by decide) (by decide),
   a1Gen 4 (by decide) (by decide),
   a1Gen 5 (by decide) (by decide),
   a1Gen 6 (by decide) (by decide),
   a1Gen 7 (by decide) (by decide),
   a1Gen 8 (by decide) (by decide)]

def a1Mats1 : List Mat8 :=
  [(spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 2))).1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 4))).1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 5))).1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 6))).1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 7))).1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 8))).1]

def gTransMats : List Mat8 :=
  (spinPairRaw (Oct.ofNat 3) (Oct.ofNat 7)).1 :: a1Mats1

set_option maxRecDepth 16384 in
private lemma g_trans_cover :
    (allOct.filter isIso135).all (fun x =>
      (iterReach Mat8.eval gTransMats 8 [u0]).any (· == x)) = true := by
  decide +kernel

theorem G_trans_iso135 : ∀ x : Iso135, ∃ g : ↥G, actGIso g ⟨u0, by decide⟩ = x := by
  let gs : List ↥G := g0Elem :: a1GenList.map Subtype.val
  let ms : List Mat8 := gs.map (fun g => g.1.1.val)
  have hms_eq : ms = gTransMats := rfl
  have hreach : ∀ z ∈ iterReach Mat8.eval ms 8 [u0], ∃ g : ↥G, g.1.1.val.eval u0 = z := by
    refine iterReach_closed Mat8.eval ms (fun z => ∃ g : ↥G, g.1.1.val.eval u0 = z) ?_ 8 [u0] ?_
    · intro m hm x ⟨g, hg⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨k * g, by simp [Mat8.eval_mul, hg]⟩
    · intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨1, Mat8.eval_id u0⟩
  rintro ⟨x, hx⟩
  have hmem : x ∈ allOct.filter isIso135 := List.mem_filter.mpr ⟨mem_allOct x, hx⟩
  have hxin_any := List.all_eq_true.mp g_trans_cover x hmem
  rw [List.any_eq_true] at hxin_any
  obtain ⟨z, hzin, hzx⟩ := hxin_any
  rw [beq_iff_eq.mp hzx] at hzin
  rw [← hms_eq] at hzin
  obtain ⟨g, hg⟩ := hreach x hzin
  exact ⟨g, Subtype.ext hg⟩

theorem card_G : Nat.card ↥G = 174182400 := by
  have hu0 : isIso135 u0 = true := by decide
  have hS : ∀ g : ↥G, g ∈ P1 ↔ actGIso g ⟨u0, hu0⟩ = ⟨u0, hu0⟩ := fun g =>
    ⟨fun hg => Subtype.ext hg, fun hg => congrArg Subtype.val hg⟩
  have hcard := (orbit_stab_card actGIso
    (fun x => Subtype.ext (Mat8.eval_id x.1))
    (fun g h x => Subtype.ext (Mat8.eval_mul _ _ x.1))
    ⟨u0, hu0⟩ P1 hS G_trans_iso135).2
  rw [card_P1, card_Iso135] at hcard
  exact hcard

end MO509580


namespace MO509580

open OMA.S_mo_509580

theorem mo509580_card_eq_189 (card : ℕ)
    (hcard : 181440 * 181440 = 174182400 * card) : card = 189 := by
  omega

theorem mo509580_card_ne_189_of_involution {H : Type*} [Group H] (t : H)
    (ht : t * t = 1) (hne : t ≠ 1) : Nat.card H ≠ 189 := by
  intro hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : orderOf t = 2 := orderOf_eq_prime (by simpa only [pow_two] using ht) hne
  have hdvd := orderOf_dvd_natCard t
  rw [h2, hc] at hdvd
  omega

theorem mo509580_five_dvd_card {X : Type*} [DecidableEq X] {f : X → X} {S : Finset X}
    (hf5 : ∀ x, f (f (f (f (f x)))) = x)
    (hinv : ∀ x ∈ S, f x ∈ S) (hnofix : ∀ x ∈ S, f x ≠ x) : 5 ∣ S.card := by
  classical
  let F : Function.End ↥S := fun x => ⟨f x.1, hinv x.1 x.2⟩
  have hF : F ^ (5 ^ 1) = 1 := by
    funext x
    apply Subtype.ext
    exact hf5 x.1
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : IsEmpty F.fixedPoints :=
    ⟨fun x => hnofix x.1.1 x.1.2 (congrArg Subtype.val x.property)⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) hF
  exact Nat.modEq_zero_iff_dvd.mp (by simpa using hmod)


-- 1. Subgroup Product & Normal Sup Helpers
theorem factorizes_card_eq {M N : Subgroup ↥G} (hf : Factorizes M N) :
    Nat.card ↥M * Nat.card ↥N = Nat.card ↥G * Nat.card ↥(M ⊓ N) := by
  have hex : ∀ g : ↥G, ∃ p : ↥M × ↥N, p.1.1 * p.2.1 = g := fun g => by
    obtain ⟨m, hm, n, hn, rfl⟩ := hf g
    exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), rfl⟩
  let sec : ↥G → ↥M × ↥N := fun g => Classical.choose (hex g)
  have hsec : ∀ g : ↥G, (sec g).1.1 * (sec g).2.1 = g :=
    fun g => Classical.choose_spec (hex g)
  let e : ↥M × ↥N ≃ ↥G × ↥(M ⊓ N) :=
    { toFun := fun ⟨m, n⟩ =>
        let g := m.1 * n.1
        (g, ⟨(sec g).1.1⁻¹ * m.1,
             M.mul_mem (M.inv_mem (sec g).1.2) m.2,
             by
               have h1 : (sec g).1.1⁻¹ * m.1 = (sec g).2.1 * n.1⁻¹ := by
                 calc (sec g).1.1⁻¹ * m.1
                     = (sec g).1.1⁻¹ * (m.1 * n.1) * n.1⁻¹ := by simp [mul_assoc]
                   _ = (sec g).1.1⁻¹ * ((sec g).1.1 * (sec g).2.1) * n.1⁻¹ := by rw [hsec g]
                   _ = (sec g).2.1 * n.1⁻¹ := by simp [← mul_assoc]
               rw [h1]
               exact N.mul_mem (sec g).2.2 (N.inv_mem n.2)⟩)
      invFun := fun ⟨g, k⟩ =>
        (⟨(sec g).1.1 * k.1, M.mul_mem (sec g).1.2 k.2.1⟩,
         ⟨k.1⁻¹ * (sec g).2.1, N.mul_mem (N.inv_mem k.2.2) (sec g).2.2⟩)
      left_inv := fun ⟨m, n⟩ => by
        let g := m.1 * n.1
        have hm : (sec g).1.1 * ((sec g).1.1⁻¹ * m.1) = m.1 := by simp [← mul_assoc]
        have hn : ((sec g).1.1⁻¹ * m.1)⁻¹ * (sec g).2.1 = n.1 := by
          calc ((sec g).1.1⁻¹ * m.1)⁻¹ * (sec g).2.1
              = m.1⁻¹ * ((sec g).1.1 * (sec g).2.1) := by simp [mul_inv_rev, mul_assoc]
            _ = m.1⁻¹ * (m.1 * n.1) := by rw [hsec g]
            _ = n.1 := by simp [← mul_assoc]
        exact Prod.ext (Subtype.ext hm) (Subtype.ext hn)
      right_inv := fun ⟨g, k⟩ => by
        have hg : ((sec g).1.1 * k.1) * (k.1⁻¹ * (sec g).2.1) = g := by
          calc ((sec g).1.1 * k.1) * (k.1⁻¹ * (sec g).2.1)
              = (sec g).1.1 * (k.1 * k.1⁻¹) * (sec g).2.1 := by simp [mul_assoc]
            _ = (sec g).1.1 * (sec g).2.1 := by simp
            _ = g := hsec g
        refine Prod.ext hg (Subtype.ext ?_)
        dsimp only
        rw [hg]
        simp [← mul_assoc] }
  have hc := Nat.card_congr e
  simpa only [Nat.card_prod] using hc

theorem normal_sup_eq_top_factorizes {N H : Subgroup ↥G} (hN : N.Normal) (hsup : N ⊔ H = ⊤) :
    Factorizes N H := by
  let NH : Subgroup ↥G :=
    { carrier := { g | ∃ n ∈ N, ∃ h ∈ H, g = n * h }
      one_mem' := ⟨1, N.one_mem, 1, H.one_mem, by simp⟩
      mul_mem' := fun {a b} ⟨n1, hn1, h1, hh1, ha⟩ ⟨n2, hn2, h2, hh2, hb⟩ =>
        ⟨n1 * (h1 * n2 * h1⁻¹), N.mul_mem hn1 (hN.conj_mem n2 hn2 h1),
         h1 * h2, H.mul_mem hh1 hh2, by rw [ha, hb]; group⟩
      inv_mem' := fun {a} ⟨n, hn, h, hh, ha⟩ =>
        ⟨h⁻¹ * n⁻¹ * h, hN.conj_mem' n⁻¹ (N.inv_mem hn) h,
         h⁻¹, H.inv_mem hh, by rw [ha]; group⟩ }
  have hN_le : N ≤ NH := fun n hn => ⟨n, hn, 1, H.one_mem, (mul_one n).symm⟩
  have hH_le : H ≤ NH := fun h hh => ⟨1, N.one_mem, h, hh, (one_mul h).symm⟩
  have htop : (⊤ : Subgroup ↥G) ≤ NH := hsup ▸ sup_le hN_le hH_le
  intro g
  exact htop (Subgroup.mem_top g)

-- 2. `IsCoatom P1`
def p1GenExtra1 : ↥P1 :=
  ⟨mkSpinElem (Oct.ofNat 37) (Oct.ofNat 92) (by decide +kernel),
   by change (spinPairRaw (Oct.ofNat 37) (Oct.ofNat 92)).1.eval u0 = u0; decide +kernel⟩

def p1GenExtra2 : ↥P1 :=
  ⟨mkSpinElem (Oct.ofNat 36) (Oct.ofNat 72) (by decide +kernel),
   by change (spinPairRaw (Oct.ofNat 36) (Oct.ofNat 72)).1.eval u0 = u0; decide +kernel⟩

def p1OrbMats : List Mat8 :=
  [(spinPairRaw (Oct.ofNat 36) (Oct.ofNat 76)).1,
   (spinPairRaw (Oct.ofNat 37) (Oct.ofNat 92)).1,
   (spinPairRaw (Oct.ofNat 44) (Oct.ofNat 148)).1,
   (spinPairRaw (Oct.ofNat 36) (Oct.ofNat 72)).1]

def isOrb70 (x : Oct) : Bool := isIso135 x && (!(x == u0)) && (!(Oct.b u0 x))

set_option maxRecDepth 16384 in
private lemma p1_trans_64_70 :
    (∀ x : Oct, isOrb64 x = true → ∃ p : ↥P1, p.1.1.1.val.eval u1 = x) ∧
    (∀ x : Oct, isOrb70 x = true → ∃ p : ↥P1, p.1.1.1.val.eval (Oct.ofNat 4) = x) := by
  let ps : List ↥P1 := [⟨p12Gen0.1, p12Gen0.2.1⟩, p1GenExtra1, ⟨p12Gen1.1, p12Gen1.2.1⟩, p1GenExtra2]
  let ms : List Mat8 := ps.map (fun p => p.1.1.1.val)
  have hms : ms = p1OrbMats := rfl
  have hc70 : (allOct.filter isOrb70).all (fun x =>
      (iterReach Mat8.eval p1OrbMats 6 [Oct.ofNat 4]).any (· == x)) = true := by decide +kernel
  have hr : ∀ x0 : Oct, ∀ z ∈ iterReach Mat8.eval ms 6 [x0], ∃ p : ↥P1, p.1.1.1.val.eval x0 = z := by
    intro x0
    refine iterReach_closed Mat8.eval ms (fun z => ∃ p : ↥P1, p.1.1.1.val.eval x0 = z) ?_ 6 [x0] ?_
    · intro m hm x ⟨p, hp⟩
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨q * p, by change (q.1.1.1.val.mul p.1.1.1.val).eval x0 = _; rw [Mat8.eval_mul, hp]⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨1, Mat8.eval_id x0⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨u, hu⟩ := unorm_trans_orb64 ⟨x, hx⟩
    exact ⟨⟨u.1, u.2.1⟩, hu⟩
  · have hmem : x ∈ allOct.filter isOrb70 := List.mem_filter.mpr ⟨mem_allOct x, hx⟩
    have hany := List.all_eq_true.mp hc70 x hmem
    rw [List.any_eq_true] at hany
    obtain ⟨z, hzin, hzx⟩ := hany
    rw [beq_iff_eq.mp hzx, ← hms] at hzin
    exact hr (Oct.ofNat 4) x hzin

theorem isCoatom_P1 : IsCoatom P1 := by
  classical
  refine ⟨?_, ?_⟩
  · intro htop
    have hg0 : g0Elem ∈ P1 := by rw [htop]; exact Subgroup.mem_top _
    have hev : g0Elem.1.1.val.eval u0 = Oct.ofNat 5 := by decide +kernel
    have hne : Oct.ofNat 5 ≠ u0 := by decide
    exact hne (hev.symm.trans hg0)
  · intro H hlt
    have hle : P1 ≤ H := le_of_lt hlt
    have hnot : ¬ (H ≤ P1) := not_le_of_gt hlt
    have hex_ne : ∃ h0 ∈ H, h0.1.1.val.eval u0 ≠ u0 := by
      by_contra hall
      exact hnot fun h hh => Decidable.byContradiction fun hne => hall ⟨h, hh, hne⟩
    obtain ⟨h0, hh0H, hh0_ne⟩ := hex_ne
    have hu0_iso : isIso135 u0 = true := by decide
    let u0I : Iso135 := ⟨u0, hu0_iso⟩
    let _ : DecidablePred (fun x : Iso135 => ∃ h : ↥H, actGIso h.1 u0I = x) := Classical.decPred _
    let OrbH := { x : Iso135 // ∃ h : ↥H, actGIso h.1 u0I = x }
    let actH : ↥H → OrbH → OrbH := fun h x =>
      ⟨actGIso h.1 x.1, by
        obtain ⟨k, hk⟩ := x.2
        refine ⟨h * k, Subtype.ext ?_⟩
        change (h.1.1.1.val.mul k.1.1.1.val).eval u0 = h.1.1.1.val.eval x.1.1
        have hk' : k.1.1.1.val.eval u0 = x.1.1 := congrArg (fun a : Iso135 => a.1) hk
        rw [Mat8.eval_mul, hk']⟩
    let S : Subgroup ↥H := P1.subgroupOf H
    have h1_orb : ∃ h : ↥H, actGIso h.1 u0I = u0I := ⟨1, Subtype.ext (Mat8.eval_id u0)⟩
    have hS : ∀ h : ↥H, h ∈ S ↔ actH h ⟨u0I, h1_orb⟩ = ⟨u0I, h1_orb⟩ := fun h =>
      ⟨fun hs => Subtype.ext (Subtype.ext hs),
       fun hs => congrArg (fun w : OrbH => w.1.1) hs⟩
    have htrans : ∀ y : OrbH, ∃ h : ↥H, actH h ⟨u0I, h1_orb⟩ = y := fun ⟨y, hy⟩ => by
      obtain ⟨h, hh⟩ := hy
      exact ⟨h, Subtype.ext hh⟩
    have hcard := (orbit_stab_card actH
      (fun x => Subtype.ext (Subtype.ext (Mat8.eval_id x.1.1)))
      (fun g h x => Subtype.ext (Subtype.ext (Mat8.eval_mul _ _ x.1.1)))
      ⟨u0I, h1_orb⟩ S hS htrans).2
    have heqS : Nat.card ↥S = Nat.card ↥P1 :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
    rw [heqS, card_P1] at hcard
    have hmul_idx := Subgroup.card_mul_index H
    rw [card_G, hcard] at hmul_idx
    have hdvd : Fintype.card OrbH * H.index = 135 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 1290240 by decide)
      rw [← Nat.mul_assoc, hmul_idx]
    -- Compute Fintype.card OrbH via partition of Iso135 into {u0}, Orb64, Orb70
    let _ : DecidablePred (fun z : Oct => ∃ h ∈ H, h.1.1.val.eval u0 = z) := Classical.decPred _
    let SH : Finset Oct := (allOct.filter isIso135).toFinset.filter (fun z => ∃ h ∈ H, h.1.1.val.eval u0 = z)
    have hSH_card : Fintype.card OrbH = SH.card := by
      have h1 : Fintype.card OrbH = (Finset.univ.filter (fun x : Iso135 => ∃ h : ↥H, actGIso h.1 u0I = x)).card :=
        Fintype.card_subtype _
      rw [h1]
      let emb : { x : Iso135 // x ∈ Finset.univ.filter (fun x : Iso135 => ∃ h : ↥H, actGIso h.1 u0I = x) } ≃
          { z : Oct // z ∈ SH } :=
        { toFun := fun ⟨x, hx⟩ => ⟨x.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨h, hh⟩ := hx
            simp only [SH, Finset.mem_filter, List.mem_toFinset, List.mem_filter]
            exact ⟨⟨mem_allOct x.1, x.2⟩, ⟨h.1, h.2, congrArg Subtype.val hh⟩⟩⟩
          invFun := fun ⟨z, hz⟩ =>
            have hzf := Finset.mem_filter.mp hz
            have hz_iso := (List.mem_filter.mp (List.mem_toFinset.mp hzf.1)).2
            ⟨(⟨z, hz_iso⟩ : Iso135), by
              obtain ⟨h, hhH, hhz⟩ := hzf.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨h, hhH⟩, Subtype.ext hhz⟩⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      simpa only [Fintype.card_coe] using Fintype.card_congr emb
    let F64 : Finset Oct := (allOct.filter isOrb64).toFinset
    let F70 : Finset Oct := (allOct.filter isOrb70).toFinset
    have hpart : (allOct.filter isIso135).toFinset = ({u0} : Finset Oct) ∪ (F64 ∪ F70) := by
      have hall : allOct.all (fun z =>
          decide (isIso135 z = true) == decide (z = u0 ∨ isOrb64 z = true ∨ isOrb70 z = true)) = true := by
        decide +kernel
      ext z
      have hz := decide_eq_decide.mp (beq_iff_eq.mp (List.all_eq_true.mp hall z (mem_allOct z)))
      simp only [F64, F70, List.mem_toFinset, List.mem_filter, Finset.mem_union,
                 Finset.mem_singleton, mem_allOct z, true_and]
      exact hz
    have hnodup : allOct.Nodup := by decide +kernel
    have hc64 : F64.card = 64 := by
      rw [List.toFinset_card_of_nodup (hnodup.filter _)]
      decide +kernel
    have hc70 : F70.card = 70 := by
      rw [List.toFinset_card_of_nodup (hnodup.filter _)]
      decide +kernel
    have hdisj64_70 : Disjoint F64 F70 := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hz1)).2
      have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hz2)).2
      simp only [isOrb64, isOrb70, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      rw [h1.2] at h2; exact Bool.noConfusion h2.2
    have hu0_not : u0 ∉ F64 ∪ F70 := by
      simp only [F64, F70, Finset.mem_union, List.mem_toFinset, List.mem_filter]
      rintro (⟨_, h1⟩ | ⟨_, h2⟩)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    -- Check F64 ⊆ SH or Disjoint F64 SH!
    have h64_dich : SH ∩ F64 = ∅ ∨ SH ∩ F64 = F64 := by
      by_cases hne64 : (SH ∩ F64).Nonempty
      · right
        rw [Finset.inter_eq_right]
        obtain ⟨y, hy⟩ := hne64
        obtain ⟨hySH, hy64⟩ := Finset.mem_inter.mp hy
        obtain ⟨_, hy_reach⟩ := Finset.mem_filter.mp hySH
        obtain ⟨hy_elem, hhyH, hhy_eq⟩ := hy_reach
        have hy_orb64 : isOrb64 y = true := (List.mem_filter.mp (List.mem_toFinset.mp hy64)).2
        obtain ⟨py, hpy⟩ := p1_trans_64_70.1 y hy_orb64
        intro z hz64
        have hz_orb64 : isOrb64 z = true := (List.mem_filter.mp (List.mem_toFinset.mp hz64)).2
        obtain ⟨pz, hpz⟩ := p1_trans_64_70.1 z hz_orb64
        dsimp only [SH]; rw [Finset.mem_filter]
        have hz_iso : z ∈ (allOct.filter isIso135).toFinset := by
          rw [hpart]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hz64)
        refine ⟨hz_iso, pz.1 * py.1⁻¹ * hy_elem,
          H.mul_mem (H.mul_mem (hle pz.2) (H.inv_mem (hle py.2))) hhyH, ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv,
                   Units.val_mul, Mat8.mul_val, Mat8.eval_mul]
        rw [hhy_eq, ← hpy, Mat8.units_eval_inv, hpz]
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne64
    have h70_dich : SH ∩ F70 = ∅ ∨ SH ∩ F70 = F70 := by
      by_cases hne70 : (SH ∩ F70).Nonempty
      · right
        rw [Finset.inter_eq_right]
        obtain ⟨y, hy⟩ := hne70
        obtain ⟨hySH, hy70⟩ := Finset.mem_inter.mp hy
        obtain ⟨_, hy_reach⟩ := Finset.mem_filter.mp hySH
        obtain ⟨hy_elem, hhyH, hhy_eq⟩ := hy_reach
        have hy_orb70 : isOrb70 y = true := (List.mem_filter.mp (List.mem_toFinset.mp hy70)).2
        obtain ⟨py, hpy⟩ := p1_trans_64_70.2 y hy_orb70
        intro z hz70
        have hz_orb70 : isOrb70 z = true := (List.mem_filter.mp (List.mem_toFinset.mp hz70)).2
        obtain ⟨pz, hpz⟩ := p1_trans_64_70.2 z hz_orb70
        dsimp only [SH]; rw [Finset.mem_filter]
        have hz_iso : z ∈ (allOct.filter isIso135).toFinset := by
          rw [hpart]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hz70)
        refine ⟨hz_iso, pz.1 * py.1⁻¹ * hy_elem,
          H.mul_mem (H.mul_mem (hle pz.2) (H.inv_mem (hle py.2))) hhyH, ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv,
                   Units.val_mul, Mat8.mul_val, Mat8.eval_mul]
        rw [hhy_eq, ← hpy, Mat8.units_eval_inv, hpz]
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne70
    have hSH_split : SH = ({u0} : Finset Oct) ∪ ((SH ∩ F64) ∪ (SH ∩ F70)) := by
      ext z
      have hsub : SH ⊆ (allOct.filter isIso135).toFinset := Finset.filter_subset _ _
      constructor
      · intro hz
        have hzp := hsub hz
        rw [hpart] at hzp
        rcases Finset.mem_union.mp hzp with h0 | h6470
        · exact Finset.mem_union_left _ h0
        · rcases Finset.mem_union.mp h6470 with h64 | h70
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h64⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h70⟩))
      · intro hz
        rcases Finset.mem_union.mp hz with h0 | h6470
        · rw [Finset.mem_singleton.mp h0]; dsimp only [SH]; rw [Finset.mem_filter]
          exact ⟨by rw [hpart]; simp, 1, H.one_mem, Mat8.eval_id u0⟩
        · rcases Finset.mem_union.mp h6470 with h64 | h70
          · exact (Finset.mem_inter.mp h64).1
          · exact (Finset.mem_inter.mp h70).1
    have hx0_in : h0.1.1.val.eval u0 ∈ SH := by
      dsimp only [SH]; rw [Finset.mem_filter, List.mem_toFinset, List.mem_filter]
      exact ⟨⟨mem_allOct _, (actGIso h0 u0I).2⟩, h0, hh0H, rfl⟩
    have hnot_both_empty : ¬ (SH ∩ F64 = ∅ ∧ SH ∩ F70 = ∅) := by
      rintro ⟨he1, he2⟩
      rw [hSH_split, he1, he2, Finset.union_empty, Finset.union_empty, Finset.mem_singleton] at hx0_in
      exact hh0_ne hx0_in
    have hdisj_sub : Disjoint (SH ∩ F64) (SH ∩ F70) :=
      hdisj64_70.mono Finset.inter_subset_right Finset.inter_subset_right
    have hdisj_u0 : Disjoint ({u0} : Finset Oct) ((SH ∩ F64) ∪ (SH ∩ F70)) := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      apply hu0_not
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h1).2
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2
    have hSH_cval : SH.card = 1 + ((SH ∩ F64).card + (SH ∩ F70).card) := by
      conv_lhs => rw [hSH_split]
      rw [Finset.card_union_of_disjoint hdisj_u0, Finset.card_singleton,
          Finset.card_union_of_disjoint hdisj_sub]
    have hcases : SH.card = 65 ∨ SH.card = 71 ∨ SH.card = 135 := by
      rcases h64_dich with e64 | e64 <;> rcases h70_dich with e70 | e70
      · exfalso; exact hnot_both_empty ⟨e64, e70⟩
      · right; left; rw [hSH_cval, e64, e70, Finset.card_empty, hc70]
      · left; rw [hSH_cval, e64, e70, hc64, Finset.card_empty]
      · right; right; rw [hSH_cval, e64, e70, hc64, hc70]
    rw [hSH_card] at hdvd
    have hidx1 : H.index = 1 := by
      rcases hcases with hc | hc | hc <;> rw [hc] at hdvd <;> omega
    exact Subgroup.index_eq_one.mp hidx1

-- 3. `IsCoatom A1`
def isIsoOutC0 (x : Oct) : Bool := isIso135 x && !(c0List.any (· == x))

set_option maxRecDepth 16384 in
private lemma a1_trans_126_cover :
    (allOct.filter isIsoOutC0).all (fun x =>
      (iterReach Mat8.eval a1Mats1 8 [Oct.ofNat 5]).any (· == x)) = true := by
  decide +kernel

private lemma a1_trans_126 :
    ∀ x : Oct, isIsoOutC0 x = true → ∃ a : ↥A1, a.1.1.1.val.eval (Oct.ofNat 5) = x := by
  let ms : List Mat8 := a1GenList.map (fun a => a.1.1.1.val)
  have hms : ms = a1Mats1 := rfl
  have hr : ∀ z ∈ iterReach Mat8.eval ms 8 [Oct.ofNat 5],
      ∃ a : ↥A1, a.1.1.1.val.eval (Oct.ofNat 5) = z := by
    refine iterReach_closed Mat8.eval ms (fun z => ∃ a : ↥A1, a.1.1.1.val.eval (Oct.ofNat 5) = z)
      ?_ 8 [Oct.ofNat 5] ?_
    · intro m hm x ⟨a, ha⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨b * a, by change (b.1.1.1.val.mul a.1.1.1.val).eval (Oct.ofNat 5) = _; rw [Mat8.eval_mul, ha]⟩
    · intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨1, Mat8.eval_id _⟩
  intro x hx
  have hmem : x ∈ allOct.filter isIsoOutC0 := List.mem_filter.mpr ⟨mem_allOct x, hx⟩
  have hany := List.all_eq_true.mp a1_trans_126_cover x hmem
  rw [List.any_eq_true] at hany
  obtain ⟨z, hzin, hzx⟩ := hany
  rw [beq_iff_eq.mp hzx, ← hms] at hzin
  exact hr x hzin

lemma conj_eval_fst (g x : ↥G) (v : Oct) :
    g.1.1.val.eval ((g⁻¹ * x * g).1.1.val.eval v) = x.1.1.val.eval (g.1.1.val.eval v) := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv,
             Units.val_mul, Mat8.mul_val, Mat8.eval_mul, Mat8.units_eval_inv']

lemma unorm_conj_by_p1 {p u : ↥G} (hp : p ∈ P1) (hu : u ∈ Unorm) : p * u * p⁻¹ ∈ Unorm := by
  refine ⟨P1.mul_mem (P1.mul_mem hp hu.1) (P1.inv_mem hp), fun x hx => ?_⟩
  let y := p.1.1⁻¹.val.eval x
  have hy_ev : p.1.1.val.eval y = x := Mat8.units_eval_inv' p.1.1 x
  have hy_b : Oct.b u0 y = false := by
    have hb := p.2.1.preserve_b u0 y
    rw [hp, hy_ev] at hb
    exact hb.symm.trans hx
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv,
             Units.val_mul, Mat8.mul_val, Mat8.eval_mul]
  change p.1.1.val.eval (u.1.1.val.eval y) = x ∨ p.1.1.val.eval (u.1.1.val.eval y) = x.xor u0
  rcases hu.2 y hy_b with h1 | h2
  · rw [h1, hy_ev]; exact Or.inl rfl
  · rw [h2, Mat8.eval_xor, hy_ev, hp]; exact Or.inr rfl

def lGenElem (i : Fin 6) : ↥Lsub :=
  let k : Fin 9 := match i with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8
  have hk0 : k ≠ 0 := by revert i; decide
  have hk1 : k ≠ 1 := by revert i; decide
  let a := (a1Gen k hk0 hk1 * a1Gen k hk0 hk1) * a1Gen 2 (by decide) (by decide)
  ⟨a.1, a.2, by
    have hall : ∀ idx : Fin 6,
        let kk : Fin 9 := match idx with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8
        let mk := (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec kk))).1
        let m2 := (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 2))).1
        ((mk.mul mk).mul m2).eval u0 = u0 := by decide +kernel
    exact hall i⟩

def lGenMat (i : Fin 6) : Mat8 :=
  let kk : Fin 9 := match i with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8
  let mk := (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec kk))).1
  let m2 := (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 2))).1
  (mk.mul mk).mul m2

def decodeUMask (x : Oct) : Fin 64 :=
  let m0 := bne (bne (bne x.b3 x.b4) (bne x.b5 x.b6)) x.b7
  let m1 := bne x.b3 x.b6
  let m2 := bne x.b4 x.b7
  let m3 := bne (bne x.b2 x.b5) x.b6
  let m4 := bne x.b2 x.b5
  let m5 := x.b7
  ⟨(cond m0 1 0) + (cond m1 2 0) + (cond m2 4 0) +
   (cond m3 8 0) + (cond m4 16 0) + (cond m5 32 0), by
    cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> cases m5 <;> decide⟩

def uWordEval (mask : Fin 64) (x : Oct) : Oct :=
  let x5 := if mask.1.testBit 5 then (spinPairRaw (uBasisOct 5) ((uBasisOct 5).xor u0)).1.eval x else x
  let x4 := if mask.1.testBit 4 then (spinPairRaw (uBasisOct 4) ((uBasisOct 4).xor u0)).1.eval x5 else x5
  let x3 := if mask.1.testBit 3 then (spinPairRaw (uBasisOct 3) ((uBasisOct 3).xor u0)).1.eval x4 else x4
  let x2 := if mask.1.testBit 2 then (spinPairRaw (uBasisOct 2) ((uBasisOct 2).xor u0)).1.eval x3 else x3
  let x1 := if mask.1.testBit 1 then (spinPairRaw (uBasisOct 1) ((uBasisOct 1).xor u0)).1.eval x2 else x2
  if mask.1.testBit 0 then (spinPairRaw (uBasisOct 0) ((uBasisOct 0).xor u0)).1.eval x1 else x1

def conjUMask (lm : Mat8) (mask : Fin 64) : Fin 64 :=
  decodeUMask (lm.eval (uWordEval mask (lm.eval (lm.eval u1))))

def lms6 : List Mat8 := (List.finRange 6).map lGenMat
def orb28List : List (Fin 64) := iterReach conjUMask lms6 6 [⟨1, by decide⟩]
def orb35List : List (Fin 64) := iterReach conjUMask lms6 6 [⟨3, by decide⟩]

set_option maxRecDepth 16384 in
private lemma lsub_conj_orbits_64 :
    orb28List.Nodup ∧ orb28List.length = 28 ∧ orb35List.Nodup ∧ orb35List.length = 35 ∧
    (∀ m : Fin 64, m = 0 ∨ (orb28List.any (· == m) = true) ∨ (orb35List.any (· == m) = true)) ∧
    (∀ m : Fin 64, !((orb28List.any (· == m)) && (orb35List.any (· == m))) = true) ∧
    (∀ i : Fin 6, (lGenMat i).mul ((lGenMat i).mul (lGenMat i)) = Mat8.id) ∧
    (∀ i : Fin 6, ∀ m : Fin 64,
      conjUMask (lGenMat i) (conjUMask (lGenMat i) (conjUMask (lGenMat i) m)) = m) ∧
    (∀ i : Fin 6, ∀ m : Fin 64,
      uWordMat (conjUMask (lGenMat i) m) = ((lGenMat i).mul (uWordMat m)).mul ((lGenMat i).mul (lGenMat i))) := by
  decide +kernel

private lemma kill64_lem (mk : Fin 64) :
    let mm := ((spinPairRaw (Oct.ofNat 3) (Oct.ofNat 7)).1).mul (uWordMat mk)
    let ma := (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 6))).1.mul
              (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1
    let mb := (((spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1.mul
                (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 7))).1).mul
               (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1).mul
              (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 5))).1
    (∃ i : Fin 9, ∀ j : Fin 9, ma.eval (mm.eval (c0Vec i)) ≠ mm.eval (c0Vec j)) ∨
    (∃ i : Fin 9, ∀ j : Fin 9, mb.eval (mm.eval (c0Vec i)) ≠ mm.eval (c0Vec j)) := by
  revert mk; decide +kernel

theorem isCoatom_A1 : IsCoatom A1 := by
  refine ⟨?_, ?_⟩
  · intro htop
    have hg0 : g0Elem ∈ A1 := by rw [htop]; exact Subgroup.mem_top _
    have hu0_in : u0 ∈ c0List := by decide
    have h5 := (hg0 u0).mp hu0_in
    have hev : g0Elem.1.1.val.eval u0 = Oct.ofNat 5 := by decide +kernel
    rw [hev] at h5
    exact absurd h5 (by decide)
  · intro H hlt
    have hle : A1 ≤ H := le_of_lt hlt
    have hnot : ¬ (H ≤ A1) := not_le_of_gt hlt
    -- 1. Find h0 ∈ H and w ∈ c0List with h0(w) ∉ c0List!
    have hex_out : ∃ h0 ∈ H, ∃ w ∈ c0List, h0.1.1.val.eval w ∉ c0List := by
      by_contra hall
      apply hnot
      intro h0 hh0H
      have hall_h0 : ∀ w ∈ c0List, h0.1.1.val.eval w ∈ c0List :=
        fun w hw => Decidable.byContradiction fun hout => hall ⟨h0, hh0H, w, hw, hout⟩
      have hc0_nodup : c0List.Nodup := by decide
      let Limg := c0List.map h0.1.1.val.eval
      have hsub : Limg.toFinset ⊆ c0List.toFinset := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
        exact List.mem_toFinset.mpr (hall_h0 w hw)
      have hc1 : Limg.toFinset.card = c0List.toFinset.card := by
        rw [List.toFinset_card_of_nodup (hc0_nodup.map (Mat8.units_eval_injective h0.1.1)),
            List.toFinset_card_of_nodup hc0_nodup, List.length_map]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hc1.symm)
      intro x
      constructor
      · intro hx
        exact List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      · intro hx
        have hmem : h0.1.1.val.eval x ∈ Limg.toFinset := heq.symm ▸ List.mem_toFinset.mpr hx
        obtain ⟨w, hw, hweq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        exact Mat8.units_eval_injective h0.1.1 hweq ▸ hw
    obtain ⟨h0, hh0H, w, hw_c0, hw_out⟩ := hex_out
    obtain ⟨iw, rfl⟩ := (mem_c0List_iff w).mp hw_c0
    have ha_ex : ∃ a : ↥A1, a.1.1.1.val.eval u0 = c0Vec iw := by
      by_cases hiw0 : iw = 0
      · subst hiw0; exact ⟨1, Mat8.eval_id u0⟩
      · by_cases hiw1 : iw = 1
        · subst hiw1
          refine ⟨a1Gen 2 (by decide) (by decide), ?_⟩
          change (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 2))).1.eval u0 = c0Vec 1
          decide +kernel
        · let σ : Equiv.Perm (Fin 9) := Equiv.swap 1 iw * Equiv.swap 0 1
          have hσ : σ ∈ alternatingGroup (Fin 9) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul,
                Equiv.Perm.sign_swap (Ne.symm hiw1), Equiv.Perm.sign_swap (by decide : (0 : Fin 9) ≠ 1)]
            decide
          let a := equivA1Alt9.symm ⟨σ, hσ⟩
          refine ⟨a, ?_⟩
          change a.1.1.1.val.eval (c0Vec 0) = c0Vec iw
          rw [← phiA1_spec, phiA1_equiv_symm]
          have h01 : (Equiv.swap (0 : Fin 9) 1) 0 = 1 := by decide
          change c0Vec ((Equiv.swap 1 iw) ((Equiv.swap (0 : Fin 9) 1) 0)) = c0Vec iw
          rw [h01, Equiv.swap_apply_left]
    obtain ⟨a, ha_ev⟩ := ha_ex
    have hwi_iso : isIso135 (c0Vec iw) = true := (show ∀ j : Fin 9, isIso135 (c0Vec j) = true by decide) iw
    have hhw_iso : isIso135 (h0.1.1.val.eval (c0Vec iw)) = true :=
      (actGIso h0 ⟨c0Vec iw, hwi_iso⟩).2
    have hhw_out : isIsoOutC0 (h0.1.1.val.eval (c0Vec iw)) = true := by
      rw [isIsoOutC0, hhw_iso, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
      intro z hz
      intro h
      exact hw_out ((beq_iff_eq.mp h) ▸ hz)
    obtain ⟨b, hb_ev⟩ := a1_trans_126 _ hhw_out
    let h := b.1⁻¹ * h0 * a.1
    have hhH : h ∈ H := H.mul_mem (H.mul_mem (H.inv_mem (hle b.2)) hh0H) (hle a.2)
    have hh_u0 : h.1.1.val.eval u0 = Oct.ofNat 5 := by
      dsimp only [h]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv,
                 Units.val_mul, Mat8.mul_val, Mat8.eval_mul]
      rw [ha_ev, ← hb_ev, Mat8.units_eval_inv]
    -- 3. Factor g0Elem⁻¹ * h ∈ P1 to obtain m = g0Elem * u.1 ∈ H!
    have hg0_u0 : g0Elem.1.1.val.eval u0 = Oct.ofNat 5 := by decide +kernel
    have hg0h_P1 : g0Elem⁻¹ * h ∈ P1 := by
      change (g0Elem.1.1⁻¹.val.mul h.1.1.val).eval u0 = u0
      rw [Mat8.eval_mul, hh_u0, ← hg0_u0, Mat8.units_eval_inv]
    obtain ⟨u, l, hul⟩ := p1_eq_unorm_mul_lsub ⟨g0Elem⁻¹ * h, hg0h_P1⟩
    let m := g0Elem * u.1
    have hmH : m ∈ H := by
      have hm_eq : m = h * l.1⁻¹ := by
        calc g0Elem * u.1 = g0Elem * (u.1 * l.1) * l.1⁻¹ := by simp [mul_assoc]
          _ = g0Elem * (g0Elem⁻¹ * h) * l.1⁻¹ := by rw [← hul]
          _ = h * l.1⁻¹ := by simp [← mul_assoc]
      rw [hm_eq]
      exact H.mul_mem hhH (H.inv_mem (hle l.2.1))
    obtain ⟨mask, rfl⟩ := unorm_eq_uWord_range u
    -- 4. Conjugate w5a, w5b ∈ Stab_{A1}(5) by m to get k ∈ (H ⊓ P1) \ A1!
    let w5a : ↥A1 := a1Gen 6 (by decide) (by decide) * a1Gen 3 (by decide) (by decide)
    let w5b : ↥A1 :=
      a1Gen 3 (by decide) (by decide) * a1Gen 7 (by decide) (by decide) *
      a1Gen 3 (by decide) (by decide) * a1Gen 5 (by decide) (by decide)
    have hw5_fix : w5a.1.1.1.val.eval (Oct.ofNat 5) = Oct.ofNat 5 ∧
        w5b.1.1.1.val.eval (Oct.ofNat 5) = Oct.ofNat 5 := by
      change ((spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 6))).1.mul
              (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1).eval (Oct.ofNat 5) = Oct.ofNat 5 ∧
             ((((spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1.mul
                (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 7))).1).mul
               (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1).mul
              (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 5))).1).eval (Oct.ofNat 5) = Oct.ofNat 5
      decide +kernel
    have hm_u0 : m.1.1.val.eval u0 = Oct.ofNat 5 := by
      change (g0Elem.1.1.val.mul (uWord mask).1.1.1.val).eval u0 = Oct.ofNat 5
      rw [Mat8.eval_mul, (uWord mask).2.1, hg0_u0]
    have hconj_P1 : ∀ a : ↥A1, a.1.1.1.val.eval (Oct.ofNat 5) = Oct.ofNat 5 → m⁻¹ * a.1 * m ∈ P1 := by
      intro a ha5
      change (m⁻¹ * a.1 * m).1.1.val.eval u0 = u0
      have := congrArg m.1.1⁻¹.val.eval (conj_eval_fst m a.1 u0)
      rw [Mat8.units_eval_inv] at this
      rw [this, hm_u0, ha5, ← hm_u0, Mat8.units_eval_inv]
    have hex_k : ∃ k ∈ H, k ∈ P1 ∧ k ∉ A1 := by
      have hm_val : m.1.1.val = ((spinPairRaw (Oct.ofNat 3) (Oct.ofNat 7)).1).mul (uWordMat mask) := by
        change (g0Elem.1.1.val.mul (uWord mask).1.1.1.val) = _
        rw [uWord_val]; rfl
      have hw5a_val : w5a.1.1.1.val =
          (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 6))).1.mul
          (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1 := rfl
      have hw5b_val : w5b.1.1.1.val =
          (((spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1.mul
            (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 7))).1).mul
           (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).1).mul
          (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 5))).1 := rfl
      rcases kill64_lem mask with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine ⟨m⁻¹ * w5a.1 * m, H.mul_mem (H.mul_mem (H.inv_mem hmH) (hle w5a.2)) hmH,
          hconj_P1 w5a hw5_fix.1, fun hkA1 => ?_⟩
        have hmem := (hkA1 (c0Vec i)).mp ((mem_c0List_iff _).mpr ⟨i, rfl⟩)
        obtain ⟨j, hj⟩ := (mem_c0List_iff _).mp hmem
        have hj2 := congrArg m.1.1.val.eval hj
        rw [conj_eval_fst, hm_val, hw5a_val] at hj2
        exact hi j hj2.symm
      · refine ⟨m⁻¹ * w5b.1 * m, H.mul_mem (H.mul_mem (H.inv_mem hmH) (hle w5b.2)) hmH,
          hconj_P1 w5b hw5_fix.2, fun hkA1 => ?_⟩
        have hmem := (hkA1 (c0Vec i)).mp ((mem_c0List_iff _).mpr ⟨i, rfl⟩)
        obtain ⟨j, hj⟩ := (mem_c0List_iff _).mp hmem
        have hj2 := congrArg m.1.1.val.eval hj
        rw [conj_eval_fst, hm_val, hw5b_val] at hj2
        exact hi j hj2.symm
    obtain ⟨k, hkH, hkP1, hk_notA1⟩ := hex_k
    -- 5. Extract nontrivial u' ∈ H ⊓ Unorm and deduce Unorm ≤ H via [1, 28, 35]!
    obtain ⟨u', l', hul'⟩ := p1_eq_unorm_mul_lsub ⟨k, hkP1⟩
    have hu'_H : u'.1 ∈ H := by
      have : u'.1 = k * l'.1⁻¹ := by
        calc u'.1 = (u'.1 * l'.1) * l'.1⁻¹ := by simp [mul_assoc]
          _ = k * l'.1⁻¹ := by rw [← hul']
      rw [this]; exact H.mul_mem hkH (H.inv_mem (hle l'.2.1))
    have hu'_ne1 : u' ≠ 1 := by
      intro hu1; subst hu1
      apply hk_notA1
      have hk_eq : k = l'.1 := by simpa using hul'
      rw [hk_eq]; exact l'.2.1
    let W : Subgroup ↥Unorm := H.subgroupOf Unorm
    have hdvd64 : Nat.card ↥W ∣ 64 := by
      rw [← card_Unorm]
      exact Subgroup.card_subgroup_dvd_card W
    -- Show Lsub conjugation preserves W and use [1, 28, 35] on Fin 64!
    rcases lsub_conj_orbits_64 with ⟨hn28, hl28, hn35, hl35, hcov64, hdisj_b, hl_ord3, hl_c3, hl_conj_spec⟩
    have hlGen_val : ∀ i : Fin 6, (lGenElem i).1.1.1.val = lGenMat i := by
      intro i; fin_cases i <;> rfl
    have hlGen_inv_val : ∀ i : Fin 6, (lGenElem i).1.1.1⁻¹.val = (lGenMat i).mul (lGenMat i) := by
      intro i
      have hmul : (lGenElem i).1.1.1.val * ((lGenMat i).mul (lGenMat i)) = 1 := by
        rw [hlGen_val i]; exact hl_ord3 i
      have h1 := congrArg (fun x : Mat8 => (lGenElem i).1.1.1⁻¹.val * x) hmul
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at h1
      exact h1.symm
    have hconj_step : ∀ lm ∈ lms6, ∀ mk : Fin 64, uWord mk ∈ W → uWord (conjUMask lm mk) ∈ W := by
      intro lm hlm mk hmk
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlm
      change ((uWord (conjUMask (lGenMat i) mk)).1) ∈ H
      let c_elem : ↥G := (lGenElem i).1 * (uWord mk).1 * (lGenElem i).1⁻¹
      have hc_unorm : c_elem ∈ Unorm := unorm_conj_by_p1 (lGenElem i).2.2 (uWord mk).2
      have hc_eq : uWord (conjUMask (lGenMat i) mk) = ⟨c_elem, hc_unorm⟩ := by
        apply Subtype.ext; apply G_fst_injective; apply Units.ext
        rw [uWord_val, hl_conj_spec i mk]
        change _ = ((lGenElem i).1.1.1.val.mul (uWord mk).1.1.1.val).mul (lGenElem i).1.1.1⁻¹.val
        rw [hlGen_val i, uWord_val, hlGen_inv_val i]
      rw [hc_eq]
      exact H.mul_mem (H.mul_mem (hle (lGenElem i).2.1) hmk) (H.inv_mem (hle (lGenElem i).2.1))
    have hconj_not_step : ∀ lm ∈ lms6, ∀ mk : Fin 64, uWord mk ∉ W → uWord (conjUMask lm mk) ∉ W := by
      intro lm hlm mk hnot hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlm
      have h2 := hconj_step (lGenMat i) hlm _ hmem
      have h3 := hconj_step (lGenMat i) hlm _ h2
      rw [hl_c3 i mk] at h3
      exact hnot h3
    let _ : DecidablePred (fun m : Fin 64 => uWord m ∈ W) := Classical.decPred _
    let SW : Finset (Fin 64) := Finset.univ.filter (fun m : Fin 64 => uWord m ∈ W)
    have hSW_card : SW.card = Nat.card ↥W := by
      have hinj : Function.Injective uWord := by
        have h64 : ∀ m1 m2 : Fin 64, uWordMat m1 = uWordMat m2 → m1 = m2 := by decide +kernel
        intro m1 m2 heq
        have hm := congrArg (fun u : ↥Unorm => u.1.1.1.val) heq
        rw [uWord_val, uWord_val] at hm; exact h64 m1 m2 hm
      let _ : Fintype ↥W := Fintype.ofFinite ↥W
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe SW]
      refine Fintype.card_congr
        { toFun := fun ⟨m, hm⟩ => ⟨uWord m, (Finset.mem_filter.mp hm).2⟩
          invFun := fun ⟨w, hw⟩ =>
            let m := Classical.choose (unorm_eq_uWord_range w)
            ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [Classical.choose_spec (unorm_eq_uWord_range w)]; exact hw⟩⟩
          left_inv := fun ⟨m, _⟩ => Subtype.ext (hinj (Classical.choose_spec (unorm_eq_uWord_range (uWord m))))
          right_inv := fun ⟨w, _⟩ => Subtype.ext (Classical.choose_spec (unorm_eq_uWord_range w)) }
    let F28 : Finset (Fin 64) := orb28List.toFinset
    let F35 : Finset (Fin 64) := orb35List.toFinset
    have hc28 : F28.card = 28 := by rw [List.toFinset_card_of_nodup hn28, hl28]
    have hc35 : F35.card = 35 := by rw [List.toFinset_card_of_nodup hn35, hl35]
    have h28_dich : SW ∩ F28 = ∅ ∨ SW ∩ F28 = F28 := by
      by_cases h1W : uWord ⟨1, by decide⟩ ∈ W
      · right; rw [Finset.inter_eq_right]; intro z hz28
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          iterReach_closed conjUMask lms6 (fun m => uWord m ∈ W) hconj_step 6 [⟨1, by decide⟩]
            (fun x hx => List.mem_singleton.mp hx ▸ h1W) z (List.mem_toFinset.mp hz28)⟩
      · left; apply Finset.not_nonempty_iff_eq_empty.mp; rintro ⟨z, hz⟩
        obtain ⟨hzSW, hz28⟩ := Finset.mem_inter.mp hz
        exact iterReach_closed conjUMask lms6 (fun m => uWord m ∉ W) hconj_not_step 6 [⟨1, by decide⟩]
          (fun x hx => List.mem_singleton.mp hx ▸ h1W) z (List.mem_toFinset.mp hz28)
          (Finset.mem_filter.mp hzSW).2
    have h35_dich : SW ∩ F35 = ∅ ∨ SW ∩ F35 = F35 := by
      by_cases h3W : uWord ⟨3, by decide⟩ ∈ W
      · right; rw [Finset.inter_eq_right]; intro z hz35
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          iterReach_closed conjUMask lms6 (fun m => uWord m ∈ W) hconj_step 6 [⟨3, by decide⟩]
            (fun x hx => List.mem_singleton.mp hx ▸ h3W) z (List.mem_toFinset.mp hz35)⟩
      · left; apply Finset.not_nonempty_iff_eq_empty.mp; rintro ⟨z, hz⟩
        obtain ⟨hzSW, hz35⟩ := Finset.mem_inter.mp hz
        exact iterReach_closed conjUMask lms6 (fun m => uWord m ∉ W) hconj_not_step 6 [⟨3, by decide⟩]
          (fun x hx => List.mem_singleton.mp hx ▸ h3W) z (List.mem_toFinset.mp hz35)
          (Finset.mem_filter.mp hzSW).2
    have hdisj28_35 : Disjoint F28 F35 := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      have h := hdisj_b m
      have a1 : orb28List.any (· == m) = true := List.any_eq_true.mpr ⟨m, List.mem_toFinset.mp hm1, beq_self_eq_true _⟩
      have a2 : orb35List.any (· == m) = true := List.any_eq_true.mpr ⟨m, List.mem_toFinset.mp hm2, beq_self_eq_true _⟩
      simp [a1, a2] at h
    have h0_not : (0 : Fin 64) ∉ F28 ∪ F35 := by
      have h0_check : !(orb28List.any (· == 0)) && !(orb35List.any (· == 0)) = true := by decide +kernel
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0_check
      simp only [F28, F35, Finset.mem_union, List.mem_toFinset]
      rintro (h1 | h2)
      · have : orb28List.any (· == 0) = true := List.any_eq_true.mpr ⟨0, h1, rfl⟩
        rw [this] at h0_check; exact Bool.noConfusion h0_check.1
      · have : orb35List.any (· == 0) = true := List.any_eq_true.mpr ⟨0, h2, rfl⟩
        rw [this] at h0_check; exact Bool.noConfusion h0_check.2
    have h0_W : uWord 0 ∈ W := by
      have h01 : uWord 0 = 1 := Subtype.ext (G_fst_injective (Units.ext (by rw [uWord_val]; rfl)))
      rw [h01]; exact W.one_mem
    have hSW_split : SW = ({0} : Finset (Fin 64)) ∪ ((SW ∩ F28) ∪ (SW ∩ F35)) := by
      ext m; constructor
      · intro hm
        rcases hcov64 m with rfl | h28 | h35
        · exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
        · obtain ⟨z, hz, hzm⟩ := List.any_eq_true.mp h28
          rw [beq_iff_eq.mp hzm] at hz
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hm, List.mem_toFinset.mpr hz⟩))
        · obtain ⟨z, hz, hzm⟩ := List.any_eq_true.mp h35
          rw [beq_iff_eq.mp hzm] at hz
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hm, List.mem_toFinset.mpr hz⟩))
      · intro hm
        rcases Finset.mem_union.mp hm with h0 | hrest
        · rw [Finset.mem_singleton.mp h0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_W⟩
        · rcases Finset.mem_union.mp hrest with h1 | h2
          · exact (Finset.mem_inter.mp h1).1
          · exact (Finset.mem_inter.mp h2).1
    obtain ⟨mk', hmk'⟩ := unorm_eq_uWord_range u'
    have hmk'_ne0 : mk' ≠ 0 := by
      intro h0; subst h0
      have h01 : uWord 0 = 1 := Subtype.ext (G_fst_injective (Units.ext (by rw [uWord_val]; rfl)))
      exact hu'_ne1 (hmk'.symm.trans h01)
    have hmk'_SW : mk' ∈ SW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk' ▸ hu'_H⟩
    have hnot_both0 : ¬ (SW ∩ F28 = ∅ ∧ SW ∩ F35 = ∅) := by
      rintro ⟨e1, e2⟩
      rw [hSW_split, e1, e2, Finset.union_empty, Finset.union_empty, Finset.mem_singleton] at hmk'_SW
      exact hmk'_ne0 hmk'_SW
    have hdisj0 : Disjoint ({0} : Finset (Fin 64)) ((SW ∩ F28) ∪ (SW ∩ F35)) := by
      rw [Finset.disjoint_singleton_left]; intro hmem; apply h0_not
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h1).2
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2
    have hSW_cval : SW.card = 1 + ((SW ∩ F28).card + (SW ∩ F35).card) := by
      conv_lhs => rw [hSW_split]
      rw [Finset.card_union_of_disjoint hdisj0, Finset.card_singleton,
          Finset.card_union_of_disjoint (hdisj28_35.mono Finset.inter_subset_right Finset.inter_subset_right)]
    have hW_cases : SW.card = 29 ∨ SW.card = 36 ∨ SW.card = 64 := by
      rcases h28_dich with e28 | e28 <;> rcases h35_dich with e35 | e35
      · exfalso; exact hnot_both0 ⟨e28, e35⟩
      · right; left; rw [hSW_cval, e28, e35, Finset.card_empty, hc35]
      · left; rw [hSW_cval, e28, e35, hc28, Finset.card_empty]
      · right; right; rw [hSW_cval, e28, e35, hc28, hc35]
    rw [← hSW_card] at hdvd64
    have hSW64 : SW.card = 64 := by
      rcases hW_cases with h29 | h36 | h64
      · rw [h29] at hdvd64; omega
      · rw [h36] at hdvd64; omega
      · exact h64
    have hU_le_H : Unorm ≤ H := by
      intro u_el hu_el
      obtain ⟨mu, hmu⟩ := unorm_eq_uWord_range ⟨u_el, hu_el⟩
      have hSW_univ : SW = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hSW64, Finset.card_fin])
      have hmu_in : mu ∈ SW := hSW_univ ▸ Finset.mem_univ mu
      have huw : uWord mu ∈ W := (Finset.mem_filter.mp hmu_in).2
      rw [hmu] at huw
      exact huw
    have hP1_le_H : P1 ≤ H := by
      intro p hp
      obtain ⟨up, lp, huplp⟩ := p1_eq_unorm_mul_lsub ⟨p, hp⟩
      change (⟨p, hp⟩ : ↥P1).1 ∈ H
      rw [huplp]
      exact H.mul_mem (hU_le_H up.2) (hle lp.2.1)
    have hP1_lt_H : P1 < H := lt_of_le_of_ne hP1_le_H fun heq => by
      have ha2 : (a1Gen 2 (by decide) (by decide)).1 ∈ P1 := heq.symm ▸ hle (a1Gen 2 (by decide) (by decide)).2
      have ha2_ev : (a1Gen 2 (by decide) (by decide)).1.1.1.val.eval u0 = u1 := by
        change (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 2))).1.eval u0 = u1
        decide +kernel
      exact absurd (ha2_ev.symm.trans ha2) (by decide)
    exact isCoatom_P1.2 _ hP1_lt_H

-- 4. `IsSimpleGroup ↥G`
instance isSimple_G : IsSimpleGroup ↥G where
  exists_pair_ne := ⟨1, g0Elem, fun h => by
    have hev : g0Elem.1.1.val.eval u0 = Oct.ofNat 5 := by decide +kernel
    rw [← h] at hev
    exact absurd (hev.symm.trans (Mat8.eval_id u0)) (by decide)⟩
  eq_bot_or_eq_top_of_normal N hN := by
    classical
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      have hex_ne1 : ∃ n ∈ N, n ≠ 1 := by
        by_contra hall
        exact hbot (eq_bot_iff.mpr fun n hn => Decidable.byContradiction fun hne => hall ⟨n, hn, hne⟩)
      obtain ⟨n, hnN, hn_ne1⟩ := hex_ne1
      have hex_i : ∃ i : Fin 9, n.1.1.val.eval (c0Vec i) ≠ c0Vec i := by
        by_contra hnot_i
        have hfix : ∀ i : Fin 9, n.1.1.val.eval (c0Vec i) = c0Vec i :=
          fun i => Decidable.byContradiction fun hne => hnot_i ⟨i, hne⟩
        have hc0_basis :
            basisOct 0 = c0Vec 0 ∧
            basisOct 1 = c0Vec 1 ∧
            basisOct 2 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 3).xor (c0Vec 5))).xor (c0Vec 7) ∧
            basisOct 3 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 2).xor (c0Vec 5))).xor (c0Vec 6) ∧
            basisOct 4 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 2).xor (c0Vec 3))).xor (c0Vec 4) ∧
            basisOct 5 = ((c0Vec 2).xor (c0Vec 3)).xor ((c0Vec 5).xor (c0Vec 7)) ∧
            basisOct 6 = (((c0Vec 0).xor (c0Vec 1)).xor ((c0Vec 2).xor (c0Vec 6))).xor (c0Vec 7) ∧
            basisOct 7 = ((c0Vec 4).xor (c0Vec 5)).xor ((c0Vec 6).xor (c0Vec 7)) := by
          decide +kernel
        rcases hc0_basis with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
        have hfin8 : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
        have hm : n.1.1 = 1 := Units.ext (Mat8.ext_eval fun i => by
          rcases hfin8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [e0, hfix 0, Units.val_one, Mat8.one_val, Mat8.eval_id]
          · rw [e1, hfix 1, Units.val_one, Mat8.one_val, Mat8.eval_id]
          · rw [e2]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
          · rw [e3]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
          · rw [e4]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
          · rw [e5]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
          · rw [e6]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id]
          · rw [e7]; simp only [Mat8.eval_xor, hfix, Units.val_one, Mat8.one_val, Mat8.eval_id])
        exact hn_ne1 (G_fst_injective hm)
      obtain ⟨i, hi_ne⟩ := hex_i
      have hi_iso : isIso135 (c0Vec i) = true := (show ∀ j : Fin 9, isIso135 (c0Vec j) = true by decide) i
      obtain ⟨g, hg⟩ := G_trans_iso135 ⟨c0Vec i, hi_iso⟩
      have hg_ev : g.1.1.val.eval u0 = c0Vec i := congrArg Subtype.val hg
      have hn'N : g⁻¹ * n * g ∈ N := hN.conj_mem' n hnN g
      have hn'_notP1 : g⁻¹ * n * g ∉ P1 := by
        intro hmem
        have h1 := congrArg g.1.1.val.eval hmem
        rw [conj_eval_fst, hg_ev] at h1
        exact hi_ne h1
      have hNP1_top : N ⊔ P1 = ⊤ := isCoatom_P1.2 _ (lt_of_le_of_ne le_sup_right fun heq =>
        hn'_notP1 (by rw [heq]; exact (le_sup_left : N ≤ N ⊔ P1) hn'N))
      have hfac_NP1 : Factorizes N P1 := normal_sup_eq_top_factorizes hN hNP1_top
      -- N acts transitively on Iso135, so 135 ∣ Nat.card ↥N and N ≰ A1!
      have hN_trans : ∀ x : Iso135, ∃ nx : ↥N, actGIso nx.1 ⟨u0, by decide⟩ = x := by
        intro x
        obtain ⟨gx, hgx⟩ := G_trans_iso135 x
        obtain ⟨nx, hnxN, px, hpxP1, rfl⟩ := hfac_NP1 gx
        refine ⟨⟨nx, hnxN⟩, Subtype.ext ?_⟩
        have hgx' : (nx.1.1.val.mul px.1.1.val).eval u0 = x.1 := congrArg Subtype.val hgx
        rw [Mat8.eval_mul, hpxP1] at hgx'
        exact hgx'
      have hN_card135 : ∃ c : Nat, Nat.card ↥N = c * 135 := by
        let SN : Subgroup ↥N := P1.subgroupOf N
        have hSN : ∀ nx : ↥N, nx ∈ SN ↔ actGIso nx.1 ⟨u0, by decide⟩ = ⟨u0, by decide⟩ :=
          fun nx => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        have hc := (orbit_stab_card (fun (nx : ↥N) x => actGIso nx.1 x)
          (fun x => Subtype.ext (Mat8.eval_id x.1))
          (fun a b x => Subtype.ext (Mat8.eval_mul _ _ x.1))
          ⟨u0, by decide⟩ SN hSN hN_trans).2
        rw [card_Iso135] at hc
        exact ⟨Nat.card ↥SN, hc⟩
      have hN_not_le_A1 : ¬ (N ≤ A1) := by
        intro hle
        obtain ⟨n5, hn5⟩ := hN_trans ⟨Oct.ofNat 5, by decide⟩
        have h5_ev : n5.1.1.1.val.eval u0 = Oct.ofNat 5 := congrArg Subtype.val hn5
        have hu0_in : u0 ∈ c0List := by decide
        have h5_in := ((hle n5.2) u0).mp hu0_in
        rw [h5_ev] at h5_in
        exact absurd h5_in (by decide)
      have hNA1_top : N ⊔ A1 = ⊤ := isCoatom_A1.2 _ (lt_of_le_of_ne le_sup_right fun heq =>
        hN_not_le_A1 (le_sup_left.trans heq.symm.le))
      have hfac_NA1 : Factorizes N A1 := normal_sup_eq_top_factorizes hN hNA1_top
      have hprod_card := factorizes_card_eq hfac_NA1
      rw [card_A1, card_G] at hprod_card
      let NA_sub : Subgroup ↥A1 := N.subgroupOf A1
      have hNA_norm : NA_sub.Normal := ⟨fun m hm a => by
        change (a * m * a⁻¹).1 ∈ N
        exact hN.conj_mem m.1 hm a.1⟩
      rcases isSimple_A1.eq_bot_or_eq_top_of_normal NA_sub hNA_norm with hna_bot | hna_top
      · exfalso
        have hinf_bot : N ⊓ A1 = ⊥ := by
          rw [eq_bot_iff]; intro x ⟨hxN, hxA1⟩
          have hx_sub : (⟨x, hxA1⟩ : ↥A1) ∈ NA_sub := hxN
          rw [hna_bot, Subgroup.mem_bot] at hx_sub
          exact congrArg Subtype.val hx_sub
        rw [hinf_bot, Subgroup.card_bot] at hprod_card
        obtain ⟨c, hc⟩ := hN_card135
        omega
      · have hA1_le_N : A1 ≤ N := fun a ha => by
          have : (⟨a, ha⟩ : ↥A1) ∈ NA_sub := by rw [hna_top]; exact Subgroup.mem_top _
          exact this
        exact isCoatom_A1.2 _ (lt_of_le_of_ne hA1_le_N fun heq => hN_not_le_A1 heq.symm.le)

-- 5. Defining M = ![A1, P2, A2, P1] and Checking All Hypotheses & Cross Non-Factorizations
def A2 : Subgroup ↥G := A1.map sigmaEquiv.toMonoidHom
def P2 : Subgroup ↥G := P1.map sigmaEquiv.toMonoidHom

lemma sigmaEquiv_invol (g : ↥G) : sigmaEquiv (sigmaEquiv g) = g :=
  sigmaEquiv.left_inv g

lemma mem_map_sigma_iff (S : Subgroup ↥G) (g : ↥G) :
    g ∈ S.map sigmaEquiv.toMonoidHom ↔ sigmaEquiv g ∈ S := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    change sigmaEquiv (sigmaEquiv h) ∈ S
    rwa [sigmaEquiv_invol]
  · intro hg; exact ⟨sigmaEquiv g, hg, sigmaEquiv_invol g⟩

lemma mem_P2_iff (g : ↥G) : g ∈ P2 ↔ g.1.2.1.val.eval u1 = u1 := by
  rw [P2, mem_map_sigma_iff]
  change ((barMat.mul g.1.2.1.val).mul barMat).eval u0 = u0 ↔ g.1.2.1.val.eval u1 = u1
  rw [Mat8.eval_mul, Mat8.eval_mul, barMat_eval, barMat_eval]
  have hu0b : u0.bar = u1 := rfl
  rw [hu0b]
  constructor
  · intro h
    have hb := congrArg Oct.bar h
    rw [Oct.bar_bar, hu0b] at hb
    exact hb
  · intro h; rw [h]; rfl

lemma isCoatom_map_sigma {S : Subgroup ↥G} (hS : IsCoatom S) : IsCoatom (S.map sigmaEquiv.toMonoidHom) := by
  refine ⟨fun htop => hS.1 (eq_top_iff.mpr fun g _ => ?_), fun K hlt => ?_⟩
  · have : sigmaEquiv g ∈ S.map sigmaEquiv.toMonoidHom := by rw [htop]; exact Subgroup.mem_top _
    rwa [mem_map_sigma_iff, sigmaEquiv_invol] at this
  · have hle : S < K.map sigmaEquiv.toMonoidHom := by
      refine lt_of_le_of_ne (fun s hs => ?_) (fun heq => ?_)
      · rw [mem_map_sigma_iff]
        exact (le_of_lt hlt) ((mem_map_sigma_iff S (sigmaEquiv s)).mpr (by rwa [sigmaEquiv_invol]))
      · apply ne_of_lt hlt
        ext x
        rw [mem_map_sigma_iff, heq, mem_map_sigma_iff, sigmaEquiv_invol]
    have hK_top := hS.2 _ hle
    rw [eq_top_iff]; intro g _
    have : sigmaEquiv g ∈ K.map sigmaEquiv.toMonoidHom := by rw [hK_top]; exact Subgroup.mem_top _
    rwa [mem_map_sigma_iff, sigmaEquiv_invol] at this

lemma card_map_sigma (S : Subgroup ↥G) : Nat.card ↥(S.map sigmaEquiv.toMonoidHom) = Nat.card ↥S :=
  Nat.card_congr
    { toFun := fun ⟨g, hg⟩ => ⟨sigmaEquiv g, (mem_map_sigma_iff S g).mp hg⟩
      invFun := fun ⟨s, hs⟩ => ⟨sigmaEquiv s, (mem_map_sigma_iff S (sigmaEquiv s)).mpr (by rwa [sigmaEquiv_invol])⟩
      left_inv := fun ⟨g, _⟩ => Subtype.ext (sigmaEquiv_invol g)
      right_inv := fun ⟨s, _⟩ => Subtype.ext (sigmaEquiv_invol s) }

def Msub : Fin 4 → Subgroup ↥G
  | 0 => A1
  | 1 => P2
  | 2 => A2
  | 3 => P1

lemma Msub_coatom (i : Fin 4) : IsCoatom (Msub i) := by
  fin_cases i
  · exact isCoatom_A1
  · exact isCoatom_map_sigma isCoatom_P1
  · exact isCoatom_map_sigma isCoatom_A1
  · exact isCoatom_P1

-- Factorizes A1 P2 and Factorizes A2 P1!
def a1Mats2 : List Mat8 :=
  [(spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 2))).2.1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).2.1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 4))).2.1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 5))).2.1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 6))).2.1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 7))).2.1,
   (spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 8))).2.1]

set_option maxRecDepth 16384 in
private lemma a1_p2_cover :
    (allOct.filter isIso135).all (fun x =>
      (iterReach Mat8.eval a1Mats2 6 [u1]).any (· == x)) = true := by
  decide +kernel

theorem factorizes_A1_P2 : Factorizes A1 P2 := by
  let ms : List Mat8 := a1GenList.map (fun a => a.1.1.2.1.val)
  have hms : ms = a1Mats2 := rfl
  have hr : ∀ z ∈ iterReach Mat8.eval ms 6 [u1], ∃ a : ↥A1, a.1.1.2.1.val.eval u1 = z := by
    refine iterReach_closed Mat8.eval ms (fun z => ∃ a : ↥A1, a.1.1.2.1.val.eval u1 = z) ?_ 6 [u1] ?_
    · intro m hm x ⟨a, ha⟩
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨b * a, by change (b.1.1.2.1.val.mul a.1.1.2.1.val).eval u1 = _; rw [Mat8.eval_mul, ha]⟩
    · intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨1, Mat8.eval_id u1⟩
  intro g
  let z := g.1.2.1.val.eval u1
  have hz_iso : isIso135 z = true := by
    simp only [isIso135, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    refine ⟨fun h0 => ?_, by rw [g.2.2.1]; decide⟩
    have := Mat8.units_eval_injective g.1.2.1 (h0.trans (Mat8.eval_zero _).symm)
    exact absurd this (by decide)
  have hmem : z ∈ allOct.filter isIso135 := List.mem_filter.mpr ⟨mem_allOct z, hz_iso⟩
  have hany := List.all_eq_true.mp a1_p2_cover z hmem
  rw [List.any_eq_true] at hany
  obtain ⟨w, hwin, hwz⟩ := hany
  rw [beq_iff_eq.mp hwz, ← hms] at hwin
  obtain ⟨a, ha⟩ := hr z hwin
  refine ⟨a.1, a.2, a.1⁻¹ * g, ?_, by simp⟩
  rw [mem_P2_iff]
  change (a.1.1.2.1⁻¹.val.mul g.1.2.1.val).eval u1 = u1
  rw [Mat8.eval_mul, show g.1.2.1.val.eval u1 = z from rfl, ← ha, Mat8.units_eval_inv]

theorem factorizes_A2_P1 : Factorizes A2 P1 := by
  intro g
  obtain ⟨a, ha, p, hp, heq⟩ := factorizes_A1_P2 (sigmaEquiv g)
  refine ⟨sigmaEquiv a, (mem_map_sigma_iff A1 _).mpr (by rwa [sigmaEquiv_invol]),
          sigmaEquiv p, ?_, ?_⟩
  · have hp1 := (mem_map_sigma_iff P1 p).mp hp
    exact hp1
  · calc g = sigmaEquiv (sigmaEquiv g) := (sigmaEquiv_invol g).symm
      _ = sigmaEquiv (a * p) := by rw [heq]
      _ = sigmaEquiv a * sigmaEquiv p := map_mul sigmaEquiv a p

-- Non-Factorizations!
theorem not_factorizes_A1_P1 : ¬ Factorizes A1 P1 := by
  intro hf
  obtain ⟨a, ha, p, hp, heq⟩ := hf g0Elem
  have hev : g0Elem.1.1.val.eval u0 = Oct.ofNat 5 := by decide +kernel
  have hap : (a * p).1.1.val.eval u0 = a.1.1.val.eval u0 := by
    change (a.1.1.val.mul p.1.1.val).eval u0 = _
    rw [Mat8.eval_mul, hp]
  rw [heq, hap] at hev
  have hu0_in : u0 ∈ c0List := by decide
  have h5_in := (ha u0).mp hu0_in
  rw [hev] at h5_in
  exact absurd h5_in (by decide)

theorem not_factorizes_P2_A2 : ¬ Factorizes P2 A2 := by
  intro hf
  apply not_factorizes_A1_P1
  intro g
  obtain ⟨p, hp, a, ha, heq⟩ := hf (sigmaEquiv g)⁻¹
  have hp1 : sigmaEquiv p⁻¹ ∈ P1 := by
    rw [map_inv]
    exact P1.inv_mem ((mem_map_sigma_iff P1 p).mp hp)
  have ha1 : sigmaEquiv a⁻¹ ∈ A1 := by
    rw [map_inv]
    exact A1.inv_mem ((mem_map_sigma_iff A1 a).mp ha)
  refine ⟨sigmaEquiv a⁻¹, ha1, sigmaEquiv p⁻¹, hp1, ?_⟩
  have hinv := congrArg Inv.inv heq
  rw [inv_inv, mul_inv_rev] at hinv
  calc g = sigmaEquiv (sigmaEquiv g) := (sigmaEquiv_invol g).symm
    _ = sigmaEquiv (a⁻¹ * p⁻¹) := by rw [hinv]
    _ = sigmaEquiv a⁻¹ * sigmaEquiv p⁻¹ := map_mul sigmaEquiv _ _

theorem not_factorizes_P2_P1 : ¬ Factorizes P2 P1 := by
  intro hf
  have hcard := factorizes_card_eq hf
  have hcP2 : Nat.card ↥P2 = 1290240 := (card_map_sigma P1).trans card_P1
  rw [hcP2, card_P1, card_G] at hcard
  omega

def tInvElem : ↥G :=
  mkSpinElem ((c0Vec 0).xor (c0Vec 7)) ((c0Vec 1).xor (c0Vec 3)) (by decide +kernel) *
  mkSpinElem ((c0Vec 2).xor (c0Vec 4)) ((c0Vec 5).xor (c0Vec 8)) (by decide +kernel)

theorem not_factorizes_A1_A2 : ¬ Factorizes A1 A2 := by
  intro hf
  have hcard := factorizes_card_eq hf
  have hcA2 : Nat.card ↥A2 = 181440 := (card_map_sigma A1).trans card_A1
  rw [card_A1, hcA2, card_G] at hcard
  have h189 : Nat.card ↥(A1 ⊓ A2) = 189 := mo509580_card_eq_189 _ hcard
  let m1 := ((spinPairRaw ((c0Vec 0).xor (c0Vec 7)) ((c0Vec 1).xor (c0Vec 3))).1).mul
            ((spinPairRaw ((c0Vec 2).xor (c0Vec 4)) ((c0Vec 5).xor (c0Vec 8))).1)
  let m2 := (barMat.mul (((spinPairRaw ((c0Vec 0).xor (c0Vec 7)) ((c0Vec 1).xor (c0Vec 3))).2.1).mul
            ((spinPairRaw ((c0Vec 2).xor (c0Vec 4)) ((c0Vec 5).xor (c0Vec 8))).2.1))).mul barMat
  have ht_props :
      m1.mul m1 = Mat8.id ∧ m1 ≠ Mat8.id ∧
      (∀ i : Fin 9, m1.eval (c0Vec i) ∈ c0List) ∧
      (∀ i : Fin 9, m2.eval (c0Vec i) ∈ c0List) := by
    decide +kernel
  have ht_val1 : tInvElem.1.1.val = m1 := rfl
  have ht_val2 : (sigmaEquiv tInvElem).1.1.val = m2 := rfl
  have ht_sq : tInvElem * tInvElem = 1 :=
    G_fst_injective (Units.ext (by
      change (tInvElem.1.1.val.mul tInvElem.1.1.val) = Mat8.id
      rw [ht_val1]; exact ht_props.1))
  have ht_ne1 : tInvElem ≠ 1 := fun h1 =>
    ht_props.2.1 (by rw [← ht_val1, h1]; rfl)
  have ht_A1 : tInvElem ∈ A1 := by
    intro x; constructor
    · intro hx; obtain ⟨i, rfl⟩ := (mem_c0List_iff x).mp hx
      rw [ht_val1]; exact ht_props.2.2.1 i
    · intro hx
      have hinv_eq : tInvElem⁻¹ = tInvElem := inv_eq_of_mul_eq_one_right ht_sq
      have hx_inv : x = tInvElem.1.1.val.eval (tInvElem.1.1.val.eval x) := by
        have := (Mat8.units_eval_inv' tInvElem.1.1 x).symm
        have hval_inv : tInvElem.1.1⁻¹.val = tInvElem.1.1.val := by
          have hc := congrArg (fun g : ↥G => g.1.1.val) hinv_eq
          exact hc
        rwa [hval_inv] at this
      obtain ⟨i, hi⟩ := (mem_c0List_iff _).mp hx
      rw [hx_inv, ← hi, ht_val1]
      exact ht_props.2.2.1 i
  have ht_A2 : tInvElem ∈ A2 := by
    rw [A2, mem_map_sigma_iff]
    intro x; constructor
    · intro hx; obtain ⟨i, rfl⟩ := (mem_c0List_iff x).mp hx
      rw [ht_val2]; exact ht_props.2.2.2 i
    · intro hx
      have hsq_s : sigmaEquiv tInvElem * sigmaEquiv tInvElem = 1 := by
        rw [← map_mul, ht_sq, map_one]
      have hinv_eq : (sigmaEquiv tInvElem)⁻¹ = sigmaEquiv tInvElem := inv_eq_of_mul_eq_one_right hsq_s
      have hx_inv : x = (sigmaEquiv tInvElem).1.1.val.eval ((sigmaEquiv tInvElem).1.1.val.eval x) := by
        have := (Mat8.units_eval_inv' (sigmaEquiv tInvElem).1.1 x).symm
        have hval_inv : (sigmaEquiv tInvElem).1.1⁻¹.val = (sigmaEquiv tInvElem).1.1.val :=
          congrArg (fun g : ↥G => g.1.1.val) hinv_eq
        rwa [hval_inv] at this
      obtain ⟨i, hi⟩ := (mem_c0List_iff _).mp hx
      rw [hx_inv, ← hi, ht_val2]
      exact ht_props.2.2.2 i
  let tSub : ↥(A1 ⊓ A2) := ⟨tInvElem, ht_A1, ht_A2⟩
  have htSub_sq : tSub * tSub = 1 := Subtype.ext ht_sq
  have htSub_ne1 : tSub ≠ 1 := fun h => ht_ne1 (congrArg Subtype.val h)
  exact mo509580_card_ne_189_of_involution tSub htSub_sq htSub_ne1 h189

-- 6. Pairwise Non-Conjugacy!
lemma isConj'_symm {M N : Subgroup ↥G} (h : IsConj' M N) : IsConj' N M := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun x => ?_⟩
  have := hg (g * x * g⁻¹)
  simpa [mul_assoc] using this.symm

lemma isConj'_card_eq {M N : Subgroup ↥G} (h : IsConj' M N) : Nat.card ↥M = Nat.card ↥N := by
  obtain ⟨g, hg⟩ := h
  symm
  exact Nat.card_congr
    { toFun := fun ⟨n, hn⟩ => ⟨g⁻¹ * n * g, (hg n).mp hn⟩
      invFun := fun ⟨m, hm⟩ => ⟨g * m * g⁻¹, (hg (g * m * g⁻¹)).mpr (by simpa [mul_assoc] using hm)⟩
      left_inv := fun ⟨n, _⟩ => Subtype.ext (by group)
      right_inv := fun ⟨m, _⟩ => Subtype.ext (by group) }

theorem not_isConj_P1_P2 : ¬ IsConj' P1 P2 := by
  rintro ⟨g, hg⟩
  let x : ↥G := sigmaEquiv p12Gen0.1
  have hxP2 : x ∈ P2 := (mem_map_sigma_iff P1 x).mpr (by rw [sigmaEquiv_invol]; exact p12Gen0.2.1)
  have hx_conj : g⁻¹ * x * g ∈ P1 := (hg x).mp hxP2
  let z := g.1.1.val.eval u0
  have hz_iso : isIso135 z = true := (actGIso g ⟨u0, by decide⟩).2
  have hfix : x.1.1.val.eval z = z := by
    have h1 := congrArg g.1.1.val.eval hx_conj
    rw [conj_eval_fst] at h1
    exact h1
  have hx_val : x.1.1.val = (barMat.mul ((spinPairRaw (Oct.ofNat 36) (Oct.ofNat 76)).2.1)).mul barMat := rfl
  have hnofix : (allOct.filter isIso135).all (fun w =>
      ((barMat.mul ((spinPairRaw (Oct.ofNat 36) (Oct.ofNat 76)).2.1)).mul barMat).eval w != w) = true := by
    decide +kernel
  have hzw := List.all_eq_true.mp hnofix z (List.mem_filter.mpr ⟨mem_allOct z, hz_iso⟩)
  rw [hx_val] at hfix
  simp [hfix] at hzw

theorem not_isConj_A1_A2 : ¬ IsConj' A1 A2 := by
  rintro ⟨g, hg⟩
  let a_ord5 : ↥A1 :=
    a1Gen 2 (by decide) (by decide) * a1Gen 3 (by decide) (by decide) * a1Gen 4 (by decide) (by decide)
  let h5 : ↥G := sigmaEquiv a_ord5.1
  have hh5_A2 : h5 ∈ A2 := (mem_map_sigma_iff A1 h5).mpr (by rw [sigmaEquiv_invol]; exact a_ord5.2)
  have hh5_conj : g⁻¹ * h5 * g ∈ A1 := (hg h5).mp hh5_A2
  let m5 : Mat8 :=
    (barMat.mul ((((spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 2))).2.1).mul
                  ((spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 3))).2.1)).mul
                 ((spinPairRaw ((c0Vec 0).xor (c0Vec 1)) ((c0Vec 1).xor (c0Vec 4))).2.1))).mul barMat
  have hm5_val : h5.1.1.val = m5 := rfl
  have hm5_props :
      (((m5.mul m5).mul m5).mul m5).mul m5 = Mat8.id ∧
      (allOct.filter isIso135).all (fun z => m5.eval z != z) = true := by
    decide +kernel
  let f := m5.eval
  have hf5 : ∀ x : Oct, f (f (f (f (f x)))) = x := fun x => by
    change m5.eval (m5.eval (m5.eval (m5.eval (m5.eval x)))) = x
    rw [← Mat8.eval_mul, ← Mat8.eval_mul, ← Mat8.eval_mul, ← Mat8.eval_mul, hm5_props.1, Mat8.eval_id]
  let S9 : Finset Oct := (c0List.map g.1.1.val.eval).toFinset
  have hc0_nodup : c0List.Nodup := by decide
  have hS9_card : S9.card = 9 := by
    rw [List.toFinset_card_of_nodup (hc0_nodup.map (Mat8.units_eval_injective g.1.1)), List.length_map]
    decide
  have hS9_inv : ∀ z ∈ S9, f z ∈ S9 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have hgw := (hh5_conj w).mp hw
    have hmul_ev : g.1.1.val.eval ((g⁻¹ * h5 * g).1.1.val.eval w) = f (g.1.1.val.eval w) := by
      rw [conj_eval_fst, hm5_val]
    rw [← hmul_ev]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hgw, rfl⟩)
  have hS9_nofix : ∀ z ∈ S9, f z ≠ z := by
    intro z hz heq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨i, rfl⟩ := (mem_c0List_iff w).mp hw
    have hi_iso : isIso135 (c0Vec i) = true := (show ∀ j : Fin 9, isIso135 (c0Vec j) = true by decide) i
    have hgi_iso : isIso135 (g.1.1.val.eval (c0Vec i)) = true := (actGIso g ⟨c0Vec i, hi_iso⟩).2
    have hne := List.all_eq_true.mp hm5_props.2 _ (List.mem_filter.mpr ⟨mem_allOct _, hgi_iso⟩)
    simp [f] at heq
    simp [heq] at hne
  have hdvd := mo509580_five_dvd_card hf5 hS9_inv hS9_nofix
  rw [hS9_card] at hdvd
  omega

theorem Msub_not_conj (i j : Fin 4) (hij : i ≠ j) : ¬ IsConj' (Msub i) (Msub j) := by
  have hcA1 : Nat.card ↥A1 = 181440 := card_A1
  have hcA2 : Nat.card ↥A2 = 181440 := (card_map_sigma A1).trans card_A1
  have hcP1 : Nat.card ↥P1 = 1290240 := card_P1
  have hcP2 : Nat.card ↥P2 = 1290240 := (card_map_sigma P1).trans card_P1
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij)
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega
  · exact not_isConj_A1_A2
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega
  · exact fun hc => not_isConj_P1_P2 (isConj'_symm hc)
  · exact fun hc => not_isConj_A1_A2 (isConj'_symm hc)
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega
  · exact not_isConj_P1_P2
  · intro hc; have := isConj'_card_eq hc; dsimp [Msub] at this; omega

end MO509580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509580.main) := by
  intro hmain
  obtain ⟨i, hi, j, hj, hfac⟩ :=
    hmain ↥MO509580.G MO509580.isSimple_G MO509580.Msub MO509580.Msub_coatom
      MO509580.Msub_not_conj MO509580.factorizes_A1_P2 MO509580.factorizes_A2_P1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact MO509580.not_factorizes_A1_A2 hfac
  · exact MO509580.not_factorizes_A1_P1 hfac
  · exact MO509580.not_factorizes_P2_A2 hfac
  · exact MO509580.not_factorizes_P2_P1 hfac
