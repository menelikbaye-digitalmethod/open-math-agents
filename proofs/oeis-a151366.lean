import OMAStatements.S_oeis_a151366

/-!
# OEIS A151366: quadrant walks returning to the origin

Proof via the 6-element reflection orbit sum giving 6 * a(n) = (lEval lB6 * S ^ n).coeff (0, 0)
in Z[x^(+-1), y^(+-1)], followed by an explicit integer creative-telescoping certificate.
-/

namespace OMA.P151366

open OMA.S_oeis_a151366 AddMonoidAlgebra

abbrev LPoly := AddMonoidAlgebra ℤ (ℤ × ℤ)
abbrev LList := List ((ℤ × ℤ) × ℤ)

def ltPair (a b : ℤ × ℤ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

theorem eq_of_not_ltPair {a b : ℤ × ℤ} (h1 : ltPair a b = false) (h2 : ltPair b a = false) :
    a = b := by
  simp only [ltPair, decide_eq_false_iff_not] at h1 h2
  ext <;> omega

def lMergeAux (x : (ℤ × ℤ) × ℤ) (xs : LList) (go : LList → LList) : LList → LList
  | [] => x :: xs
  | y :: ys =>
    if ltPair x.1 y.1 then x :: go (y :: ys)
    else if ltPair y.1 x.1 then y :: lMergeAux x xs go ys
    else
      let s := x.2 + y.2
      if s = 0 then go ys else (x.1, s) :: go ys

def lMerge : LList → LList → LList
  | [], ys => ys
  | x :: xs, ys => lMergeAux x xs (lMerge xs) ys

def mergePairs : List LList → List LList
  | [] => []
  | [x] => [x]
  | x :: y :: rest => lMerge x y :: mergePairs rest

def mergeAll : ℕ → List LList → LList
  | 0, xss => xss.flatten
  | n + 1, xss =>
    match xss with
    | [] => []
    | [x] => x
    | _ => mergeAll n (mergePairs xss)

def lCanon (l : LList) : LList :=
  mergeAll l.length (l.map fun kv => if kv.2 = 0 then [] else [kv])

def lAdd (a b : LList) : LList := lCanon (a ++ b)

def lScale (c : ℤ) (a : LList) : LList :=
  lCanon (a.map fun kv => (kv.1, c * kv.2))

def lMul (a b : LList) : LList :=
  lCanon (a.flatMap fun kv1 => b.map fun kv2 =>
    ((kv1.1.1 + kv2.1.1, kv1.1.2 + kv2.1.2), kv1.2 * kv2.2))

def lDx (a : LList) : LList :=
  lCanon (a.map fun kv => (kv.1, kv.1.1 * kv.2))

def lDy (a : LList) : LList :=
  lCanon (a.map fun kv => (kv.1, kv.1.2 * kv.2))

noncomputable def lEval (l : LList) : LPoly :=
  (l.map fun kv => single kv.1 kv.2).sum

theorem lEval_nil : lEval [] = 0 := rfl

theorem lEval_cons (kv : (ℤ × ℤ) × ℤ) (l : LList) :
    lEval (kv :: l) = single kv.1 kv.2 + lEval l := by
  simp [lEval]

theorem lEval_append (a b : LList) : lEval (a ++ b) = lEval a + lEval b := by
  simp [lEval]

theorem lEval_flatten (xss : List LList) :
    lEval xss.flatten = (xss.map lEval).sum := by
  induction xss with
  | nil => simp [lEval]
  | cons x xs ih => simp [lEval_append, ih]

theorem lEval_lMergeAux (x : (ℤ × ℤ) × ℤ) (xs : LList) (go : LList → LList)
    (hgo : ∀ l, lEval (go l) = lEval xs + lEval l) (ys : LList) :
    lEval (lMergeAux x xs go ys) = single x.1 x.2 + lEval xs + lEval ys := by
  induction ys with
  | nil => simp [lMergeAux, lEval_cons, lEval_nil]
  | cons y ys ih =>
    simp only [lMergeAux]
    split_ifs with h1 h2 hs
    · rw [lEval_cons, hgo (y :: ys)]; abel
    · rw [lEval_cons, lEval_cons, ih]; abel
    · have heq : x.1 = y.1 := eq_of_not_ltPair (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2)
      rw [hgo ys, lEval_cons]
      have h0 : single x.1 x.2 + single y.1 y.2 = 0 := by
        rw [← heq, ← single_add, hs, single_zero]
      rw [show single x.1 x.2 + lEval xs + (single y.1 y.2 + lEval ys) =
        (single x.1 x.2 + single y.1 y.2) + (lEval xs + lEval ys) by abel, h0, zero_add]
    · have heq : x.1 = y.1 := eq_of_not_ltPair (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2)
      rw [lEval_cons, hgo ys, lEval_cons]
      have hadd : single x.1 (x.2 + y.2) = single x.1 x.2 + single y.1 y.2 := by
        rw [← heq, ← single_add]
      rw [hadd]
      abel

theorem lEval_lMerge (xs ys : LList) : lEval (lMerge xs ys) = lEval xs + lEval ys := by
  induction xs generalizing ys with
  | nil => simp [lMerge, lEval_nil]
  | cons x xs ih =>
    rw [lMerge, lEval_lMergeAux x xs (lMerge xs) ih ys, lEval_cons]

theorem lEval_mergePairs (xss : List LList) :
    (mergePairs xss |>.map lEval).sum = (xss.map lEval).sum := by
  fun_induction mergePairs xss with
  | case1 => simp
  | case2 x => simp
  | case3 x y rest ih =>
    simp only [List.map_cons, List.sum_cons, lEval_lMerge, ih, add_assoc]

theorem lEval_mergeAll (n : ℕ) (xss : List LList) :
    lEval (mergeAll n xss) = (xss.map lEval).sum := by
  induction n generalizing xss with
  | zero => exact lEval_flatten xss
  | succ n ih =>
    cases xss with
    | nil => simp [mergeAll, lEval]
    | cons x xs =>
      cases xs with
      | nil => simp [mergeAll]
      | cons y rest =>
        simp only [mergeAll]
        rw [ih, lEval_mergePairs]

theorem lEval_lCanon (l : LList) : lEval (lCanon l) = lEval l := by
  unfold lCanon
  rw [lEval_mergeAll]
  induction l with
  | nil => simp [lEval]
  | cons kv t ih =>
    simp only [List.map_cons, List.sum_cons, lEval_cons]
    rw [ih]
    split_ifs with h0
    · simp [h0, lEval_nil]
    · simp [lEval_cons, lEval_nil]

theorem lEval_lAdd (a b : LList) : lEval (lAdd a b) = lEval a + lEval b := by
  unfold lAdd
  rw [lEval_lCanon, lEval_append]

theorem lEval_lScale (c : ℤ) (a : LList) :
    lEval (lScale c a) = single (0, 0) c * lEval a := by
  unfold lScale
  rw [lEval_lCanon]
  induction a with
  | nil => simp [lEval]
  | cons kv t ih =>
    simp only [List.map_cons, lEval_cons, mul_add]
    rw [ih, single_mul_single, show ((0 : ℤ), (0 : ℤ)) + kv.1 = kv.1 by ext <;> simp]

theorem lEval_lMul (a b : LList) : lEval (lMul a b) = lEval a * lEval b := by
  unfold lMul
  rw [lEval_lCanon]
  have hrow : ∀ (kv1 : (ℤ × ℤ) × ℤ) (bs : LList),
      lEval (bs.map fun kv2 => ((kv1.1.1 + kv2.1.1, kv1.1.2 + kv2.1.2), kv1.2 * kv2.2)) =
      single kv1.1 kv1.2 * lEval bs := by
    intro kv1 bs
    induction bs with
    | nil => simp [lEval]
    | cons kv2 t2 ih2 =>
      simp only [List.map_cons, lEval_cons, mul_add]
      rw [ih2, single_mul_single]
      rfl
  induction a with
  | nil => simp [lEval]
  | cons kv1 t1 ih1 =>
    simp only [List.flatMap_cons, lEval_append, lEval_cons, add_mul, hrow, ih1]

noncomputable def dx (f : LPoly) : LPoly :=
  f.coeff.sum fun k v => single k (k.1 * v)

noncomputable def dy (f : LPoly) : LPoly :=
  f.coeff.sum fun k v => single k (k.2 * v)

theorem lpoly_ext {f g : LPoly} (h : ∀ p, f.coeff p = g.coeff p) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

theorem dx_apply (f : LPoly) (p : ℤ × ℤ) : (dx f).coeff p = p.1 * f.coeff p := by
  unfold dx
  have hg : ∀ g : (ℤ × ℤ) →₀ ℤ, (g.sum fun k v => single k (k.1 * v)).coeff p = p.1 * g p := by
    intro g
    induction g using Finsupp.induction with
    | zero => simp [coeff_zero]
    | single_add a b g _ _ ih =>
      rw [Finsupp.sum_add_index' (by intro; simp) (by intro k x y; rw [mul_add, single_add])]
      rw [Finsupp.sum_single_index (by simp)]
      rw [coeff_add, coeff_single]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ih]
      split_ifs with h
      · subst h; ring
      · ring
  exact hg f.coeff

theorem dy_apply (f : LPoly) (p : ℤ × ℤ) : (dy f).coeff p = p.2 * f.coeff p := by
  unfold dy
  have hg : ∀ g : (ℤ × ℤ) →₀ ℤ, (g.sum fun k v => single k (k.2 * v)).coeff p = p.2 * g p := by
    intro g
    induction g using Finsupp.induction with
    | zero => simp [coeff_zero]
    | single_add a b g _ _ ih =>
      rw [Finsupp.sum_add_index' (by intro; simp) (by intro k x y; rw [mul_add, single_add])]
      rw [Finsupp.sum_single_index (by simp)]
      rw [coeff_add, coeff_single]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ih]
      split_ifs with h
      · subst h; ring
      · ring
  exact hg f.coeff

theorem dx_add (f g : LPoly) : dx (f + g) = dx f + dx g := by
  apply lpoly_ext; intro p; simp [dx_apply, coeff_add, mul_add]

theorem dy_add (f g : LPoly) : dy (f + g) = dy f + dy g := by
  apply lpoly_ext; intro p; simp [dy_apply, coeff_add, mul_add]

theorem dx_smul (r : ℤ) (f : LPoly) : dx (r • f) = r • dx f := by
  apply lpoly_ext; intro p
  simp only [dx_apply, coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem dy_smul (r : ℤ) (f : LPoly) : dy (r • f) = r • dy f := by
  apply lpoly_ext; intro p
  simp only [dy_apply, coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem dx_single (a : ℤ × ℤ) (u : ℤ) : dx (single a u) = single a (a.1 * u) := by
  apply lpoly_ext; intro p
  rw [dx_apply, coeff_single, coeff_single]
  simp only [Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · ring

theorem dy_single (a : ℤ × ℤ) (u : ℤ) : dy (single a u) = single a (a.2 * u) := by
  apply lpoly_ext; intro p
  rw [dy_apply, coeff_single, coeff_single]
  simp only [Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · ring

theorem dx_mul (f g : LPoly) : dx (f * g) = dx f * g + f * dx g := by
  induction f using AddMonoidAlgebra.induction_on with
  | of a =>
    change dx (single (Multiplicative.toAdd a) 1 * g) =
      dx (single (Multiplicative.toAdd a) 1) * g + single (Multiplicative.toAdd a) 1 * dx g
    set m := Multiplicative.toAdd a
    induction g using AddMonoidAlgebra.induction_on with
    | of b =>
      change dx (single m 1 * single (Multiplicative.toAdd b) 1) =
        dx (single m 1) * single (Multiplicative.toAdd b) 1 +
          single m 1 * dx (single (Multiplicative.toAdd b) 1)
      rw [single_mul_single, dx_single, dx_single, dx_single, single_mul_single, single_mul_single,
        ← single_add]
      simp [Prod.fst_add]
    | add x y ihx ihy =>
      simp only [mul_add, dx_add, ihx, ihy]; abel
    | smul r x ih =>
      rw [mul_smul_comm, dx_smul, ih, mul_smul_comm, dx_smul, mul_smul_comm, smul_add]
  | add x y ihx ihy =>
    simp only [add_mul, dx_add, ihx, ihy]; abel
  | smul r x ih =>
    rw [smul_mul_assoc, dx_smul, ih, dx_smul, smul_mul_assoc, smul_mul_assoc, smul_add]

theorem dy_mul (f g : LPoly) : dy (f * g) = dy f * g + f * dy g := by
  induction f using AddMonoidAlgebra.induction_on with
  | of a =>
    change dy (single (Multiplicative.toAdd a) 1 * g) =
      dy (single (Multiplicative.toAdd a) 1) * g + single (Multiplicative.toAdd a) 1 * dy g
    set m := Multiplicative.toAdd a
    induction g using AddMonoidAlgebra.induction_on with
    | of b =>
      change dy (single m 1 * single (Multiplicative.toAdd b) 1) =
        dy (single m 1) * single (Multiplicative.toAdd b) 1 +
          single m 1 * dy (single (Multiplicative.toAdd b) 1)
      rw [single_mul_single, dy_single, dy_single, dy_single, single_mul_single, single_mul_single,
        ← single_add]
      simp [Prod.snd_add]
    | add x y ihx ihy =>
      simp only [mul_add, dy_add, ihx, ihy]; abel
    | smul r x ih =>
      rw [mul_smul_comm, dy_smul, ih, mul_smul_comm, dy_smul, mul_smul_comm, smul_add]
  | add x y ihx ihy =>
    simp only [add_mul, dy_add, ihx, ihy]; abel
  | smul r x ih =>
    rw [smul_mul_assoc, dy_smul, ih, dy_smul, smul_mul_assoc, smul_mul_assoc, smul_add]

theorem dx_pow (f : LPoly) (m : ℕ) :
    dx (f ^ (m + 1)) = single (0, 0) ((m : ℤ) + 1) * f ^ m * dx f := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one]
    have h1 : single ((0 : ℤ), (0 : ℤ)) 1 = (1 : LPoly) := one_def.symm
    rw [h1, one_mul]
  | succ m ih =>
    rw [pow_succ, dx_mul, ih]
    have h1 : single (0, 0) ((m : ℤ) + 1) * f ^ m * dx f * f =
        single (0, 0) ((m : ℤ) + 1) * f ^ (m + 1) * dx f := by
      rw [pow_succ]; ring
    have hadd : single ((0 : ℤ), (0 : ℤ)) (((m + 1 : ℕ) : ℤ) + 1) =
        single (0, 0) ((m : ℤ) + 1) + 1 := by
      have h1' : (1 : LPoly) = single ((0 : ℤ), (0 : ℤ)) 1 := one_def
      push_cast
      rw [h1', ← single_add]
    rw [h1, hadd, add_mul, add_mul, one_mul]

theorem dy_pow (f : LPoly) (m : ℕ) :
    dy (f ^ (m + 1)) = single (0, 0) ((m : ℤ) + 1) * f ^ m * dy f := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one]
    have h1 : single ((0 : ℤ), (0 : ℤ)) 1 = (1 : LPoly) := one_def.symm
    rw [h1, one_mul]
  | succ m ih =>
    rw [pow_succ, dy_mul, ih]
    have h1 : single (0, 0) ((m : ℤ) + 1) * f ^ m * dy f * f =
        single (0, 0) ((m : ℤ) + 1) * f ^ (m + 1) * dy f := by
      rw [pow_succ]; ring
    have hadd : single ((0 : ℤ), (0 : ℤ)) (((m + 1 : ℕ) : ℤ) + 1) =
        single (0, 0) ((m : ℤ) + 1) + 1 := by
      have h1' : (1 : LPoly) = single ((0 : ℤ), (0 : ℤ)) 1 := one_def
      push_cast
      rw [h1', ← single_add]
    rw [h1, hadd, add_mul, add_mul, one_mul]

theorem dx_C (c : ℤ) : dx (single (0, 0) c) = 0 := by
  rw [dx_single]; simp

theorem dy_C (c : ℤ) : dy (single (0, 0) c) = 0 := by
  rw [dy_single]; simp

theorem lEval_lDx (a : LList) : lEval (lDx a) = dx (lEval a) := by
  unfold lDx
  rw [lEval_lCanon]
  induction a with
  | nil => apply lpoly_ext; intro p; simp [lEval, dx_apply, coeff_zero]
  | cons kv t ih =>
    simp only [List.map_cons, lEval_cons, dx_add, ih, dx_single]

theorem lEval_lDy (a : LList) : lEval (lDy a) = dy (lEval a) := by
  unfold lDy
  rw [lEval_lCanon]
  induction a with
  | nil => apply lpoly_ext; intro p; simp [lEval, dy_apply, coeff_zero]
  | cons kv t ih =>
    simp only [List.map_cons, lEval_cons, dy_add, ih, dy_single]

theorem lEval_eq_of_canon {a b : LList} (h : lCanon a = lCanon b) : lEval a = lEval b := by
  rw [← lEval_lCanon a, ← lEval_lCanon b, h]

def lS : LList := [((-1, 0), 1), ((-1, 1), 1), ((0, -1), 1), ((0, 1), 1), ((1, -1), 1), ((1, 0), 1)]
def lB : LList := [((0, 0), 1), ((1, -2), -1), ((-2, 1), -1), ((-3, 0), 1), ((0, -3), 1), ((-2, -2), -1)]
def lB6 : LList := [((-4, 2), -1), ((-3, 0), 2), ((-3, 3), 2), ((-2, -2), -1), ((-2, 1), -2), ((-2, 4), -1), ((-1, -1), -2), ((-1, 2), -2), ((0, -3), 2), ((0, 0), 6), ((0, 3), 2), ((1, -2), -2), ((1, 1), -2), ((2, -4), -1), ((2, -1), -2), ((2, 2), -1), ((3, -3), 2), ((3, 0), 2), ((4, -2), -1)]
def lF0 : LList := [((-6, 1), -1), ((-6, 2), -1), ((-6, 3), 1), ((-6, 4), 1), ((-5, -1), -1), ((-5, 0), -12), ((-5, 1), -16), ((-5, 2), -2), ((-5, 3), 8), ((-5, 4), -4), ((-5, 5), -7), ((-4, -2), -1), ((-4, -1), -13), ((-4, 0), -8), ((-4, 1), 14), ((-4, 2), 32), ((-4, 3), 11), ((-4, 4), -7), ((-4, 5), -12), ((-4, 6), 4), ((-3, -3), 10), ((-3, -2), 6), ((-3, -1), 3), ((-3, 0), 36), ((-3, 1), 30), ((-3, 2), 82), ((-3, 3), -9), ((-3, 4), -24), ((-3, 5), -6), ((-3, 6), 12), ((-2, -4), 11), ((-2, -3), -4), ((-2, -1), -13), ((-2, 0), -4), ((-2, 1), 57), ((-2, 2), -31), ((-2, 3), -50), ((-2, 4), -28), ((-2, 5), 8), ((-2, 6), 12), ((-1, -5), 3), ((-1, -4), -4), ((-1, -3), 13), ((-1, -2), 10), ((-1, -1), 46), ((-1, 0), 120), ((-1, 1), 38), ((-1, 2), -36), ((-1, 3), -10), ((-1, 4), -8), ((-1, 5), 18), ((-1, 6), 4), ((0, -5), -6), ((0, -4), -13), ((0, -3), 14), ((0, -2), 13), ((0, -1), 54), ((0, 0), 136), ((0, 1), 14), ((0, 2), -9), ((0, 3), -16), ((0, 4), 13), ((0, 5), 6), ((1, -6), -4), ((1, -5), -18), ((1, -4), 8), ((1, -3), 4), ((1, -2), 104), ((1, -1), 90), ((1, 0), 20), ((1, 1), 26), ((1, 2), -14), ((1, 3), -13), ((1, 4), 4), ((1, 5), -3), ((2, -6), -12), ((2, -5), -8), ((2, -4), 24), ((2, -3), 98), ((2, -2), 31), ((2, -1), 47), ((2, 0), 8), ((2, 1), 11), ((2, 3), 4), ((2, 4), -11), ((3, -6), -12), ((3, -5), 6), ((3, -4), 16), ((3, -3), 31), ((3, -2), 6), ((3, -1), -32), ((3, 0), -36), ((3, 1), -3), ((3, 2), -6), ((3, 3), -10), ((4, -6), -4), ((4, -5), 6), ((4, -4), 11), ((4, -3), -17), ((4, -2), -36), ((4, -1), -14), ((4, 0), 8), ((4, 1), 13), ((4, 2), 1), ((5, -5), 1), ((5, -4), -4), ((5, -3), -8), ((5, -2), 2), ((5, -1), 16), ((5, 0), 12), ((5, 1), 1), ((6, -4), -1), ((6, -3), -1), ((6, -2), 1), ((6, -1), 1)]
def lF1 : LList := [((-5, 5), -2), ((-4, 0), -3), ((-4, 4), 2), ((-4, 5), -4), ((-4, 6), 1), ((-3, -1), 2), ((-3, 0), 2), ((-3, 3), 40), ((-3, 4), 1), ((-3, 5), -4), ((-3, 6), 3), ((-2, -4), 3), ((-2, -3), -3), ((-2, -1), 18), ((-2, 0), 1), ((-2, 2), 30), ((-2, 3), 44), ((-2, 4), -22), ((-2, 5), -2), ((-2, 6), 3), ((-1, -5), 1), ((-1, -4), -2), ((-1, -3), -16), ((-1, -2), 1), ((-1, -1), -38), ((-1, 0), -88), ((-1, 1), -2), ((-1, 2), 35), ((-1, 3), -14), ((-1, 4), -23), ((-1, 5), 1), ((-1, 6), 1), ((0, -4), -3), ((0, -3), 3), ((0, -2), 36), ((0, -1), -54), ((0, 0), -68), ((0, 1), 14), ((0, 2), 4), ((0, 3), -5), ((0, 4), 3), ((1, -6), -1), ((1, -5), -1), ((1, -4), 23), ((1, -3), 14), ((1, -2), 35), ((1, 0), 18), ((1, 1), 2), ((1, 2), -1), ((1, 3), 16), ((1, 4), 2), ((1, 5), -1), ((2, -6), -3), ((2, -5), 2), ((2, -4), 20), ((2, -3), -2), ((2, 0), -3), ((2, 1), -16), ((2, 3), 3), ((2, 4), -3), ((3, -6), -3), ((3, -5), 4), ((3, -4), -1), ((3, 0), -2), ((3, 1), -2), ((4, -6), -1), ((4, -5), 2), ((4, 0), 3)]
def lG0 : LList := lF0.map fun kv => ((kv.1.2, kv.1.1), kv.2)
def lG1 : LList := lF1.map fun kv => ((kv.1.2, kv.1.1), kv.2)

def lS2 : LList := lMul lS lS
def lS3 : LList := lMul lS2 lS
def lDxS : LList := lDx lS
def lDyS : LList := lDy lS
def lBS0 : LList := lB6
def lBS1 : LList := lMul lB6 lS
def lBS2 : LList := lMul lB6 lS2
def lBS3 : LList := lMul lB6 lS3

def lT2 : LList := lAdd lBS3 (lAdd (lScale (-1) lBS2) (lAdd (lScale (-24) lBS1) (lScale (-36) lBS0)))
def lT1 : LList := lAdd (lScale 7 lBS3) (lAdd lBS2 (lAdd (lScale 12 lBS1) (lScale 108 lBS0)))
def lT0 : LList := lAdd (lScale 12 lBS3) (lAdd (lScale 12 lBS1) (lScale (-72) lBS0))

def lLHS0 : LList := lAdd (lMul (lAdd (lDx lF0) (lDy lG0)) lS) (lScale (-2) (lAdd (lMul lF0 lDxS) (lMul lG0 lDyS)))
def lLHS1 : LList := lAdd (lMul (lAdd (lDx lF1) (lDy lG1)) lS) (lAdd (lAdd (lMul lF0 lDxS) (lMul lG0 lDyS)) (lScale (-2) (lAdd (lMul lF1 lDxS) (lMul lG1 lDyS))))
def lLHS2 : LList := lAdd (lMul lF1 lDxS) (lMul lG1 lDyS)

set_option maxRecDepth 65536 in
theorem h_id0 : lEval lLHS0 = lEval lT0 := lEval_eq_of_canon (by decide)
set_option maxRecDepth 65536 in
theorem h_id1 : lEval lLHS1 = lEval lT1 := lEval_eq_of_canon (by decide)
set_option maxRecDepth 65536 in
theorem h_id2 : lEval lLHS2 = lEval lT2 := lEval_eq_of_canon (by decide)

/-! ## Walk counts and 6-element reflection principle -/

abbrev IsQuad {n : ℕ} (w : Fin n → Fin 6) : Prop :=
  ∀ m ≤ n, 0 ≤ (pos w m).1 ∧ 0 ≤ (pos w m).2

noncomputable def q (n : ℕ) (p : ℤ × ℤ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin 6 => IsQuad w ∧ pos w n = p).card

theorem q_zero_origin : q 0 (0, 0) = 1 := by
  unfold q
  have : (Finset.univ.filter fun w : Fin 0 → Fin 6 => IsQuad w ∧ pos w 0 = (0, 0)) = Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨fun m hm => ?_, by ext <;> simp [pos]⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    simp [pos]
  rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

theorem q_origin (n : ℕ) : q n (0, 0) = a n := by
  rfl

theorem step_bounds (d : Fin 6) :
    -1 ≤ (step d).1 ∧ (step d).1 ≤ 1 ∧ -1 ≤ (step d).2 ∧ (step d).2 ≤ 1 := by
  fin_cases d <;> norm_num [step]

theorem pos_le_n {n : ℕ} (w : Fin n → Fin 6) (m : ℕ) :
    (pos w m).1 ≤ n ∧ (pos w m).2 ≤ n := by
  unfold pos
  set s := Finset.univ.filter (fun i : Fin n => i.val < m)
  have h1 : (∑ i ∈ s, step (w i)).1 = ∑ i ∈ s, (step (w i)).1 := Prod.fst_sum
  have h2 : (∑ i ∈ s, step (w i)).2 = ∑ i ∈ s, (step (w i)).2 := Prod.snd_sum
  have hb1 : ∑ i ∈ s, (step (w i)).1 ≤ ∑ _i ∈ s, (1 : ℤ) :=
    Finset.sum_le_sum fun i _ => (step_bounds (w i)).2.1
  have hb2 : ∑ i ∈ s, (step (w i)).2 ≤ ∑ _i ∈ s, (1 : ℤ) :=
    Finset.sum_le_sum fun i _ => (step_bounds (w i)).2.2.2
  have hc : (s.card : ℤ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hb1 hb2
  rw [← h1] at hb1
  rw [← h2] at hb2
  omega

theorem q_eq_zero_of_out {n : ℕ} {p : ℤ × ℤ}
    (h : ¬(0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n)) : q n p = 0 := by
  unfold q
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro w _ ⟨hw, rfl⟩
  have h0 := hw n le_rfl
  have hl := pos_le_n w n
  omega

theorem pos_snoc_le {n : ℕ} (w : Fin n → Fin 6) (d : Fin 6) {m : ℕ} (hm : m ≤ n) :
    pos (Fin.snoc w d) m = pos w m := by
  unfold pos
  have hset : Finset.univ.filter (fun i : Fin (n + 1) => i.val < m) =
      (Finset.univ.filter (fun i : Fin n => i.val < m)).image Fin.castSucc := by
    ext i
    induction i using Fin.lastCases with
    | last => simp; omega
    | cast j => simp
  rw [hset, Finset.sum_image (by intro a _ b _ hab; exact Fin.castSucc_inj.mp hab)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem pos_snoc_succ {n : ℕ} (w : Fin n → Fin 6) (d : Fin 6) :
    pos (Fin.snoc w d) (n + 1) = pos w n + step d := by
  unfold pos
  have h1 : Finset.univ.filter (fun i : Fin (n + 1) => i.val < n + 1) = Finset.univ := by
    ext i; exact ⟨fun _ => Finset.mem_univ i, fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩⟩
  have h2 : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; exact ⟨fun _ => Finset.mem_univ i, fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩⟩
  rw [h1, h2, Fin.sum_univ_castSucc]
  simp

theorem q_succ (n : ℕ) (p : ℤ × ℤ) (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    q (n + 1) p = ∑ d : Fin 6, q n (p - step d) := by
  classical
  unfold q
  have hl : (Finset.univ.filter fun w : Fin (n + 1) → Fin 6 => IsQuad w ∧ pos w (n + 1) = p).card =
      Fintype.card {w : Fin (n + 1) → Fin 6 // IsQuad w ∧ pos w (n + 1) = p} :=
    (Fintype.card_subtype _).symm
  have hr : (∑ d : Fin 6, (Finset.univ.filter fun w' : Fin n → Fin 6 => IsQuad w' ∧ pos w' n = p - step d).card) =
      Fintype.card (Σ d : Fin 6, {w' : Fin n → Fin 6 // IsQuad w' ∧ pos w' n = p - step d}) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun d _ => (Fintype.card_subtype _).symm
  rw [hl, hr]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨w, hw1, hw2⟩ =>
        ⟨w (Fin.last n), ⟨fun i => w (Fin.castSucc i), ?_, ?_⟩⟩
      invFun := fun ⟨d, ⟨w', hw1, hw2⟩⟩ => ⟨Fin.snoc w' d, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro m hm
    have hsnoc : Fin.snoc (fun i => w (Fin.castSucc i)) (w (Fin.last n)) = w := by
      ext i; induction i using Fin.lastCases <;> simp
    have hpos := pos_snoc_le (fun i => w (Fin.castSucc i)) (w (Fin.last n)) hm
    rw [hsnoc] at hpos
    rw [← hpos]
    exact hw1 m (by omega)
  · have hsnoc : Fin.snoc (fun i => w (Fin.castSucc i)) (w (Fin.last n)) = w := by
      ext i; induction i using Fin.lastCases <;> simp
    have hpos := pos_snoc_succ (fun i => w (Fin.castSucc i)) (w (Fin.last n))
    rw [hsnoc, hw2] at hpos
    exact eq_sub_of_add_eq hpos.symm
  · intro m hm
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · rw [pos_snoc_le w' d (by omega)]
      exact hw1 m (by omega)
    · rw [pos_snoc_succ w' d, hw2, sub_add_cancel]
      exact hp
  · rw [pos_snoc_succ w' d, hw2, sub_add_cancel]
  · intro ⟨w, _, _⟩
    ext i
    induction i using Fin.lastCases <;> simp
  · rintro ⟨d, ⟨w', _, _⟩⟩
    ext <;> simp

noncomputable def walkPoly (n : ℕ) : LPoly :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    single ((i : ℤ), (j : ℤ)) (q n ((i : ℤ), (j : ℤ)) : ℤ)

theorem walkPoly_apply (n : ℕ) (p : ℤ × ℤ) : (walkPoly n).coeff p = (q n p : ℤ) := by
  unfold walkPoly
  simp only [coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases hp : 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n
  · obtain ⟨i, hi, hi_eq⟩ : ∃ i : ℕ, i ∈ Finset.range (n + 1) ∧ (i : ℤ) = p.1 :=
      ⟨p.1.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    obtain ⟨j, hj, hj_eq⟩ : ∃ j : ℕ, j ∈ Finset.range (n + 1) ∧ (j : ℤ) = p.2 :=
      ⟨p.2.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hi_eq, hj_eq]
      · intro j' _ hj'
        have : ((i : ℤ), (j' : ℤ)) ≠ p := by intro h; apply hj'; have := congrArg Prod.snd h; omega
        simp [this]
      · intro h; exact absurd hj h
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      have : ((i' : ℤ), (j' : ℤ)) ≠ p := by intro h; apply hi'; have := congrArg Prod.fst h; omega
      simp [this]
    · intro h; exact absurd hi h
  · rw [q_eq_zero_of_out hp]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : ((i : ℤ), (j : ℤ)) ≠ p := by intro h; apply hp; rw [← h]; omega
    simp [this]

theorem single_one_mul_apply (a : ℤ × ℤ) (f : LPoly) (p : ℤ × ℤ) :
    (single a (1 : ℤ) * f).coeff p = f.coeff (p - a) := by
  induction f using AddMonoidAlgebra.induction_on with
  | of b =>
    change (single a (1 : ℤ) * single (Multiplicative.toAdd b) (1 : ℤ)).coeff p =
      (single (Multiplicative.toAdd b) (1 : ℤ)).coeff (p - a)
    rw [single_mul_single, one_mul, coeff_single, coeff_single]
    simp only [Finsupp.single_apply]
    have : (a + Multiplicative.toAdd b = p) ↔ (Multiplicative.toAdd b = p - a) := by
      constructor <;> intro h <;> ext <;>
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢ <;> omega
    simp [this]
  | add x y ihx ihy =>
    rw [mul_add, coeff_add, coeff_add, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add,
      Pi.add_apply, ihx, ihy]
  | smul r x ih =>
    rw [mul_smul_comm, coeff_smul, coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.coe_smul, Pi.smul_apply, ih]

noncomputable def S : LPoly := lEval lS
noncomputable def xy : LPoly := single ((1 : ℤ), (1 : ℤ)) (1 : ℤ)

theorem S_eq_sum : S = ∑ d : Fin 6, single (step d) (1 : ℤ) := by
  rw [Fin.sum_univ_six]
  simp only [S, lEval, lS, step, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp [add_assoc]

theorem S_mul_apply (f : LPoly) (p : ℤ × ℤ) :
    (S * f).coeff p = ∑ d : Fin 6, f.coeff (p - step d) := by
  rw [S_eq_sum, Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun d _ => single_one_mul_apply (step d) f p

theorem walkPoly_zero : walkPoly 0 = 1 := by
  apply lpoly_ext
  intro p
  rw [walkPoly_apply]
  have hz : (0 : ℤ × ℤ) = (0, 0) := rfl
  by_cases h : p = (0, 0)
  · subst h; rw [q_zero_origin, one_def, hz, coeff_single]; simp
  · rw [q_eq_zero_of_out (by intro ⟨h1, h2, h3, h4⟩; apply h; ext <;> omega)]
    rw [one_def, hz, coeff_single]
    simp [Ne.symm h]

noncomputable def Bx (n : ℕ) : LPoly :=
  ∑ i ∈ Finset.Icc 1 (n + 2),
    single ((i : ℤ), 0) ((q n ((i : ℤ) - 1, 0) + q n ((i : ℤ) - 2, 0) : ℕ) : ℤ)

noncomputable def By (n : ℕ) : LPoly :=
  ∑ j ∈ Finset.Icc 1 (n + 2),
    single (0, (j : ℤ)) ((q n (0, (j : ℤ) - 1) + q n (0, (j : ℤ) - 2) : ℕ) : ℤ)

theorem Bx_apply (n : ℕ) (p : ℤ × ℤ) :
    (Bx n).coeff p = if 1 ≤ p.1 ∧ p.2 = 0 then (q n (p.1 - 1, 0) + q n (p.1 - 2, 0) : ℕ) else 0 := by
  unfold Bx
  simp only [coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with hp
  · by_cases hle : p.1 ≤ n + 2
    · obtain ⟨i, hi, hi_eq⟩ : ∃ i ∈ Finset.Icc 1 (n + 2), (i : ℤ) = p.1 :=
        ⟨p.1.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [Finset.sum_eq_single i]
      · simp [Prod.ext_iff, hi_eq, hp.2]
      · intro i' _ hi'
        have : ((i' : ℤ), (0 : ℤ)) ≠ p := by intro h; apply hi'; have := congrArg Prod.fst h; omega
        simp [this]
      · intro h; exact absurd hi h
    · have h0 : q n (p.1 - 1, 0) = 0 ∧ q n (p.1 - 2, 0) = 0 :=
        ⟨q_eq_zero_of_out (by omega), q_eq_zero_of_out (by omega)⟩
      rw [h0.1, h0.2]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_Icc.mp hi
      have : ((i : ℤ), (0 : ℤ)) ≠ p := by intro h; apply hle; rw [← h]; omega
      simp [this]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_Icc.mp hi
    have : ((i : ℤ), (0 : ℤ)) ≠ p := by intro h; apply hp; rw [← h]; exact ⟨by omega, rfl⟩
    simp [this]

theorem By_apply (n : ℕ) (p : ℤ × ℤ) :
    (By n).coeff p = if p.1 = 0 ∧ 1 ≤ p.2 then (q n (0, p.2 - 1) + q n (0, p.2 - 2) : ℕ) else 0 := by
  unfold By
  simp only [coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with hp
  · by_cases hle : p.2 ≤ n + 2
    · obtain ⟨j, hj, hj_eq⟩ : ∃ j ∈ Finset.Icc 1 (n + 2), (j : ℤ) = p.2 :=
        ⟨p.2.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [Finset.sum_eq_single j]
      · simp [Prod.ext_iff, hj_eq, hp.1]
      · intro j' _ hj'
        have : ((0 : ℤ), (j' : ℤ)) ≠ p := by intro h; apply hj'; have := congrArg Prod.snd h; omega
        simp [this]
      · intro h; exact absurd hj h
    · have h0 : q n (0, p.2 - 1) = 0 ∧ q n (0, p.2 - 2) = 0 :=
        ⟨q_eq_zero_of_out (by omega), q_eq_zero_of_out (by omega)⟩
      rw [h0.1, h0.2]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      have : ((0 : ℤ), (j : ℤ)) ≠ p := by intro h; apply hle; rw [← h]; omega
      simp [this]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    have : ((0 : ℤ), (j : ℤ)) ≠ p := by intro h; apply hp; rw [← h]; exact ⟨rfl, by omega⟩
    simp [this]

theorem xy_mul_walkPoly_succ (n : ℕ) :
    xy * walkPoly (n + 1) = S * (xy * walkPoly n) - Bx n - By n := by
  apply lpoly_ext
  intro p
  simp only [coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
  rw [xy, single_one_mul_apply, walkPoly_apply, S_mul_apply, Bx_apply, By_apply]
  simp_rw [single_one_mul_apply, walkPoly_apply]
  by_cases h1 : 1 ≤ p.1 ∧ 1 ≤ p.2
  · split_ifs <;> try omega
    simp only [Nat.cast_zero, sub_zero]
    rw [q_succ n (p - (1, 1)) (by simp [Prod.fst_sub, Prod.snd_sub]; omega), Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have heq : p - (1, 1) - step d = p - step d - (1, 1) := by ext <;> simp <;> ring
    rw [heq]
  · have hq0 : q (n + 1) (p - (1, 1)) = 0 := q_eq_zero_of_out (by simp [Prod.fst_sub, Prod.snd_sub]; omega)
    rw [hq0, Nat.cast_zero, Fin.sum_univ_six]
    simp only [step, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases hx : 1 ≤ p.1 ∧ p.2 = 0
    · split_ifs <;> try omega
      have hz0 : q n (p - (-1, 0) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
      have hz1 : q n (p - (-1, 1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
      have hz3 : q n (p - (0, 1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
      have hz5 : q n (p - (1, 0) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
      have he2 : p - (0, -1) - (1, 1) = (p.1 - 1, 0) := by ext <;> (simp; try omega)
      have he4 : p - (1, -1) - (1, 1) = (p.1 - 2, 0) := by ext <;> (simp; try omega)
      rw [hz0, hz1, hz3, hz5, he2, he4]
      push_cast; ring
    · by_cases hy : p.1 = 0 ∧ 1 ≤ p.2
      · split_ifs <;> try omega
        have hz2 : q n (p - (0, -1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz3 : q n (p - (0, 1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz4 : q n (p - (1, -1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz5 : q n (p - (1, 0) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have he0 : p - (-1, 0) - (1, 1) = (0, p.2 - 1) := by ext <;> (simp; try omega)
        have he1 : p - (-1, 1) - (1, 1) = (0, p.2 - 2) := by ext <;> (simp; try omega)
        rw [hz2, hz3, hz4, hz5, he0, he1]
        push_cast; ring
      · split_ifs <;> try omega
        have hneg : p.1 < 0 ∨ p.2 < 0 ∨ (p.1 = 0 ∧ p.2 = 0) := by omega
        have hz0 : q n (p - (-1, 0) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz1 : q n (p - (-1, 1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz2 : q n (p - (0, -1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz3 : q n (p - (0, 1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz4 : q n (p - (1, -1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        have hz5 : q n (p - (1, 0) - (1, 1)) = 0 := q_eq_zero_of_out (by simp; omega)
        rw [hz0, hz1, hz2, hz3, hz4, hz5]
        simp

def mkEquiv (f g : ℤ × ℤ → ℤ × ℤ) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hfadd : ∀ x y, f (x + y) = f x + f y) : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun := f
  invFun := g
  left_inv := hgf
  right_inv := hfg
  map_add' := hfadd

def g0E : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
  mkEquiv (fun p => p) (fun p => p) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

def g1E : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
  mkEquiv (fun p => (p.1 + p.2, -p.2)) (fun p => (p.1 + p.2, -p.2))
    (fun p => by ext <;> simp) (fun p => by ext <;> simp)
    (fun x y => by ext <;> (simp [Prod.fst_add, Prod.snd_add]; try ring))

def g2E : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
  mkEquiv (fun p => (-p.1, p.1 + p.2)) (fun p => (-p.1, p.1 + p.2))
    (fun p => by ext <;> simp) (fun p => by ext <;> simp)
    (fun x y => by ext <;> (simp [Prod.fst_add, Prod.snd_add]; try ring))

def g3E : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
  mkEquiv (fun p => (p.2, -p.1 - p.2)) (fun p => (-p.1 - p.2, p.1))
    (fun p => by ext <;> (simp; try ring)) (fun p => by ext <;> (simp; try ring))
    (fun x y => by ext <;> (simp [Prod.fst_add, Prod.snd_add]; try ring))

def g4E : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
  mkEquiv (fun p => (-p.1 - p.2, p.1)) (fun p => (p.2, -p.1 - p.2))
    (fun p => by ext <;> (simp; try ring)) (fun p => by ext <;> (simp; try ring))
    (fun x y => by ext <;> (simp [Prod.fst_add, Prod.snd_add]; try ring))

def g5E : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
  mkEquiv (fun p => (-p.2, -p.1)) (fun p => (-p.2, -p.1))
    (fun p => by ext <;> simp) (fun p => by ext <;> simp)
    (fun x y => by ext <;> (simp [Prod.fst_add, Prod.snd_add]; try ring))

def rotE : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
  mkEquiv (fun p => (-p.2, p.1 + p.2)) (fun p => (p.1 + p.2, -p.1))
    (fun p => by ext <;> (simp; try ring)) (fun p => by ext <;> (simp; try ring))
    (fun x y => by ext <;> (simp [Prod.fst_add, Prod.snd_add]; try ring))

noncomputable def mapE (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) : LPoly →+* LPoly :=
  AddMonoidAlgebra.mapDomainRingHom ℤ e.toAddMonoidHom

theorem mapE_single (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (p : ℤ × ℤ) (c : ℤ) :
    mapE e (single p c) = single (e p) c := by
  simp [mapE, AddMonoidAlgebra.mapDomainRingHom_apply]

theorem mapE_apply (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (f : LPoly) (p : ℤ × ℤ) :
    (mapE e f).coeff p = f.coeff (e.symm p) := by
  simp only [mapE, AddMonoidAlgebra.mapDomainRingHom_apply, coeff_mapDomain]
  exact Finsupp.mapDomain_equiv_apply (f := e.toEquiv) f.coeff p

theorem mapE_lEval (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (l : LList) :
    mapE e (lEval l) = lEval (l.map fun kv => (e kv.1, kv.2)) := by
  induction l with
  | nil => simp [lEval]
  | cons kv t ih => simp only [lEval_cons, map_add, mapE_single, ih, List.map_cons]

theorem mapE_S (e : (ℤ × ℤ) ≃+ (ℤ × ℤ))
    (h : lCanon (lS.map fun kv => (e kv.1, kv.2)) = lCanon lS) :
    mapE e S = S := by
  rw [S, mapE_lEval]
  exact lEval_eq_of_canon h

theorem g0_S : mapE g0E S = S := mapE_S g0E (by decide)
theorem g1_S : mapE g1E S = S := mapE_S g1E (by decide)
theorem g2_S : mapE g2E S = S := mapE_S g2E (by decide)
theorem g3_S : mapE g3E S = S := mapE_S g3E (by decide)
theorem g4_S : mapE g4E S = S := mapE_S g4E (by decide)
theorem g5_S : mapE g5E S = S := mapE_S g5E (by decide)
theorem rotE_S : mapE rotE S = S := mapE_S rotE (by decide)

noncomputable def alt6 (f : LPoly) : LPoly :=
  mapE g0E f - mapE g1E f - mapE g2E f + mapE g3E f + mapE g4E f - mapE g5E f

theorem alt6_add (f g : LPoly) : alt6 (f + g) = alt6 f + alt6 g := by
  simp only [alt6, map_add]; ring

theorem alt6_sub (f g : LPoly) : alt6 (f - g) = alt6 f - alt6 g := by
  simp only [alt6, map_sub]; ring

theorem alt6_S_mul (f : LPoly) : alt6 (S * f) = S * alt6 f := by
  simp only [alt6, map_mul, g0_S, g1_S, g2_S, g3_S, g4_S, g5_S]
  ring

theorem alt6_Bx (n : ℕ) : alt6 (Bx n) = 0 := by
  unfold Bx
  have hlin : ∀ (s : Finset ℕ) (F : ℕ → LPoly), alt6 (∑ i ∈ s, F i) = ∑ i ∈ s, alt6 (F i) := by
    intro s F
    induction s using Finset.induction with
    | empty => simp [alt6]
    | insert a s ha ih => rw [Finset.sum_insert ha, alt6_add, ih, Finset.sum_insert ha]
  rw [hlin]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [alt6, mapE_single, g0E, g1E, g2E, g3E, g4E, g5E, mkEquiv]
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, neg_zero, add_zero, sub_zero]
  abel

theorem alt6_By (n : ℕ) : alt6 (By n) = 0 := by
  unfold By
  have hlin : ∀ (s : Finset ℕ) (F : ℕ → LPoly), alt6 (∑ j ∈ s, F j) = ∑ j ∈ s, alt6 (F j) := by
    intro s F
    induction s using Finset.induction with
    | empty => simp [alt6]
    | insert a s ha ih => rw [Finset.sum_insert ha, alt6_add, ih, Finset.sum_insert ha]
  rw [hlin]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [alt6, mapE_single, g0E, g1E, g2E, g3E, g4E, g5E, mkEquiv]
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, neg_zero, zero_add, zero_sub]
  abel

theorem alt6_xy_eq_B : alt6 xy = xy * lEval lB := by
  have h1 : alt6 xy = lEval [(g0E (1, 1), 1), (g1E (1, 1), -1), (g2E (1, 1), -1),
      (g3E (1, 1), 1), (g4E (1, 1), 1), (g5E (1, 1), -1)] := by
    simp [alt6, xy, mapE_single, lEval, single_neg]
    ring
  rw [h1]
  have h2 : xy * lEval lB = lEval (lMul [((1, 1), 1)] lB) := by
    rw [lEval_lMul]; simp [xy, lEval]
  rw [h2]
  exact lEval_eq_of_canon (by decide)

theorem alt6_walk (n : ℕ) : alt6 (xy * walkPoly n) = S ^ n * (xy * lEval lB) := by
  induction n with
  | zero =>
    rw [walkPoly_zero, mul_one, pow_zero, one_mul, alt6_xy_eq_B]
  | succ n ih =>
    rw [xy_mul_walkPoly_succ, alt6_sub, alt6_sub, alt6_Bx, alt6_By, sub_zero, sub_zero,
      alt6_S_mul, ih, pow_succ']
    ring

theorem a_eq_B_coeff (n : ℕ) : (a n : ℤ) = (lEval lB * S ^ n).coeff (0, 0) := by
  have h1 : (a n : ℤ) = (xy * walkPoly n).coeff (1, 1) := by
    rw [← q_origin, xy, single_one_mul_apply, walkPoly_apply,
      show ((1 : ℤ), (1 : ℤ)) - (1, 1) = (0, 0) by ext <;> simp]
  have h2 : (alt6 (xy * walkPoly n)).coeff (1, 1) = (xy * walkPoly n).coeff (1, 1) := by
    simp only [alt6, coeff_add, coeff_sub, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply,
      Pi.sub_apply, mapE_apply, single_one_mul_apply, xy, walkPoly_apply]
    have h0 : g0E.symm (1, 1) = (1, 1) := rfl
    have h1' : g1E.symm (1, 1) = (2, -1) := rfl
    have h2' : g2E.symm (1, 1) = (-1, 2) := rfl
    have h3' : g3E.symm (1, 1) = (-2, 1) := rfl
    have h4' : g4E.symm (1, 1) = (1, -2) := rfl
    have h5' : g5E.symm (1, 1) = (-1, -1) := rfl
    rw [h0, h1', h2', h3', h4', h5']
    have z1 : q n ((2, -1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp)
    have z2 : q n ((-1, 2) - (1, 1)) = 0 := q_eq_zero_of_out (by simp)
    have z3 : q n ((-2, 1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp)
    have z4 : q n ((1, -2) - (1, 1)) = 0 := q_eq_zero_of_out (by simp)
    have z5 : q n ((-1, -1) - (1, 1)) = 0 := q_eq_zero_of_out (by simp)
    rw [z1, z2, z3, z4, z5]
    simp
  have h3 : (S ^ n * (xy * lEval lB)).coeff (1, 1) = (lEval lB * S ^ n).coeff (0, 0) := by
    have heq : S ^ n * (xy * lEval lB) = xy * (lEval lB * S ^ n) := by ring
    rw [heq, xy, single_one_mul_apply, show ((1 : ℤ), (1 : ℤ)) - (1, 1) = (0, 0) by ext <;> simp]
  rw [h1, ← h2, alt6_walk, h3]

theorem rot_sum_B :
    lEval lB + mapE rotE (lEval lB) + mapE rotE (mapE rotE (lEval lB)) +
      mapE rotE (mapE rotE (mapE rotE (lEval lB))) +
      mapE rotE (mapE rotE (mapE rotE (mapE rotE (lEval lB)))) +
      mapE rotE (mapE rotE (mapE rotE (mapE rotE (mapE rotE (lEval lB))))) =
      lEval lB6 := by
  simp only [mapE_lEval, ← lEval_append]
  exact lEval_eq_of_canon (by decide)

theorem six_a_eq_B6_coeff (n : ℕ) : 6 * (a n : ℤ) = (lEval lB6 * S ^ n).coeff (0, 0) := by
  have hrot : ∀ f : LPoly, (mapE rotE f).coeff (0, 0) = f.coeff (0, 0) := by
    intro f
    rw [mapE_apply]
    rfl
  have hk : ∀ k : ℕ, (lEval lB * S ^ n).coeff (0, 0) =
      ((mapE rotE)^[k] (lEval lB) * S ^ n).coeff (0, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← hrot ((mapE rotE)^[k] (lEval lB) * S ^ n)]
      simp only [map_mul, map_pow, rotE_S]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at h0 h1 h2 h3 h4 h5
  rw [a_eq_B_coeff, ← rot_sum_B]
  simp only [add_mul, coeff_add, Finsupp.coe_add, Pi.add_apply]
  linarith

end OMA.P151366

theorem OMA.solution : type_of% @OMA.S_oeis_a151366.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn1 : m + 3 - 1 = m + 2 := rfl
  have hn2 : m + 3 - 2 = m + 1 := rfl
  have hn3 : m + 3 - 3 = m := rfl
  rw [hn1, hn2, hn3]
  refine (Int.mul_eq_zero.mp ?_).resolve_left (by decide : (6 : ℤ) ≠ 0)
  have ha3 := OMA.P151366.six_a_eq_B6_coeff (m + 3)
  have ha2 := OMA.P151366.six_a_eq_B6_coeff (m + 2)
  have ha1 := OMA.P151366.six_a_eq_B6_coeff (m + 1)
  have ha0 := OMA.P151366.six_a_eq_B6_coeff m
  set F0 := OMA.P151366.lEval OMA.P151366.lF0
  set F1 := OMA.P151366.lEval OMA.P151366.lF1
  set G0 := OMA.P151366.lEval OMA.P151366.lG0
  set G1 := OMA.P151366.lEval OMA.P151366.lG1
  set S := OMA.P151366.S
  have C_cast : ∀ k : ℤ, AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) k = (k : OMA.P151366.LPoly) := by
    intro k
    have h1 : (1 : OMA.P151366.LPoly) = AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) 1 :=
      AddMonoidAlgebra.one_def
    induction k using Int.induction_on with
    | zero => simp [AddMonoidAlgebra.single_zero]
    | succ a ih =>
      rw [Int.cast_add, Int.cast_one, ← ih, h1, ← AddMonoidAlgebra.single_add]
    | pred a ih =>
      rw [Int.cast_sub, Int.cast_one, ← ih, h1, ← AddMonoidAlgebra.single_sub]
  have C_apply : ∀ (k : ℤ) (f : OMA.P151366.LPoly) (p : ℤ × ℤ),
      ((k : OMA.P151366.LPoly) * f).coeff p = k * f.coeff p := by
    intro k f p
    rw [← C_cast k]
    induction f using AddMonoidAlgebra.induction_on with
    | of b =>
      set m0 := Multiplicative.toAdd b
      change (AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) k * AddMonoidAlgebra.single m0 1).coeff p =
        k * (AddMonoidAlgebra.single m0 1).coeff p
      rw [AddMonoidAlgebra.single_mul_single, show ((0 : ℤ), (0 : ℤ)) + m0 = m0 by ext <;> simp,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      split_ifs <;> ring
    | add x y ihx ihy =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
        Pi.add_apply, Finsupp.coe_add, Pi.add_apply, ihx, ihy, mul_add]
    | smul r x ih =>
      rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
        Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_smul, Pi.smul_apply, ih]
      ring
  set M : OMA.P151366.LPoly := (m : OMA.P151366.LPoly)
  set P : OMA.P151366.LPoly := (F0 + (M + 3) * F1) * S ^ (m + 1)
  set Q : OMA.P151366.LPoly := (G0 + (M + 3) * G1) * S ^ (m + 1)
  have hzero : (OMA.P151366.dx P + OMA.P151366.dy Q).coeff (0, 0) = 0 := by
    simp [AddMonoidAlgebra.coeff_add, OMA.P151366.dx_apply, OMA.P151366.dy_apply]
  have hdxP : OMA.P151366.dx P =
      ((OMA.P151366.dx F0 + (M + 3) * OMA.P151366.dx F1) * S +
        (M + 1) * (F0 + (M + 3) * F1) * OMA.P151366.dx S) * S ^ m := by
    dsimp [P]
    rw [OMA.P151366.dx_mul, OMA.P151366.dx_add, OMA.P151366.dx_mul]
    have hm3 : ((M + 3 : OMA.P151366.LPoly)) = AddMonoidAlgebra.single (0, 0) ((m : ℤ) + 3) := by
      rw [C_cast]; push_cast; rfl
    have hm1 : ((M + 1 : OMA.P151366.LPoly)) = AddMonoidAlgebra.single (0, 0) ((m : ℤ) + 1) := by
      rw [C_cast]; push_cast; rfl
    rw [hm3, OMA.P151366.dx_C, zero_mul, zero_add, OMA.P151366.dx_pow, ← hm3, ← hm1, pow_succ S m]
    ring
  have hdyQ : OMA.P151366.dy Q =
      ((OMA.P151366.dy G0 + (M + 3) * OMA.P151366.dy G1) * S +
        (M + 1) * (G0 + (M + 3) * G1) * OMA.P151366.dy S) * S ^ m := by
    dsimp [Q]
    rw [OMA.P151366.dy_mul, OMA.P151366.dy_add, OMA.P151366.dy_mul]
    have hm3 : ((M + 3 : OMA.P151366.LPoly)) = AddMonoidAlgebra.single (0, 0) ((m : ℤ) + 3) := by
      rw [C_cast]; push_cast; rfl
    have hm1 : ((M + 1 : OMA.P151366.LPoly)) = AddMonoidAlgebra.single (0, 0) ((m : ℤ) + 1) := by
      rw [C_cast]; push_cast; rfl
    rw [hm3, OMA.P151366.dy_C, zero_mul, zero_add, OMA.P151366.dy_pow, ← hm3, ← hm1, pow_succ S m]
    ring
  set B6 := OMA.P151366.lEval OMA.P151366.lB6
  have hid : OMA.P151366.dx P + OMA.P151366.dy Q =
      ((((((m : ℤ) + 3 + 4) * ((m : ℤ) + 3 + 3) : ℤ) : OMA.P151366.LPoly) * (B6 * S ^ (m + 3))) -
       ((((m : ℤ) + 3) * ((m : ℤ) + 3 - 1) : ℤ) : OMA.P151366.LPoly) * (B6 * S ^ (m + 2)) -
       (((12 * (2 * ((m : ℤ) + 3) + 1) * ((m : ℤ) + 3 - 1) : ℤ) : OMA.P151366.LPoly) * (B6 * S ^ (m + 1))) -
       (((36 * ((m : ℤ) + 3 - 1) * ((m : ℤ) + 3 - 2) : ℤ) : OMA.P151366.LPoly) * (B6 * S ^ m))) := by
    have i0 := OMA.P151366.h_id0
    have i1 := OMA.P151366.h_id1
    have i2 := OMA.P151366.h_id2
    simp only [OMA.P151366.lLHS0, OMA.P151366.lLHS1, OMA.P151366.lLHS2,
      OMA.P151366.lT0, OMA.P151366.lT1, OMA.P151366.lT2,
      OMA.P151366.lBS0, OMA.P151366.lBS1, OMA.P151366.lBS2, OMA.P151366.lBS3,
      OMA.P151366.lS2, OMA.P151366.lS3, OMA.P151366.lDxS, OMA.P151366.lDyS,
      OMA.P151366.lEval_lAdd, OMA.P151366.lEval_lMul, OMA.P151366.lEval_lScale,
      OMA.P151366.lEval_lDx, OMA.P151366.lEval_lDy, C_cast] at i0 i1 i2
    have hS_def : OMA.P151366.lEval OMA.P151366.lS = S := rfl
    have hB6_def : OMA.P151366.lEval OMA.P151366.lB6 = B6 := rfl
    rw [hS_def, hB6_def] at i0 i1 i2
    push_cast at i0 i1 i2
    rw [hdxP, hdyQ]
    have hpow1 : S ^ (m + 1) = S * S ^ m := pow_succ' S m
    have hpow2 : S ^ (m + 2) = S * S * S ^ m := by rw [pow_succ' S (m + 1), hpow1]; ring
    have hpow3 : S ^ (m + 3) = S * S * S * S ^ m := by rw [pow_succ' S (m + 2), hpow2]; ring
    rw [hpow1, hpow2, hpow3]
    push_cast
    linear_combination (i0 + (M + 3) * i1 + (M + 3) ^ 2 * i2) * S ^ m
  have hval := congrArg (fun f : OMA.P151366.LPoly => f.coeff (0, 0)) hid
  rw [hzero] at hval
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, C_apply] at hval
  rw [← ha3, ← ha2, ← ha1, ← ha0] at hval
  push_cast at hval ⊢
  linarith
