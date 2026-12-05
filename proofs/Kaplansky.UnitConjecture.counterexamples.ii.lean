import FormalConjectures.Wikipedia.Kaplansky

namespace Gdm
open Kaplansky

abbrev K := ℤ × ℤ × ℤ × Fin 4
def gA : PromislowGroup := PresentedGroup.of (0 : Fin 2)
def gB : PromislowGroup := PresentedGroup.of (1 : Fin 2)
def gX := gA ^ 2
def gY := gB ^ 2
def gZ := (gA * gB) ^ 2
def rep (i : Fin 4) : PromislowGroup := if i = 0 then 1 else if i = 1 then gA else if i = 2 then gB else gA * gB
def nrm (m n k : ℤ) := gX ^ m * gY ^ n * gZ ^ k
def wrd (p : K) := nrm p.1 p.2.1 p.2.2.1 * rep p.2.2.2

lemma flip {G : Type*} [Group G] (a x : G) (h : a⁻¹ * x * a * x = 1) : SemiconjBy a x x⁻¹ := by
  have h2 : SemiconjBy a⁻¹ x x⁻¹ := eq_mul_inv_iff_mul_eq.mpr (mul_eq_one_iff_eq_inv.mp h)
  simpa using h2.inv_inv_symm

lemma aY : SemiconjBy gA gY gY⁻¹ := by
  apply flip
  have h := PresentedGroup.one_of_mem (rels := {
    (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 0,
    (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 })
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simpa [map_mul, map_inv, gA, gY, gB, PresentedGroup.of, pow_two, mul_assoc] using h

lemma bX : SemiconjBy gB gX gX⁻¹ := by
  apply flip
  have h := PresentedGroup.one_of_mem (rels := {
    (FreeGroup.of (1 : Fin 2))⁻¹ * FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 0,
    (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 1 })
    (Set.mem_insert _ _)
  simpa [map_mul, map_inv, gA, gX, gB, PresentedGroup.of, pow_two, mul_assoc] using h

lemma xyC : Commute gX gY := by
  have h := bX.inv_right.mul_left bX
  simpa [gY, pow_two] using (show Commute gX (gB * gB) from h.symm)

lemma aZ : SemiconjBy gA gZ gZ⁻¹ := by
  have ha : gA⁻¹ * gY * gA = gY⁻¹ := by
    rw [show gA⁻¹ * gY = gY⁻¹ * gA⁻¹ by simpa only [inv_inv] using aY.inv_right.inv_symm_left.eq]; group
  have h : gZ * gA * gZ = gA := calc
    _ = gA * gB * gA * (gB * gX) * gB * gA * gB := by dsimp [gZ, gX]; simp only [pow_two]; group
    _ = gA * gB * gA * (gX⁻¹ * gB) * gB * gA * gB := by rw [bX.eq]
    _ = gA * gB * (gA⁻¹ * gY * gA) * gB := by dsimp [gX, gY]; simp only [pow_two]; group
    _ = gA * gB * gY⁻¹ * gB := by rw [ha]
    _ = gA := by dsimp [gY]; group
  simpa [SemiconjBy, mul_assoc] using congrArg (gZ⁻¹ * ·) h

lemma bZ : SemiconjBy gB gZ gZ⁻¹ := by
  simpa using (show SemiconjBy gA⁻¹ gZ gZ⁻¹ by simpa using aZ.inv_right.inv_symm_left).mul_left
    (show Commute (gA * gB) gZ from Commute.self_pow _ 2)

lemma xzC : Commute gX gZ := by simpa only [gX, pow_two, Commute, SemiconjBy, inv_inv] using (aZ.inv_right.mul_left aZ).eq
lemma yzC : Commute gY gZ := by simpa only [gY, pow_two, Commute, SemiconjBy, inv_inv] using (bZ.inv_right.mul_left bZ).eq

def coc (i j : Fin 4) : K :=
  if i = 0 then (0, 0, 0, j) else if j = 0 then (0, 0, 0, i) else
  if i = 1 then if j = 1 then (1, 0, 0, 0) else if j = 2 then (0, 0, 0, 3) else (1, 0, 0, 2)
  else if i = 2 then if j = 1 then (-1, 1, -1, 3) else if j = 2 then (0, 1, 0, 0) else (-1, 0, -1, 1)
  else if j = 1 then (0, -1, 1, 2) else if j = 2 then (0, -1, 0, 1) else (0, 0, 1, 0)

def sX (i : Fin 4) : ℤ := if i = 0 ∨ i = 1 then 1 else -1
def sY (i : Fin 4) : ℤ := if i = 0 ∨ i = 2 then 1 else -1
def sZ (i : Fin 4) : ℤ := if i = 0 ∨ i = 3 then 1 else -1

def kMul (p q : K) : K :=
  let c := coc p.2.2.2 q.2.2.2
  (p.1 + sX p.2.2.2 * q.1 + c.1, p.2.1 + sY p.2.2.2 * q.2.1 + c.2.1, p.2.2.1 + sZ p.2.2.2 * q.2.2.1 + c.2.2.1, c.2.2.2)

lemma wrd_mul (p q : K) : wrd (kMul p q) = wrd p * wrd q := by
  have ba : gB * gA = gX⁻¹ * gY * gZ⁻¹ * (gA * gB) := calc
    _ = (gB * gX) * gA⁻¹ := by dsimp [gX]; group
    _ = gX⁻¹ * gB * gA⁻¹ := by rw [bX.eq]
    _ = _ := by dsimp [gY, gZ]; simp only [pow_two]; group
  have bab : gB * (gA * gB) = gX⁻¹ * gZ⁻¹ * gA := calc
    _ = (gX⁻¹ * gY * gZ⁻¹) * (gA * gY) := by rw [← mul_assoc, ba]; dsimp [gY]; simp only [pow_two]; group
    _ = (gX⁻¹ * gY * gZ⁻¹) * (gY⁻¹ * gA) := by rw [aY.eq]
    _ = _ := by rw [show gX⁻¹ * gY * gZ⁻¹ = gX⁻¹ * (gY * gZ⁻¹) by group, yzC.inv_right.eq]; group
  have aba : (gA * gB) * gA = gY⁻¹ * gZ * gB := Eq.symm <| calc
    gY⁻¹ * gZ * gB = gY⁻¹ * gA * gB * (gA * gY) := by dsimp [gZ, gY]; simp only [pow_two]; group
    _ = gY⁻¹ * gA * gB * (gY⁻¹ * gA) := by rw [aY.eq]
    _ = gY⁻¹ * (gA * gY⁻¹) * gB * gA := by dsimp [gY]; group
    _ = _ := by rw [aY.inv_right.eq]; group
  have rm (i j : Fin 4) : wrd (coc i j) = rep i * rep j := by
    fin_cases i <;> fin_cases j <;> norm_num [coc, wrd, nrm, rep]
    all_goals first | exact ba.symm | exact bab.symm | exact aba.symm | exact aY.eq.symm | simp [gX, gY, gZ, pow_two, mul_assoc]
  have nm (m n k u v w : ℤ) : nrm (m + u) (n + v) (k + w) = nrm m n k * nrm u v w := by
    have h1 := (xyC.zpow_zpow u n).mul_right (xzC.zpow_zpow u k)
    have h2 := yzC.zpow_zpow v k
    simp only [nrm, zpow_add]
    calc _ = gX ^ m * gX ^ u * gY ^ n * (gY ^ v * gZ ^ k) * gZ ^ w := by group
      _ = gX ^ m * (gX ^ u * (gY ^ n * gZ ^ k)) * gY ^ v * gZ ^ w := by rw [h2.eq]; group
      _ = gX ^ m * ((gY ^ n * gZ ^ k) * gX ^ u) * gY ^ v * gZ ^ w := by rw [h1.eq]
      _ = _ := by group
  have rn (i : Fin 4) (m n k : ℤ) : rep i * nrm m n k = nrm (sX i * m) (sY i * n) (sZ i * k) * rep i := by
    have hax : Commute gA gX := Commute.self_pow _ 2
    have hby : Commute gB gY := Commute.self_pow _ 2
    have ha := (SemiconjBy.mul_right (hax.zpow_right m) (aY.zpow_right n)).mul_right (aZ.zpow_right k)
    have hb := ((bX.zpow_right m).mul_right (hby.zpow_right n)).mul_right (bZ.zpow_right k)
    have hab := (((SemiconjBy.mul_left hax.inv_right bX).zpow_right m).mul_right ((aY.mul_left hby).zpow_right n)).mul_right
      ((show Commute (gA * gB) gZ from Commute.self_pow _ 2).zpow_right k)
    fin_cases i
    · simp [rep, nrm, sX, sY, sZ]
    · simpa [rep, nrm, sX, sY, sZ, zpow_neg, inv_zpow] using ha.eq
    · simpa [rep, nrm, sX, sY, sZ, zpow_neg, inv_zpow] using hb.eq
    · simpa [rep, nrm, sX, sY, sZ, zpow_neg, inv_zpow] using hab.eq
  rcases p with ⟨m, n, k, i⟩; rcases q with ⟨u, v, w, j⟩
  change nrm (m + sX i * u + (coc i j).1) (n + sY i * v + (coc i j).2.1) (k + sZ i * w + (coc i j).2.2.1) * rep (coc i j).2.2.2 =
    (nrm m n k * rep i) * (nrm u v w * rep j)
  rw [nm, nm]
  calc _ = (nrm m n k * nrm (sX i * u) (sY i * v) (sZ i * w)) * wrd (coc i j) := by dsimp [wrd, nrm]; group
    _ = nrm m n k * (nrm (sX i * u) (sY i * v) (sZ i * w) * rep i) * rep j := by rw [rm]; group
    _ = _ := by rw [← rn]; group

abbrev C := ℤ × ℤ × ℤ × ℤ
def c0 : C := (0, 0, 0, 0)
def c1 : C := (1, 0, 0, 0)
def cAdd (a b : C) : C := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def cMul (a b : C) : C :=
  (a.1 * b.1 - a.2.1 * b.2.2.2 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.1,
   a.1 * b.2.1 + a.2.1 * b.1 - a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)
def emb (ζ : ℂ) (a : C) : ℂ := a.1 + a.2.1 * ζ + a.2.2.1 * ζ ^ 2 + a.2.2.2 * ζ ^ 3

abbrev Ts := List (K × C)
noncomputable def ev (ζ : ℂ) : Ts → MonoidAlgebra ℂ PromislowGroup
  | [] => 0 | (k, c) :: xs => MonoidAlgebra.single (wrd k) (emb ζ c) + ev ζ xs
def ins (k : K) (c : C) : Ts → Ts
  | [] => if c = c0 then [] else [(k, c)]
  | (j, d) :: xs => if k = j then if cAdd c d = c0 then xs else (j, cAdd c d) :: xs else (j, d) :: ins k c xs
def mRow (x : K × C) : Ts → Ts → Ts
  | [], a => a | (k, c) :: xs, a => ins (kMul x.1 k) (cMul x.2 c) (mRow x xs a)
def mLst : Ts → Ts → Ts
  | [], _ => [] | x :: xs, ys => mRow x ys (mLst xs ys)

def z (k : ℤ) : C :=
  if k = 1 then (1, 0, 0, 0) else if k = -1 then (-1, 0, 0, 0)
  else if k = 2 then (0, 1, 0, 0) else if k = -2 then (0, -1, 0, 0)
  else if k = 3 then (0, 0, 1, 0) else if k = -3 then (0, 0, -1, 0)
  else if k = 4 then (0, 0, 0, 1) else (0, 0, 0, -1)

def alp : Ts := [((0,0,0,0),z 1),((1,0,-1,0),z 3),((-1,0,-1,0),z (-3)),((0,1,-1,0),z (-3)),((0,-1,-1,0),z 3),
  ((-1,0,0,1),z (-4)),((0,0,0,1),z 2),((-1,-1,1,1),z (-2)),((0,1,1,1),z 4),((-1,-1,1,2),z 2),((1,0,1,2),z (-4)),
  ((0,-1,2,2),z 4),((0,0,2,2),z (-2)),((-1,0,-1,3),z 1),((0,1,-1,3),z 1),((0,0,-1,3),z (-3)),((-1,1,-1,3),z 3),
  ((-1,0,-2,3),z (-1)),((0,1,-2,3),z (-1)),((0,0,-2,3),z (-3)),((-1,1,-2,3),z 3)]

def bet : Ts := [((0,0,0,0),z 1),((-1,0,1,0),z 3),((1,0,1,0),z (-3)),((0,1,1,0),z 3),((0,-1,1,0),z (-3)),
  ((0,0,0,1),z (-2)),((-1,0,0,1),z 4),((0,1,1,1),z (-4)),((-1,-1,1,1),z 2),((-1,-1,1,2),z (-2)),((1,0,1,2),z 4),
  ((0,-1,2,2),z (-4)),((0,0,2,2),z 2),((-1,1,0,3),z (-3)),((0,0,0,3),z 3),((0,1,0,3),z 1),((-1,0,0,3),z 1),
  ((-1,1,1,3),z (-3)),((0,0,1,3),z 3),((0,1,1,3),z (-1)),((-1,0,1,3),z (-1))]

set_option maxRecDepth 20000 in set_option maxHeartbeats 2000000 in
lemma fwd : mLst alp bet = [((0, 0, 0, 0), c1)] := by decide +kernel
set_option maxRecDepth 20000 in set_option maxHeartbeats 2000000 in
lemma bwd : mLst bet alp = [((0, 0, 0, 0), c1)] := by decide +kernel

def cAt (p : K) : Ts → C | [] => c0 | (q, c) :: xs => if q = p then cAdd c (cAt p xs) else cAt p xs

end Gdm

open Gdm in
theorem OMA.solution : type_of% @Kaplansky.UnitConjecture.counterexamples.ii := by
  classical
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (n := 2) (by decide)
  have h4 : ζ ^ 4 = -1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hζ, Complex.I_sq]
  have eAdd (a b : C) : emb ζ (cAdd a b) = emb ζ a + emb ζ b := by simp only [emb, cAdd, Int.cast_add]; ring
  have eMul (a b : C) : emb ζ (cMul a b) = emb ζ a * emb ζ b := by
    simp only [emb, cMul, Int.cast_add, Int.cast_sub, Int.cast_mul]
    linear_combination -(a.2.1 * b.2.2.2 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.1 +
      (a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1) * ζ + a.2.2.2 * b.2.2.2 * ζ ^ 2) * h4
  have evIns (k : K) (c : C) (xs : Ts) : ev ζ (ins k c xs) = MonoidAlgebra.single (wrd k) (emb ζ c) + ev ζ xs := by
    induction xs with
    | nil => simp only [ins]; split_ifs with h <;> simp [ev, emb, c0, h]
    | cons x xs ih =>
      obtain ⟨j, d⟩ := x; simp only [ins]
      split_ifs with h hz
      · subst j; have hh := congrArg (emb ζ) hz; rw [eAdd, show emb ζ c0 = 0 by simp [emb, c0]] at hh
        simp only [ev]; rw [← add_assoc, ← MonoidAlgebra.single_add, hh]; simp
      · subst j; simp only [ev, eAdd, MonoidAlgebra.single_add]; abel
      · simp only [ev, ih]; abel
  have evMul (xs ys : Ts) : ev ζ (mLst xs ys) = ev ζ xs * ev ζ ys := by
    have evRow (x : K × C) (ys acc : Ts) : ev ζ (mRow x ys acc) = MonoidAlgebra.single (wrd x.1) (emb ζ x.2) * ev ζ ys + ev ζ acc := by
      induction ys with
      | nil => simp [mRow, ev]
      | cons y ys ih =>
        obtain ⟨k, c⟩ := y
        simp only [mRow, evIns, ih, ev, mul_add, MonoidAlgebra.single_mul_single, eMul, wrd_mul]; abel
    induction xs with
    | nil => simp [mLst, ev]
    | cons x xs ih => obtain ⟨k, c⟩ := x; rw [mLst, evRow, ih]; simp [ev, add_mul]
  have invOf (xs ys : Ts) (h : mLst xs ys = [((0, 0, 0, 0), c1)]) : ev ζ xs * ev ζ ys = 1 := by
    rw [← evMul, h]; simp [ev, wrd, nrm, rep, emb, c1, ← MonoidAlgebra.one_def]
  let Pt := ℤ × ℤ × ℤ
  let aA : Equiv.Perm Pt := ⟨fun p => (p.1 + 1, 1 - p.2.1, -p.2.2), fun p => (p.1 - 1, 1 - p.2.1, -p.2.2),
    fun ⟨_, _, _⟩ => by ext <;> dsimp <;> omega, fun ⟨_, _, _⟩ => by ext <;> dsimp <;> omega⟩
  let aB : Equiv.Perm Pt := ⟨fun p => (-p.1, p.2.1 + 1, 1 - p.2.2), fun p => (-p.1, p.2.1 - 1, 1 - p.2.2),
    fun ⟨_, _, _⟩ => by ext <;> dsimp <;> omega, fun ⟨_, _, _⟩ => by ext <;> dsimp <;> omega⟩
  let aRep : Kaplansky.PromislowGroup →* Equiv.Perm Pt := PresentedGroup.toGroup (f := fun j : Fin 2 => if j = 0 then aA else aB) fun r hr => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> simp only [map_mul, map_inv, FreeGroup.lift_apply_of] <;> ext p <;> simp [aA, aB, Equiv.Perm.mul_apply]
  let tr (v : Pt) : Multiplicative ℤ →* Equiv.Perm Pt := {
    toFun n := ⟨fun p => (p.1 + n.toAdd * v.1, p.2.1 + n.toAdd * v.2.1, p.2.2 + n.toAdd * v.2.2),
      fun p => (p.1 - n.toAdd * v.1, p.2.1 - n.toAdd * v.2.1, p.2.2 - n.toAdd * v.2.2),
      fun _ => by ext <;> dsimp <;> omega, fun _ => by ext <;> dsimp <;> omega⟩
    map_one' := by ext <;> simp
    map_mul' _ _ := by ext <;> dsimp <;> simp [add_mul] <;> ring }
  have trZ (v : Pt) (n : ℤ) : tr v (Multiplicative.ofAdd 1) ^ n = tr v (Multiplicative.ofAdd n) := by
    rw [← map_zpow]; congr 1; change Multiplicative.ofAdd (n • (1 : ℤ)) = _; simp
  have rA : aRep gA = aA := by simp [aRep, gA]
  have rB : aRep gB = aB := by simp [aRep, gB]
  have rX : aRep gX = tr (2, 0, 0) (Multiplicative.ofAdd 1) := by
    simp only [gX, map_mul, rA, pow_two]; ext p <;> simp [aA, tr, Equiv.Perm.mul_apply]; omega
  have rY : aRep gY = tr (0, 2, 0) (Multiplicative.ofAdd 1) := by
    simp only [gY, map_mul, rB, pow_two]; ext p <;> simp [aB, tr, Equiv.Perm.mul_apply]; omega
  have rZ : aRep gZ = tr (0, 0, -2) (Multiplicative.ofAdd 1) := by
    simp only [gZ, map_mul, rA, rB, pow_two]; ext p <;> simp [aA, aB, tr, Equiv.Perm.mul_apply]; omega
  have rW (m n k : ℤ) (i : Fin 4) : aRep (wrd (m, n, k, i)) (0, 0, 0) =
      (2 * m + (if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 0 else 1),
       2 * n + (if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 1 else 0),
       -2 * k + (if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else -1)) := by
    simp only [wrd, nrm, map_mul, map_zpow, rX, rY, rZ, trZ, Equiv.Perm.mul_apply]
    fin_cases i <;> simp [rep, rA, rB, aA, aB, tr, Equiv.Perm.mul_apply] <;> ring_nf <;> simp
  have wInj : Function.Injective wrd := by
    rintro ⟨m, n, k, i⟩ ⟨m', n', k', j⟩ h
    have h' := congrArg (fun g => aRep g (0, 0, 0)) h; rw [rW, rW] at h'; dsimp only [Pt] at h'
    fin_cases i <;> fin_cases j <;> simp at h' ⊢ <;> omega
  have evC (p : K) (xs : Ts) : (ev ζ xs).coeff (wrd p) = emb ζ (cAt p xs) := by
    induction xs with
    | nil => simp [ev, cAt, emb, c0]
    | cons t xs ih =>
      obtain ⟨q, c⟩ := t
      by_cases h : q = p <;> simp [ev, cAt, MonoidAlgebra.coeff_add, wInj.eq_iff, h, ih, eAdd]
  refine ⟨⟨_, _, invOf alp bet fwd, invOf bet alp bwd⟩, fun ⟨_, g, hg⟩ => ?_⟩
  change ev ζ alp = _ at hg
  have supp (r : K) (hn : emb ζ (cAt r alp) ≠ 0) : g = wrd r := by
    by_contra h; apply hn; rw [← evC, hg]; simp [h]
  have hp : cAt (0, 0, 0, 0) alp = c1 := by decide
  have hq : cAt (1, 0, -1, 0) alp = (0, 0, 1, 0) := by decide
  exact (by decide : ((0, 0, 0, 0) : K) ≠ (1, 0, -1, 0))
    (wInj ((supp _ (by simp [hp, emb, c1])).symm.trans (supp _ (by simp [hq, emb, hζ]))))
