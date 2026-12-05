import OMAStatements.S_oeis_a364847
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
CRT reduces the count to prime powers. At each modulus p^m, split off
the maximal scalar depth i and use the usual 2-by-2 cyclic companion
form for the q10 matrix. A determinant-one class has a scalar root
modulo p^i and a free companion invariant modulo p^(m-i). Summing over
depth recovers the asserted divisor sum.
-/

namespace ScalarStrata

def q25 (a b : ℕ) : ZMod (a*b) →+* ZMod b :=
  ZMod.castHom (dvd_mul_left b a) _

def q24 (a b : ℕ) : ZMod (a*b) →+* ZMod a :=
  ZMod.castHom (dvd_mul_right a b) _

private def raw (a b : ℕ) (x : ZMod b) : ZMod (a*b) :=
  (a : ZMod (a*b)) * (x.val : ZMod (a*b))

private lemma q41 (a b t : ℕ) :
    raw a b (t : ZMod b) = ((a*t : ℕ) : ZMod (a*b)) := by
  have he : t = t%b + b*(t/b) := (Nat.mod_add_div t b).symm
  have hz : (a : ZMod (a*b)) * (b : ZMod (a*b)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  unfold raw
  rw [ZMod.val_natCast, Nat.cast_mul]
  conv_rhs => rw [he]
  push_cast
  rw [mul_add, ← mul_assoc _ (b : ZMod (a*b)), hz, zero_mul, add_zero]

def q18 (a b : ℕ) [NeZero b] : ZMod b →+ ZMod (a*b) where
  toFun := raw a b
  map_zero' := by simp [raw]
  map_add' x y := by
    obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨u,rfl⟩ := ZMod.natCast_zmod_surjective y
    rw [← Nat.cast_add, q41, q41, q41, mul_add, Nat.cast_add]

@[simp] lemma q17 (a b t : ℕ) [NeZero b] :
    q18 a b (t : ZMod b) = ((a*t : ℕ) : ZMod (a*b)) := q41 ..

lemma q28 (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (z : ZMod (a*b)) (x : ZMod b) :
    q18 a b (q25 a b z * x) = z * q18 a b x := by
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective z
  obtain ⟨u,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, ← Nat.cast_mul, q17, q17, ← Nat.cast_mul]
  congr 1
  ring

lemma q96 (a b : ℕ) [NeZero b] (ha : 0 < a) (x : ZMod b) :
    (q18 a b x).val = a*x.val := by
  change (raw a b x).val = _
  unfold raw
  rw [← Nat.cast_mul]
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) ha)

lemma q26 (a b : ℕ) [NeZero b] (ha : 0 < a) :
    Function.Injective (q18 a b) := by
  intro x y h
  apply ZMod.val_injective b
  have hv := congrArg ZMod.val h
  rw [q96 _ _ ha, q96 _ _ ha] at hv
  exact Nat.eq_of_mul_eq_mul_left ha hv

lemma q29 (a b : ℕ) [NeZero b] (x : ZMod b) :
    q24 a b (q18 a b x) = 0 := by
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [q17, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

lemma q61 (a b : ℕ) [NeZero b] [NeZero (a*b)] (z : ZMod (a*b)) :
    (∃ x, q18 a b x = z) ↔ q24 a b z = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact q29 _ _ _
  · intro hz
    have hd : a ∣ z.val := by
      rw [← ZMod.natCast_zmod_val z, map_natCast] at hz
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz
    obtain ⟨t,ht⟩ := hd
    exact ⟨(t : ZMod b), by rw [q17, ← ht, ZMod.natCast_zmod_val]⟩


open Matrix

abbrev M (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)

def q35 (a b : ℕ) (A : M (a*b)) : M b := A.map (q25 a b)
def q21 (a b : ℕ) (A : M (a*b)) : M a := A.map (q24 a b)
def q0 (a b : ℕ) [NeZero b] (B : M b) : M (a*b) := B.map (q18 a b)

lemma q83 (a b : ℕ) [NeZero b] (ha : 0 < a) :
    Function.Injective (q0 a b) := by
  intro X Y h
  ext i j
  apply q26 a b ha
  exact congrArg (fun W : M (a*b) => W i j) h

lemma q91 (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (A : M (a*b)) (B : M b) :
    q0 a b (q35 a b A * B) = A * q0 a b B := by
  ext i j
  change q18 a b ((q35 a b A * B) i j) = _
  simp only [Matrix.mul_apply, map_sum, q35, q0, Matrix.map_apply, q28]

lemma q84 (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (A : M (a*b)) (B : M b) :
    q0 a b (B * q35 a b A) = q0 a b B * A := by
  ext i j
  change q18 a b ((B * q35 a b A) i j) = _
  simp only [Matrix.mul_apply, map_sum, q35, q0, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (B i k), q28, mul_comm (A k j)]

lemma redMat_mul (a b : ℕ) (A C : M (a*b)) :
    q35 a b (A*C) = q35 a b A * q35 a b C :=
  Matrix.map_mul (f := q25 a b)

lemma q85 (a b : ℕ) [NeZero b] [NeZero (a*b)] (A : M (a*b)) :
    (∃ B, q0 a b B = A) ↔ q21 a b A = 0 := by
  constructor
  · rintro ⟨B,rfl⟩
    ext i j
    exact q29 _ _ _
  · intro h
    have hv (i j : Fin 2) : ∃ x, q18 a b x = A i j :=
      (q61 a b _).mpr (congrArg (fun W : M a => W i j) h)
    choose f hf using hv
    exact ⟨Matrix.of f, Matrix.ext hf⟩

def q1 (a b : ℕ) (r : ZMod a) : M (a*b) :=
  Matrix.scalar _ (r.val : ZMod (a*b))

lemma q86 (a b : ℕ) [NeZero a] (r : ZMod a) :
    q21 a b (q1 a b r) = Matrix.scalar _ r := by
  ext i j
  simp only [q21, q1, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split
  · rw [map_natCast, ZMod.natCast_zmod_val]
  · exact map_zero _

lemma q63 (a b : ℕ) [NeZero a] [NeZero b] [NeZero (a*b)]
    (A : M (a*b)) (r : ZMod a) :
    (∃ B, A = q1 a b r + q0 a b B) ↔ q21 a b A = Matrix.scalar _ r := by
  have h (A C : M (a*b)) : q21 a b (A-C) = q21 a b A - q21 a b C := by
    ext i j
    exact map_sub (q24 a b) (A i j) (C i j)
  rw [← q86 a b r, ← sub_eq_zero, ← h,
    ← q85]
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B, by abel⟩
  · rintro ⟨B,hB⟩
    exact ⟨B, by rw [hB]; abel⟩

lemma q27 (a b : ℕ) [NeZero b] [NeZero (a*b)]
    (r : ZMod a) (B : M b) :
    (q1 a b r + q0 a b B).det =
      (r.val : ZMod (a*b))^2 + q18 a b
        ((r.val : ZMod b) * (B 0 0 + B 1 1) + (a : ZMod b) * B.det) := by
  let r' : ZMod (a*b) := r.val
  have hr : q25 a b r' = (r.val : ZMod b) := map_natCast _ _
  have hh (x : ZMod b) : q25 a b (q18 a b x) = (a : ZMod b) * x := by
    obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have hadd (x : ZMod b) : q18 a b ((r.val : ZMod b) * x) = r' * q18 a b x := by
    rw [← hr, q28]
  have hmul (x y : ZMod b) : q18 a b ((a : ZMod b) * (x*y)) =
      q18 a b x * q18 a b y := by
    rw [← mul_assoc, ← hh x, q28]
  have h00 : q1 a b r 0 0 = r' := by
    rw [q1, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h11 : q1 a b r 1 1 = r' := by
    rw [q1, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  have h01 : q1 a b r 0 1 = 0 := by
    rw [q1, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide)]
  have h10 : q1 a b r 1 0 = 0 := by
    rw [q1, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide)]
  change _ = r'^2 + _
  simp only [Matrix.det_fin_two, Matrix.add_apply, h00, h11, h01, h10, zero_add,
    q0, Matrix.map_apply, mul_add, mul_sub, map_add, map_sub, hadd, hmul]
  ring

end ScalarStrata

namespace ScalarStrata

open Matrix

def q3 {n : ℕ} (A : M n) : Prop :=
  ∃ r : ZMod n, A = Matrix.scalar _ r

lemma q42 {n : ℕ} (A : M n) :
    q3 A ↔ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  constructor
  · rintro ⟨r,rfl⟩
    simp [Matrix.scalar_apply]
  · rintro ⟨h01,h10,h00⟩
    refine ⟨A 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, h01, h10, h00]

def q79 (b p : ℕ) (h : p ∣ b) : ZMod b →+* ZMod p :=
  ZMod.castHom h _

def q45 (a b p : ℕ) (h : p ∣ b) : ZMod (a*b) →+* ZMod (a*p) :=
  ZMod.castHom (Nat.mul_dvd_mul_left a h) _

lemma q104 (a b p : ℕ) [NeZero b] [NeZero p]
    (h : p ∣ b) (x : ZMod b) :
    q45 a b p h (q18 a b x) = q18 a p (q79 b p h x) := by
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [q17, map_natCast, map_natCast, q17]

lemma q47 (a b p : ℕ) [NeZero b] [NeZero p]
    (ha : 0 < a) (h : p ∣ b) (r : ZMod a) (B : M b) :
    q3 ((q1 a b r + q0 a b B).map (q45 a b p h)) ↔
      q3 (B.map (q79 b p h)) := by
  rw [q42, q42]
  simp only [Matrix.map_apply, q1, q0, Matrix.add_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, map_add, q104]
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [if_neg h01, if_neg h10, map_zero, zero_add, add_right_inj]
  let f := q18 a p
  have hi : Function.Injective f := q26 _ _ ha
  change (f _ = 0 ∧ f _ = 0 ∧ f _ = f _) ↔ _
  simp only [← f.map_zero, hi.eq_iff]

def q22 (p i m : ℕ) (hi : i ≤ m) : ZMod (p^m) →+* ZMod (p^i) :=
  ZMod.castHom (pow_dvd_pow p hi) _

def q7 (p m i : ℕ) (hi : i ≤ m) (A : M (p^m)) : M (p^i) :=
  A.map (q22 p i m hi)

lemma q94 (p m : ℕ) (A : M (p^m)) :
    q3 (q7 p m 0 (Nat.zero_le _) A) := by
  refine ⟨0, ?_⟩
  have : Subsingleton (ZMod (p^0)) := by simpa using (inferInstance : Subsingleton (ZMod 1))
  exact Subsingleton.elim _ _

lemma q97 (p m : ℕ) (A : M (p^m)) :
    ∃ (i : ℕ) (hi : i ≤ m), q3 (q7 p m i hi A) ∧
      ∀ hj : i+1 ≤ m, ¬ q3 (q7 p m (i+1) hj A) := by
  classical
  let L := (Finset.range (m+1)).filter fun i =>
    if hi : i ≤ m then q3 (q7 p m i hi A) else False
  have hL : L.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), ?_⟩⟩
    rw [dif_pos (Nat.zero_le m)]
    exact q94 p m A
  let i := L.max' hL
  have hm' : i ∈ L := Finset.max'_mem L hL
  have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm').1)
  refine ⟨i,hi,?_,?_⟩
  · have hh := (Finset.mem_filter.mp hm').2
    simpa only [dif_pos hi] using hh
  · intro hj h
    have hmem : i+1 ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), by simpa [hj] using h⟩
    have := Finset.le_max' L _ hmem
    omega


def q8 {n d : ℕ} (h : n = d) (A : M n) : M d :=
  A.map (ZMod.ringEquivCongr h)

lemma q98 {n d : ℕ} (h : n = d) (A : M n) :
    q3 (q8 h A) ↔ q3 A := by
  subst d
  have ht : q8 rfl A = A := by ext i j; simp [q8]
  rw [ht]

lemma q105 (p m i : ℕ) [NeZero (p^m)] (hi : i ≤ m) (A : M (p^m)) :
    q21 (p^i) (p^(m-i))
      (q8 (by rw [← pow_add, Nat.add_sub_of_le hi]) A) = q7 p m i hi A := by
  have hF (x : ZMod (p^m)) :
      q24 (p^i) (p^(m-i))
        (ZMod.ringEquivCongr (by rw [← pow_add, Nat.add_sub_of_le hi]) x) =
      q22 p i m hi x := by
    obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [map_natCast, map_natCast, map_natCast]
  ext j k
  exact hF _

lemma q80 (p m i : ℕ) [NeZero (p^m)] (hi : i+1 ≤ m) (A : M (p^m))
    (hdiv : p ∣ p^(m-i)) :
    q8 (pow_succ p i).symm
      ((q8 (by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ m)]) A).map
        (q45 (p^i) (p^(m-i)) p hdiv)) = q7 p m (i+1) hi A := by
  ext j k
  obtain ⟨t,ht⟩ := ZMod.natCast_zmod_surjective (A j k)
  change ZMod.ringEquivCongr (pow_succ p i).symm
    (q45 (p^i) (p^(m-i)) p hdiv
      (ZMod.ringEquivCongr _ (A j k))) = q22 p (i+1) m hi (A j k)
  rw [← ht, map_natCast, map_natCast, map_natCast, map_natCast]

end ScalarStrata

namespace ScalarStrata
open Matrix

lemma q109 (p m i j : ℕ) [NeZero (p^m)]
    (hi : i ≤ m) (hj : j ≤ i) :
    (q22 p j i hj).comp (q22 p i m hi) =
      q22 p j m (hj.trans hi) := by
  ext x
  obtain ⟨t,rfl⟩ := ZMod.natCast_zmod_surjective x
  simp

lemma q52 (p m i j : ℕ) [NeZero (p^m)]
    (hi : i ≤ m) (hj : j ≤ i) {A : M (p^m)} :
    q3 (q7 p m i hi A) → q3 (q7 p m j (hj.trans hi) A) := by
  rintro ⟨r,hr⟩
  refine ⟨q22 p j i hj r, ?_⟩
  have h0 : (q7 p m i hi A).map (q22 p j i hj) =
      q7 p m j (hj.trans hi) A := by
    ext x y
    exact congrArg (fun f : ZMod (p^m) →+* ZMod (p^j) => f (A x y))
      (q109 p m i j hi hj)
  rw [← h0, hr]
  ext x y
  by_cases h : x = y <;> simp [h, Matrix.scalar_apply]

def q5 (p m i : ℕ) (hi : i ≤ m) (A : M (p^m)) : M (p^i * p^(m-i)) :=
  q8 (by rw [← pow_add, Nat.add_sub_of_le hi]) A

lemma scalar_center_unique {n : ℕ} {r s : ZMod n} :
    Matrix.scalar (Fin 2) r = Matrix.scalar (Fin 2) s → r = s := by
  intro h
  simpa using congrArg (fun A : M n => A 0 0) h

lemma q43 (p m i : ℕ) [NeZero (p^m)] [NeZero (p^i)]
    [NeZero (p^(m-i))] [NeZero (p^i * p^(m-i))] (hi : i ≤ m)
    (A : M (p^m)) (r : ZMod (p^i)) :
    (∃ B, q5 p m i hi A = q1 (p^i) (p^(m-i)) r +
      q0 (p^i) (p^(m-i)) B) ↔ q7 p m i hi A = Matrix.scalar _ r := by
  rw [q63, q5, q105]

lemma q33 (p m i : ℕ) [NeZero (p^m)] [NeZero p]
    [NeZero (p^(m-i))] (hp : 0 < p) (hi : i+1 ≤ m) (A : M (p^m))
    (r : ZMod (p^i)) (B : M (p^(m-i)))
    (he : q5 p m i (by omega) A = q1 (p^i) (p^(m-i)) r +
      q0 (p^i) (p^(m-i)) B) :
    q3 (q7 p m (i+1) hi A) ↔
      q3 (B.map (q79 (p^(m-i)) p (dvd_pow_self p (by omega)))) := by
  let q := p^(m-i)
  have hd : p ∣ q := dvd_pow_self p (by omega)
  rw [← q80 p m i hi A hd, q98]
  change q3 ((q5 p m i (by omega) A).map (q45 (p^i) q p hd)) ↔ _
  rw [he]
  exact q47 (p^i) q p (pow_pos hp _) hd r B

lemma q81 (p m i j : ℕ) [NeZero (p^m)] (hi : i ≤ m) (hj : j ≤ m)
    (A : M (p^m))
    (hAi : q3 (q7 p m i hi A))
    (hAj : q3 (q7 p m j hj A))
    (hNi : ∀ hi' : i+1 ≤ m, ¬ q3 (q7 p m (i+1) hi' A))
    (hNj : ∀ hj' : j+1 ≤ m, ¬ q3 (q7 p m (j+1) hj' A)) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hNi (by omega) (q52 p m j (i+1) hj h hAj)).elim
  · exact h
  · exact (hNj (by omega) (q52 p m i (j+1) hi h hAi)).elim


@[simp] lemma atLevel_self (p m : ℕ) (A : M (p^m)) :
    q7 p m m (le_refl m) A = A := by
  unfold q7 q22
  rw [ZMod.castHom_self]
  ext i j
  rfl

@[simp] lemma q87 {n d e : ℕ} (hnd : n = d) (hde : d = e) (A : M n) :
    q8 hde (q8 hnd A) = q8 (hnd.trans hde) A := by
  ext i j
  exact ZMod.ringEquivCongr_ringEquivCongr_apply _ _ _

@[simp] lemma q110 {n : ℕ} (A : M n) : q8 rfl A = A := by
  ext i j
  change ZMod.ringEquivCongr rfl (A i j) = _
  simp

@[simp] lemma q116 {n d : ℕ} (h : n = d) (A : M n) :
    (q8 h A).det = (ZMod.ringEquivCongr h) A.det := by
  simp only [Matrix.det_fin_two, q8, Matrix.map_apply, map_sub, map_mul]

lemma q88 {n d : ℕ} (h : n = d) : Function.Injective (q8 h) := by
  subst d
  intro A C he
  simpa using he

@[simp] lemma q46 {p m i : ℕ} (hi : i ≤ m) (A : M (p^m)) :
    (q5 p m i hi A).det = 1 ↔ A.det = 1 := by
  unfold q5
  rw [q116]
  let e : ZMod (p^m) ≃+* ZMod (p^i * p^(m-i)) := ZMod.ringEquivCongr
    (by rw [← pow_add, Nat.add_sub_of_le hi])
  change e A.det = 1 ↔ A.det = 1
  simpa only [map_one] using (e.injective.eq_iff (a := A.det) (b := 1))


lemma q77 (p m : ℕ) [NeZero p] (A : M (p^m)) :
    ∃ (i : ℕ) (hi : i ≤ m) (r : ZMod (p^i)) (B : M (p^(m-i))),
      q5 p m i hi A = q1 (p^i) (p^(m-i)) r +
        q0 (p^i) (p^(m-i)) B ∧
      ∀ hj : i+1 ≤ m,
        ¬ q3 (B.map (q79 (p^(m-i)) p (dvd_pow_self p (by omega)))) := by
  obtain ⟨i,hi,⟨r,hr⟩,hn⟩ := q97 p m A
  obtain ⟨B,hB⟩ := (q43 p m i hi A r).mpr hr
  refine ⟨i,hi,r,B,hB,?_⟩
  intro hj h
  exact hn hj ((q33 p m i (Nat.pos_of_ne_zero (NeZero.ne p)) hj A r B hB).mpr h)

lemma q95 (p m i : ℕ) [NeZero p] (hi : i ≤ m) (A : M (p^m))
    (r : ZMod (p^i)) (B : M (p^(m-i)))
    (hA : q5 p m i hi A = q1 (p^i) (p^(m-i)) r +
      q0 (p^i) (p^(m-i)) B)
    (hB : ∀ hj : i+1 ≤ m,
      ¬ q3 (B.map (q79 (p^(m-i)) p (dvd_pow_self p (by omega))))) :
    q3 (q7 p m i hi A) ∧
      ∀ hj : i+1 ≤ m, ¬ q3 (q7 p m (i+1) hj A) := by
  refine ⟨⟨r, (q43 p m i hi A r).mp ⟨B,hA⟩⟩, ?_⟩
  intro hj h
  exact hB hj ((q33 p m i (Nat.pos_of_ne_zero (NeZero.ne p)) hj A r B hA).mp h)

end ScalarStrata

namespace ScalarStrata
open Matrix

abbrev q62 (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod n)

def q4 {n : ℕ} (A : M n) (P : q62 n) : M n :=
  (↑(P⁻¹) : M n) * A * (↑P : M n)

lemma q53 {n : ℕ} (A : M n) (P : q62 n) :
    q4 (q4 A P) P⁻¹ = A := by
  simp only [q4, inv_inv]
  calc
    _ = ((↑P : M n) * (↑(P⁻¹) : M n)) * A *
        ((↑P : M n) * (↑(P⁻¹) : M n)) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one]

lemma q55 {n : ℕ} (r : ZMod n) (P : q62 n) :
    q4 (Matrix.scalar _ r) P = Matrix.scalar _ r := by
  unfold q4
  rw [Matrix.mul_assoc, Matrix.scalar_comm _ (fun _ => Commute.all _ _), ← Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

lemma q92 {n : ℕ} (A : M n) (P : q62 n) :
    q3 (q4 A P) ↔ q3 A := by
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r, by rw [← q53 A P, hr, q55]⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r, q55 r P⟩

lemma conjugate_add {n : ℕ} (A C : M n) (P : q62 n) :
    q4 (A+C) P = q4 A P + q4 C P := by
  simp only [q4, mul_add, add_mul]

lemma q117 {n d : ℕ} (f : ZMod n →+* ZMod d) (A : M n) (P : q62 n) :
    (q4 A P).map f = q4 (A.map f) (GeneralLinearGroup.map f P) := by
  simp only [q4, Matrix.map_mul, ← map_inv (GeneralLinearGroup.map f) P]
  rfl

lemma q38 (p m i : ℕ) (h : i ≤ m) (A : M (p^m)) (P : q62 (p^m)) :
    q3 (q7 p m i h (q4 A P)) ↔ q3 (q7 p m i h A) := by
  unfold q7
  rw [q117, q92]



lemma q89 {n d : ℕ} (h : n = d) (A : M n) (P : q62 n) :
    q8 h (q4 A P) =
      q4 (q8 h A) (GeneralLinearGroup.map (ZMod.ringEquivCongr h).toRingHom P) :=
  by
    subst d
    simp [GeneralLinearGroup.map, q8]

lemma q40 (p m i : ℕ) (hi : i ≤ m) (A : M (p^m)) (P : q62 (p^m)) :
    q5 p m i hi (q4 A P) =
      q4 (q5 p m i hi A)
        (GeneralLinearGroup.map
          (ZMod.ringEquivCongr (by rw [← pow_add, Nat.add_sub_of_le hi])).toRingHom P) :=
  q89 _ _ _

end ScalarStrata

namespace OMA.S_oeis_a364847

open Matrix

abbrev q19 (R : Type*) := Matrix (Fin 2) (Fin 2) R

def q6 {R : Type*} [CommRing R] (t d : R) : q19 R :=
  !![0, -d; 1, t]

def q11 {R : Type*} [CommRing R] (A : q19 R) (x y : R) : q19 R :=
  !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]

theorem q118 {R : Type*} [CommRing R] (A : q19 R) (x y : R) :
    A * q11 A x y = q11 A x y * q6 A.trace A.det := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q11, q6, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

theorem q119 {R : Type*} [CommRing R] (A : q19 R) :
    (q11 A 1 0).det = A 1 0 := by
  simp [q11, Matrix.det_fin_two]

theorem q120 {R : Type*} [CommRing R] (A : q19 R) :
    (q11 A 0 1).det = -(A 0 1) := by
  simp [q11, Matrix.det_fin_two]

theorem q121 {R : Type*} [CommRing R] (A : q19 R) :
    (q11 A 1 1).det = A 1 0 + A 1 1 - (A 0 0 + A 0 1) := by
  simp [q11, Matrix.det_fin_two]

theorem q72 {R : Type*} [CommRing R]
    (A : q19 R) (x y : R) (h : IsUnit (q11 A x y).det) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) R,
      q6 A.trace A.det = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : q19 R) *
        A * (P : q19 R) := by
  refine ⟨GeneralLinearGroup.mk'' (q11 A x y) h, ?_⟩
  change q6 A.trace A.det = (q11 A x y)⁻¹ * A * q11 A x y
  rw [Matrix.mul_assoc, q118, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ h, one_mul]

/-- A nonscalar reduction over a field makes one of the three elementary vectors cyclic. -/
theorem q67 {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (hunit : ∀ z : R, f z ≠ 0 → IsUnit z) (A : q19 R)
    (ha : ¬ ∃ a : K, A.map f = Matrix.scalar (Fin 2) a) :
    ∃ x y : R, IsUnit (q11 A x y).det := by
  by_cases h10 : f (A 1 0) = 0
  · by_cases h01 : f (A 0 1) = 0
    · refine ⟨1,1,hunit _ ?_⟩
      simp only [q121, map_sub, map_add, h10, h01, zero_add, add_zero,
        sub_ne_zero]
      intro he
      apply ha
      refine ⟨f (A 0 0), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.scalar_apply, h01, h10, he]
    · exact ⟨0,1,hunit _ (by simpa [q120] using h01)⟩
  · exact ⟨1,0,hunit _ (by simpa [q119] using h10)⟩

theorem q78 {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (hunit : ∀ z : R, f z ≠ 0 → IsUnit z) (A : q19 R)
    (ha : ¬ ∃ a : K, A.map f = Matrix.scalar (Fin 2) a) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) R,
      q6 A.trace A.det = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : q19 R) *
        A * (P : q19 R) := by
  obtain ⟨x,y,h⟩ := q67 f hunit A ha
  exact q72 A x y h

def q16 {p k : ℕ} (hk : 0 < k) : ZMod (p^k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)

theorem q23 {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (z : ZMod (p^k)) (hz : q16 hk z ≠ 0) : IsUnit z := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z] at hz ⊢
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk]
  rw [map_natCast] at hz
  exact fun h => hz ((ZMod.natCast_eq_zero_iff z.val p).mpr h)

theorem q71 {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (A : q19 (ZMod (p^k)))
    (ha : ¬ ∃ a : ZMod p, A.map (q16 hk) = Matrix.scalar (Fin 2) a) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p^k)),
      q6 A.trace A.det = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p^k))) :
        q19 (ZMod (p^k))) * A * (P : q19 (ZMod (p^k))) := by
  exact @q78 (ZMod (p^k)) (ZMod p) _ _ (q16 (p := p) hk)
    (q23 hp hk) A ha

theorem q48 {R : Type*} [CommRing R] (t d : R) :
    (q6 t d).trace = t := by simp [q6, Matrix.trace_fin_two]

theorem q36 {R : Type*} [CommRing R] (t d : R) :
    (q6 t d).det = d := by simp [q6, Matrix.det_fin_two]

theorem q30 {R K : Type*} [CommRing R] [CommRing K] [Nontrivial K]
    (f : R →+* K) (t d : R) :
    ¬ ∃ a : K, (q6 t d).map f = Matrix.scalar (Fin 2) a := by
  rintro ⟨a, ha⟩
  have h : (1 : K) = 0 := by
    simpa [q6, Matrix.scalar_apply] using congrArg (fun A : q19 K => A 1 0) ha
  exact one_ne_zero h

end OMA.S_oeis_a364847

namespace ScalarStrata

open Matrix

theorem q56 {p i k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p^i*p^k)) (hx : IsUnit (q25 (p^i) (p^k) x)) : IsUnit x := by
  let : NeZero (p^i*p^k) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast] at hx
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hk] at hx
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  have hcop : x.val.Coprime p := (hp.coprime_iff_not_dvd.mpr hx).symm
  exact (hcop.pow_right i).mul_right (hcop.pow_right k)

theorem q58 {p i k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin 2) (q25 (p^i) (p^k))) := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro P
  let A : Matrix (Fin 2) (Fin 2) (ZMod (p^i*p^k)) := fun r s => ((P r s).val : ℕ)
  have hA : A.map (q25 (p^i) (p^k)) = (P : Matrix (Fin 2) (Fin 2) (ZMod (p^k))) := by
    ext r s
    change q25 _ _ (((P r s).val : ℕ) : ZMod (p^i*p^k)) = P r s
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdet : IsUnit A.det := by
    apply q56 hp hk
    rw [RingHom.map_det]
    change IsUnit (A.map (q25 (p^i) (p^k))).det
    rw [hA]
    exact ((P : Matrix (Fin 2) (Fin 2) (ZMod (p^k))).isUnit_iff_isUnit_det.mp P.isUnit)
  refine ⟨GeneralLinearGroup.mk'' A hdet, Units.ext ?_⟩
  exact hA

end ScalarStrata

namespace A364847Orbit
open OMA.S_oeis_a364847

abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)
abbrev q9 (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod n)

def q2 {n : ℕ} (g : q9 n) (A : Mat n) : Mat n :=
  (↑(g⁻¹) : Mat n) * A * (↑g : Mat n)

@[simp] theorem q68 {n : ℕ} (A : Mat n) : q2 1 A = A := by
  simp [q2]

theorem q69 {n : ℕ} (g h : q9 n) (A : Mat n) :
    q2 h (q2 g A) = q2 (g*h) A := by
  simp [q2, mul_assoc]

theorem q126 {n : ℕ} (A : Mat n) : A ∈ orbitOf n A := ⟨1, (q68 A).symm⟩

theorem q54 {n : ℕ} (A B : Mat n) :
    orbitOf n A = orbitOf n B ↔ ∃ g : q9 n, B = q2 g A := by
  constructor
  · intro h
    have hmem : B ∈ orbitOf n A := by rw [h]; exact q126 B
    exact hmem
  · rintro ⟨g,rfl⟩
    ext C
    constructor
    · rintro ⟨h,rfl⟩
      refine ⟨g⁻¹*h, ?_⟩
      change q2 h A = q2 (g⁻¹*h) (q2 g A)
      rw [q69, ←mul_assoc, mul_inv_cancel, one_mul]
    · rintro ⟨h,rfl⟩
      refine ⟨g*h, ?_⟩
      exact q69 g h A

abbrev q99 (n : ℕ) :=
  {S : Set (Mat n) // ∃ A : Mat n, A.det = 1 ∧ S = orbitOf n A}

theorem q111 {n : ℕ} {C : Type*} [Fintype C]
    (rep : C → Mat n)
    (hdet : ∀ c, (rep c).det = 1)
    (hexhaust : ∀ A : Mat n, A.det = 1 → ∃ c, ∃ g : q9 n, A = q2 g (rep c))
    (hdistinct : ∀ c d : C, (∃ g : q9 n, rep d = q2 g (rep c)) → c = d) :
    a n = Fintype.card C := by
  let f : C → q99 n := fun c => ⟨orbitOf n (rep c),⟨rep c,hdet c,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      exact hdistinct c d ((q54 (rep c) (rep d)).mp (congrArg Subtype.val h))
    · intro y
      obtain ⟨A,hA,he⟩ := y.property
      obtain ⟨c,hc⟩ := hexhaust A hA
      refine ⟨c, Subtype.ext ?_⟩
      exact ((q54 (rep c) A).mpr hc).trans he.symm
  change Nat.card (q99 n) = Fintype.card C
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans Nat.card_eq_fintype_card

end A364847Orbit

namespace A364847Orbit
open OMA.S_oeis_a364847
open scoped BigOperators

abbrev q64 (n : ℕ) := {x : ZMod n // x^2 = 1}

/-- A scalar congruence level, a scalar root at that level, and one free
companion invariant at the q10 modulus. -/
abbrev q12 (p m : ℕ) :=
  Σ i : Fin (m+1), q64 (p^i.val) × ZMod (p^(m-i.val))

private theorem q128 {p m j : ℕ} (hp : 0 < p) (hj : j ≤ m) :
    p^m / p^j = p^(m-j) := by
  apply Nat.div_eq_of_eq_mul_left (pow_pos hp j)
  rw [← pow_add, Nat.sub_add_cancel hj]

theorem q100 {p m : ℕ} (hp : p.Prime) :
    Nat.card (q12 p m) = ∑ d ∈ (p^m).divisors, d * s (p^m / d) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  classical
  rw [Nat.card_sigma]
  simp only [Nat.card_prod,Nat.card_zmod]
  change (∑ i : Fin (m+1), s (p^i.val) * p^(m-i.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => s (p^j) * p^(m-j)), Nat.divisors_prime_pow hp, Finset.sum_map]
  rw [← Finset.sum_range_reflect (fun j : ℕ => s (p^j) * p^(m-j)) (m+1)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  dsimp
  have hjm : j ≤ m := by omega
  rw [Nat.sub_sub_self hjm, q128 hp.pos hjm, mul_comm]

theorem q82 {p m : ℕ} (hp : p.Prime)
    (rep : q12 p m → Mat (p^m))
    (hdet : ∀ c, (rep c).det = 1)
    (hexhaust : ∀ A : Mat (p^m), A.det = 1 →
      ∃ c, ∃ g : q9 (p^m), A = q2 g (rep c))
    (hdistinct : ∀ c d : q12 p m,
      (∃ g : q9 (p^m), rep d = q2 g (rep c)) → c = d) :
    a (p^m) = ∑ d ∈ (p^m).divisors, d * s (p^m / d) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  classical
  let _ : Fintype (q12 p m) := Fintype.ofFinite _
  have h := q111 rep hdet hexhaust hdistinct
  rwa [← Nat.card_eq_fintype_card, q100 hp] at h

end A364847Orbit

namespace A364847Residual
open A364847Orbit ScalarStrata Matrix

variable {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a*b)]

def q49 (g : q9 (a*b)) : q9 b :=
  Units.map (q25 a b).mapMatrix.toMonoidHom g

@[simp] theorem q112 (g : q9 (a*b)) :
    (↑(q49 g) : Mat b) = q35 a b (↑g : Mat (a*b)) := rfl

private theorem q93 (g : q9 (a*b)) :
    (↑((q49 g)⁻¹) : Mat b) = q35 a b (↑(g⁻¹) : Mat (a*b)) := rfl

private theorem q124 (g : q9 (a*b)) (r : ZMod a) :
    q2 g (q1 a b r) = q1 a b r := by
  have hc := (Matrix.scalar_commute (r.val : ZMod (a*b)) (fun _ => Commute.all _ _) (↑g : Mat (a*b))).eq
  change q1 a b r * (↑g : Mat (a*b)) = (↑g : Mat (a*b)) * q1 a b r at hc
  unfold q2
  rw [mul_assoc,hc,←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]

theorem q44 (g : q9 (a*b)) (r : ZMod a) (B : Mat b) :
    q2 g (q1 a b r + q0 a b B) =
      q1 a b r + q0 a b (q2 (q49 g) B) := by
  have hbase : q2 g (q1 a b r + q0 a b B) =
      q2 g (q1 a b r) + q2 g (q0 a b B) := by
    simp [q2,mul_add,add_mul]
  rw [hbase,q124]
  congr 1
  unfold q2
  rw [q112,q93,q84,q91]

theorem conj_centered_scaled_invariants (g : q9 (a*b))
    (r r' : ZMod a) (A B : Mat b)
    (h : q1 a b r' + q0 a b B =
      q2 g (q1 a b r + q0 a b A)) :
    r' = r ∧ B = q2 (q49 g) A := by
  rw [q44] at h
  have h1 := (q63 a b (q1 a b r' + q0 a b B) r').mp ⟨B,rfl⟩
  have h2 := (q63 a b (q1 a b r' + q0 a b B) r).mp ⟨_,h⟩
  have hr : r' = r := by
    have hc : Matrix.scalar (Fin 2) r' = Matrix.scalar (Fin 2) r := h1.symm.trans h2
    simpa [Matrix.scalar_apply] using congrArg (fun C : Mat a => C 0 0) hc
  subst r'
  exact ⟨rfl,q83 a b (Nat.pos_of_ne_zero (NeZero.ne a))
    (add_left_cancel h)⟩

theorem q106 {n : ℕ} (g : q9 n) (X : Mat n) :
    (q2 g X).trace = X.trace := by
  unfold q2
  rw [Matrix.trace_mul_comm, ←mul_assoc, ←Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem q122 {n : ℕ} (g : q9 n) (X : Mat n) :
    (q2 g X).det = X.det := by
  have hu : (↑(g⁻¹) : Mat n).det * (↑g : Mat n).det = 1 := by
    rw [←Matrix.det_mul, ←Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  simp only [q2,Matrix.det_mul]
  rw [mul_right_comm, hu, one_mul]

theorem q107 (r : ZMod a) (B : Mat b)
    (h : (q1 a b r + q0 a b B).det = 1) :
    r^2 = 1 := by
  have hh := congrArg (q24 a b) h
  rw [q27, map_add,map_pow, map_natCast, ZMod.natCast_zmod_val,
    q29,add_zero,map_one] at hh
  exact hh

private theorem q70 (r : ZMod a) (hr : r^2=1) :
    ∃ q : ZMod b, q18 a b q = 1-(r.val : ZMod (a*b))^2 := by
  apply (q61 a b _).mpr
  rw [map_sub,map_one,map_pow,map_natCast,ZMod.natCast_zmod_val,hr,sub_self]

noncomputable def q57 (r : ZMod a) (hr : r^2=1) : ZMod b :=
  Classical.choose (q70 r hr)

private theorem q108 (r : ZMod a) (hr : r^2=1) :
    q18 a b (q57 r hr) = 1-(r.val : ZMod (a*b))^2 :=
  Classical.choose_spec (q70 r hr)

theorem q59 (r : ZMod a) (hr : r^2=1) (B : Mat b) :
    (q1 a b r + q0 a b B).det = 1 ↔
      (r.val : ZMod b) * B.trace + (a : ZMod b) * B.det = q57 r hr := by
  have ht : B.trace = B 0 0 + B 1 1 := by simp [Matrix.trace,Fin.sum_univ_two]
  rw [q27,←ht,add_comm,←eq_sub_iff_add_eq,←q108 (a:=a) (b:=b) r hr]
  exact (q26 a b (Nat.pos_of_ne_zero (NeZero.ne a))).eq_iff

noncomputable def q50 (r : ZMod a) (hr : r^2=1)
    (g : (ZMod b)ˣ) (d : ZMod b) : ZMod b :=
  (↑(g⁻¹) : ZMod b) * (q57 r hr - (a : ZMod b) * d)

theorem q65 (r : ZMod a) (hr : r^2=1)
    (g : (ZMod b)ˣ) (hg : (↑g : ZMod b) = (r.val : ZMod b)) (t d : ZMod b) :
    (r.val : ZMod b)*t+(a : ZMod b)*d = q57 r hr ↔
      t = q50 r hr g d := by
  rw [← hg, ←eq_sub_iff_add_eq]
  constructor
  · intro h
    unfold q50
    rw [← h, ←mul_assoc, ←Units.val_mul, inv_mul_cancel, Units.val_one,one_mul]
  · rintro rfl
    unfold q50
    rw [←mul_assoc, ←Units.val_mul, mul_inv_cancel, Units.val_one,one_mul]

end A364847Residual

namespace A364847Canonical
open OMA.S_oeis_a364847 A364847Orbit A364847Residual ScalarStrata Matrix

variable {p i k : ℕ} [NeZero p]

theorem q20 (hp : p.Prime) (hi : 0 < i) (hk : 0 < k)
    (r : q64 (p^i)) : IsUnit (r.val.val : ZMod (p^k)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hred : q16 (p:=p) hi r.val = (r.val.val : ZMod p) := by
    have hv := ZMod.natCast_zmod_val r.val
    calc
      _ = q16 hi (r.val.val : ZMod (p^i)) := congrArg (q16 hi) hv.symm
      _ = _ := map_natCast _ _
  have hq : (r.val.val : ZMod p)^2 = 1 := by
    simpa only [map_pow,map_one,hred] using congrArg (q16 (p:=p) hi) r.property
  apply q23 hp hk
  rw [map_natCast]
  intro h
  rw [h] at hq
  have hh : (0 : ZMod p) = 1 := by simpa only [zero_pow two_ne_zero] using hq
  exact zero_ne_one hh

noncomputable def q10 (hp : p.Prime)
    (r : q64 (p^i)) (q : ZMod (p^k)) : Mat (p^k) :=
  if hk : 0 < k then
    if hi : 0 < i then
      q6 (q50 r.val r.property (q20 hp hi hk r).unit q) q
    else
      q6 q 1
  else 0

private theorem q73 (r : q64 (p^0)) (B : Mat (p^k)) :
    (q1 (p^0) (p^k) r.val + q0 (p^0) (p^k) B).det = 1 ↔ B.det = 1 := by
  have hr : r.val.val = 0 := by
    have ht := ZMod.val_lt r.val
    simpa only [pow_zero,Nat.lt_one_iff] using ht
  have he : (q1 (p^0) (p^k) r.val + q0 (p^0) (p^k) B).det =
      q18 (p^0) (p^k) B.det := by
    rw [q27,hr]
    norm_num
  have h1 : q18 (p^0) (p^k) (1 : ZMod (p^k)) = 1 := by
    calc
      _ = ((p^0 * 1 : ℕ) : ZMod (p^0 * p^k)) := by simpa only [Nat.cast_one] using (q17 (p^0) (p^k) 1)
      _ = 1 := by
        have hh : p^0 * 1 = (1:ℕ) := by simp
        simpa only [Nat.cast_one] using congrArg (fun x : ℕ => (x : ZMod (p^0 * p^k))) hh
  nth_rewrite 1 [he,←h1]
  exact (q26 (p^0) (p^k) (by simp)).eq_iff

theorem q123 (hp : p.Prime)
    (r : q64 (p^i)) (q : ZMod (p^k)) :
    (q1 (p^i) (p^k) r.val + q0 (p^i) (p^k) (q10 hp r q)).det = 1 := by
  by_cases hk : 0 < k
  · by_cases hi : 0 < i
    · let u := (q20 hp hi hk r).unit
      have hu : (↑u : ZMod (p^k)) = (r.val.val : ZMod (p^k)) :=
        (q20 hp hi hk r).unit_spec
      apply (q59 r.val r.property _).mpr
      simp only [q10,dif_pos hk,dif_pos hi,q48,q36]
      exact (q65 r.val r.property u hu _ _).mpr rfl
    · have h0 : i = 0 := by omega
      subst i
      rw [q10,dif_pos hk,dif_neg hi]
      exact (q73 r _).mpr (q36 q 1)
  · have h0 : k = 0 := by omega
    subst k
    let _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    apply (q59 r.val r.property _).mpr
    exact Subsingleton.elim _ _

theorem q101 (hp : p.Prime) (hk : 0 < k)
    (r : q64 (p^i)) (q : ZMod (p^k)) :
    ¬ q3 ((q10 hp r q).map (q16 hk)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hi : 0 < i
  · simp only [q10,dif_pos hk,dif_pos hi]
    exact q30 _ _ _
  · simp only [q10,dif_pos hk,dif_neg hi]
    exact q30 _ _ _

theorem q74 (hp : p.Prime) (hk : 0 < k)
    (r : q64 (p^i)) (B : Mat (p^k))
    (hd : (q1 (p^i) (p^k) r.val + q0 (p^i) (p^k) B).det = 1) :
    ∃ q, q10 hp r q = q6 B.trace B.det := by
  by_cases hi : 0 < i
  · let u := (q20 hp hi hk r).unit
    have hu : (↑u : ZMod (p^k)) = (r.val.val : ZMod (p^k)) :=
      (q20 hp hi hk r).unit_spec
    have ht := (q65 r.val r.property u hu B.trace B.det).mp
      ((q59 r.val r.property B).mp hd)
    refine ⟨B.det,?_⟩
    simp only [q10,dif_pos hk,dif_pos hi]
    rw [ht]
  · have h0 : i = 0 := by omega
    subst i
    have hB := (q73 r B).mp hd
    refine ⟨B.trace,?_⟩
    simp only [q10,dif_pos hk,dif_neg hi,hB]

theorem q75 (hp : p.Prime)
    (r : q64 (p^i)) (q q' : ZMod (p^k))
    (g : q9 (p^k)) (h : q10 hp r q' = q2 g (q10 hp r q)) : q' = q := by
  by_cases hk : 0 < k
  · by_cases hi : 0 < i
    · have eq := (congrArg Matrix.det h).trans (q122 g (q10 hp r q))
      simpa only [q10,dif_pos hk,dif_pos hi,q36] using eq
    · have eq := (congrArg Matrix.trace h).trans (q106 g (q10 hp r q))
      simpa only [q10,dif_pos hk,dif_neg hi,q48] using eq
  · have h0 : k = 0 := by omega
    subst k
    let _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _

end A364847Canonical

namespace ScalarStrata
open Matrix A364847Orbit

theorem q39 (p m i : ℕ) (hi : i ≤ m) : p^m = p^i * p^(m-i) := by
  rw [← pow_add, Nat.add_sub_of_le hi]

def q31 (p m i : ℕ) [NeZero p] (hi : i ≤ m) (r : ZMod (p^i))
    (B : M (p^(m-i))) : M (p^m) :=
  q8 (q39 p m i hi).symm
    (q1 (p^i) (p^(m-i)) r + q0 (p^i) (p^(m-i)) B)

@[simp] theorem q13 (p m i : ℕ) [NeZero p] (hi : i ≤ m)
    (r : ZMod (p^i)) (B : M (p^(m-i))) :
    q5 p m i hi (q31 p m i hi r B) =
      q1 (p^i) (p^(m-i)) r + q0 (p^i) (p^(m-i)) B := by
  exact (q87
    (q39 p m i hi).symm (q39 p m i hi) _).trans (q110 _)

lemma q113 (p m i : ℕ) [NeZero p] (hi : i ≤ m)
    (r : ZMod (p^i)) (B : M (p^(m-i)))
    (hB : ∀ hj : i+1 ≤ m, ¬ q3 (B.map (q79 (p^(m-i)) p (dvd_pow_self p (by omega))))) :
    q3 (q7 p m i hi (q31 p m i hi r B)) ∧
      ∀ hj : i+1 ≤ m, ¬ q3 (q7 p m (i+1) hj (q31 p m i hi r B)) :=
  q95 p m i hi _ r B (q13 ..) hB

theorem q102 (p m i j : ℕ) [NeZero p] (hi : i ≤ m) (hj : j ≤ m)
    (A B : M (p^m)) (P : q62 (p^m)) (he : B = q4 A P)
    (hA : q3 (q7 p m i hi A) ∧
      ∀ hi' : i+1 ≤ m, ¬ q3 (q7 p m (i+1) hi' A))
    (hB : q3 (q7 p m j hj B) ∧
      ∀ hj' : j+1 ≤ m, ¬ q3 (q7 p m (j+1) hj' B)) :
    i = j := by
  subst B
  refine q81 p m i j hi hj A hA.1 ?_ hA.2 ?_
  · exact (q38 p m j hj A P).mp hB.1
  · intro h hscalar
    exact hB.2 h ((q38 p m (j+1) h A P).mpr hscalar)

lemma q60 (p m i : ℕ) [NeZero p] (hi : i ≤ m)
    (r s : ZMod (p^i)) (B C : M (p^(m-i))) (P : q62 (p^m))
    (h : q31 p m i hi s C = q2 P (q31 p m i hi r B)) :
    s = r ∧ ∃ Q : q62 (p^(m-i)), C = q2 Q B := by
  have hf := congrArg (q5 p m i hi) h
  change q5 p m i hi (q31 p m i hi s C) =
    q5 p m i hi (q4 (q31 p m i hi r B) P) at hf
  rw [q40, q13, q13] at hf
  let P' : q62 (p^i * p^(m-i)) :=
    Matrix.GeneralLinearGroup.map (ZMod.ringEquivCongr (q39 p m i hi)).toRingHom P
  change q1 (p^i) (p^(m-i)) s + q0 (p^i) (p^(m-i)) C =
    q2 P' (q1 (p^i) (p^(m-i)) r + q0 (p^i) (p^(m-i)) B) at hf
  obtain ⟨hs,hC⟩ := A364847Residual.conj_centered_scaled_invariants P' r s B C hf
  exact ⟨hs,_,hC⟩

end ScalarStrata

namespace A364847DepthRep
open A364847Orbit ScalarStrata A364847Canonical OMA.S_oeis_a364847

noncomputable def q14 {p m : ℕ} [NeZero p] (hp : p.Prime)
    (c : q12 p m) : Mat (p^m) :=
  q31 p m c.1.val (Nat.le_of_lt_succ c.1.isLt) c.2.1.val (q10 hp c.2.1 c.2.2)

theorem q51 {p m : ℕ} [NeZero p] (hp : p.Prime) (c : q12 p m) :
    q3 (q7 p m c.1.val (Nat.le_of_lt_succ c.1.isLt) (q14 hp c)) ∧
      ∀ h : c.1.val+1 ≤ m, ¬ q3 (q7 p m (c.1.val+1) h (q14 hp c)) := by
  unfold q14
  refine q113 p m _ _ _ _ ?_
  intro h
  exact q101 hp (by omega : 0 < m-c.1.val) c.2.1 c.2.2

theorem q103 {p m : ℕ} [NeZero p] (hp : p.Prime)
    (c d : q12 p m) (h : ∃ g : q9 (p^m), q14 hp d = q2 g (q14 hp c)) :
    c = d := by
  obtain ⟨g,hg⟩ := h
  have hi := q102 p m c.1 d.1 _ _ _ _ g hg
    (q51 hp c) (q51 hp d)
  rcases c with ⟨i,r,q⟩
  rcases d with ⟨j,s,v⟩
  have hij : i = j := Fin.ext hi
  subst j
  have he := q60 p m i.val (Nat.le_of_lt_succ i.isLt)
    r.val s.val (q10 hp r q) (q10 hp s v) g hg
  obtain ⟨hrs,Q,hQ⟩ := he
  have hs : s = r := Subtype.ext hrs
  subst s
  have hv := q75 hp r q v Q hQ
  subst v
  rfl

end A364847DepthRep

namespace A364847Exhaust

open OMA.S_oeis_a364847 A364847Orbit A364847Residual ScalarStrata Matrix

/-- Lifting a q79-level conjugation, followed by reversing it in the full ring. -/
theorem q76 {p m i : ℕ} [NeZero p] (hp : p.Prime) (hi : i ≤ m)
    (r : ZMod (p^i)) (A C : Mat (p^m)) (B D : Mat (p^(m-i)))
    (ha : q5 p m i hi A = q1 (p^i) (p^(m-i)) r + q0 (p^i) (p^(m-i)) B)
    (hc : q5 p m i hi C = q1 (p^i) (p^(m-i)) r + q0 (p^i) (p^(m-i)) D)
    (hBD : B = D ∨ (0 < m-i ∧ ∃ g : q9 (p^(m-i)), D = q4 B g)) :
    ∃ g : q9 (p^m), A = q2 g C := by
  have hmod : p^m = p^i * p^(m-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  have hf_inj : Function.Injective (q5 p m i hi) := q88 hmod
  rcases hBD with hBD | ⟨hk,g,hg⟩
  · have h : A = C := hf_inj (by rw [ha,hc,hBD])
    exact ⟨1, h.trans (q68 C).symm⟩
  · obtain ⟨P, hP⟩ := q58 (i:=i) hp hk g
    let e := ZMod.ringEquivCongr hmod
    let H := GeneralLinearGroup.map e.symm.toRingHom P
    have hH : GeneralLinearGroup.map e.toRingHom H = P := by
      apply Units.ext
      ext a b
      change e (e.symm (P a b)) = P a b
      exact e.apply_symm_apply _
    have hAC : q4 A H = C := by
      apply hf_inj
      rw [q40,ha]
      change q4 _ (GeneralLinearGroup.map e.toRingHom H) = q5 p m i hi C
      rw [hH]
      change q2 P (q1 (p^i) (p^(m-i)) r + q0 (p^i) (p^(m-i)) B) = _
      rw [q44]
      change q1 (p^i) (p^(m-i)) r +
        q0 (p^i) (p^(m-i)) (q4 B (GeneralLinearGroup.map (q25 _ _) P)) = _
      rw [hP, ← hg, hc]
    refine ⟨H⁻¹, ?_⟩
    change A = q4 C H⁻¹
    rw [← hAC,q53]

theorem q90 {p m : ℕ} [NeZero p] (hp : p.Prime)
    (resid : ∀ i : Fin (m+1), q64 (p^i.val) → ZMod (p^(m-i.val)) → Mat (p^(m-i.val)))
    (rep : q12 p m → Mat (p^m))
    (hrep : ∀ (i : Fin (m+1)) (r : q64 (p^i.val)) (q : ZMod (p^(m-i.val))),
      q5 p m i.val (Nat.le_of_lt_succ i.isLt) (rep ⟨i,r,q⟩) =
        q1 (p^i.val) (p^(m-i.val)) r.val + q0 (p^i.val) (p^(m-i.val)) (resid i r q))
    (hresid : ∀ (i : Fin (m+1)) (r : q64 (p^i.val)) (B : Mat (p^(m-i.val))),
      0 < m-i.val →
      (q1 (p^i.val) (p^(m-i.val)) r.val + q0 (p^i.val) (p^(m-i.val)) B).det = 1 →
      ∃ q, resid i r q = q6 B.trace B.det)
    (A : Mat (p^m)) (hd : A.det = 1) :
    ∃ c, ∃ g, A = q2 g (rep c) := by
  obtain ⟨i,hi,r,B,he,hreg⟩ := q77 p m A
  let j : Fin (m+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have he1 : (q1 (p^i) (p^(m-i)) r + q0 (p^i) (p^(m-i)) B).det = 1 := by
    rw [← he, q46]
    exact hd
  let R : q64 (p^i) := ⟨r, q107 r B he1⟩
  by_cases hk : 0 < m-i
  · obtain ⟨q,hq⟩ := hresid j R B hk he1
    have hn : ¬ ∃ a : ZMod p, B.map (q16 hk) = Matrix.scalar (Fin 2) a :=
      hreg (by omega)
    obtain ⟨g,hg⟩ := q71 hp hk B hn
    refine ⟨⟨j,R,q⟩, q76 hp hi r A (rep ⟨j,R,q⟩) B (resid j R q) he (hrep j R q) ?_⟩
    exact Or.inr ⟨hk,g,hq.trans hg⟩
  · have hz : m-i = 0 := by omega
    let : Subsingleton (ZMod (p^(m-i))) := by rw [hz,pow_zero]; infer_instance
    let q : ZMod (p^(m-i)) := 0
    refine ⟨⟨j,R,q⟩, q76 hp hi r A (rep ⟨j,R,q⟩) B (resid j R q) he (hrep j R q) ?_⟩
    exact Or.inl (Subsingleton.elim _ _)

end A364847Exhaust

namespace A364847Exhaust

open OMA.S_oeis_a364847 A364847Orbit A364847Canonical A364847DepthRep ScalarStrata Matrix

theorem canonicalRep_exhaust {p m : ℕ} [NeZero p] (hp : p.Prime) (A : Mat (p^m)) (hd : A.det = 1) :
    ∃ c, ∃ g, A = q2 g (q14 hp c) := by
  refine q90 hp (fun _ r q => q10 hp r q) (q14 hp) ?_ ?_ A hd
  · intro i r q
    exact q13 p m i.val (Nat.le_of_lt_succ i.isLt) r.val (q10 hp r q)
  · intro i r B hk hB
    exact q74 hp hk r B hB

end A364847Exhaust

open Matrix

namespace A364847CRT
open OMA.S_oeis_a364847

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def orb {R} [CommRing R] (A : Mat R) : Set (Mat R) :=
  {B | ∃ P : (Mat R)ˣ, B = (↑P⁻¹ : Mat R) * A * ↑P}

def q34 (R) [CommRing R] : Set (Set (Mat R)) :=
  {S | ∃ A : Mat R, A.det = 1 ∧ S = orb A}

def q66 (R) [CommRing R] : Set R := {x | x ^ 2 = 1}

variable {R T U : Type*} [CommRing R] [CommRing T] [CommRing U]

def q129 : Mat (R × T) ≃+* Mat R × Mat T where
  toFun A := (A.map Prod.fst, A.map Prod.snd)
  invFun A := fun i j => (A.1 i j, A.2 i j)
  left_inv A := by ext <;> rfl
  right_inv A := by rcases A with ⟨f,g⟩; rfl
  map_add' A B := rfl
  map_mul' A B := by
    exact Prod.ext ((RingHom.fst R T).mapMatrix.map_mul A B)
      ((RingHom.snd R T).mapMatrix.map_mul A B)

private def q15 (e : R ≃+* T × U) : Mat R ≃+* Mat T × Mat U :=
  e.mapMatrix.trans q129

private def q37 (e : R ≃+* T × U) : (Mat R)ˣ ≃* (Mat T)ˣ × (Mat U)ˣ :=
  (Units.mapEquiv (q15 e).toMulEquiv).trans MulEquiv.prodUnits

private lemma q114 (e : R ≃+* T × U) (A : Mat R) :
    A.det = 1 ↔ ((q15 e A).1).det = 1 ∧ ((q15 e A).2).det = 1 := by
  have h₁ := ((RingHom.fst T U).comp e.toRingHom).map_det A
  have h₂ := ((RingHom.snd T U).comp e.toRingHom).map_det A
  change (e A.det).1 = ((q15 e A).1).det at h₁
  change (e A.det).2 = ((q15 e A).2).det at h₂
  rw [← h₁, ← h₂]
  constructor
  · intro h; rw [h,map_one]; exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply e.injective
    rw [map_one]
    exact Prod.ext h₁ h₂

private lemma q131 (e : R ≃+* T × U) (A B : Mat R) :
    B ∈ orb A ↔ (q15 e B).1 ∈ orb (q15 e A).1 ∧ (q15 e B).2 ∈ orb (q15 e A).2 := by
  have q4 (P : (Mat R)ˣ) :
      q15 e ((↑P⁻¹ : Mat R) * A * ↑P) =
        ((↑(q37 e P).1⁻¹ : Mat T) * (q15 e A).1 * ↑(q37 e P).1,
         (↑(q37 e P).2⁻¹ : Mat U) * (q15 e A).2 * ↑(q37 e P).2) := by
    simp only [map_mul]
    rfl
  constructor
  · rintro ⟨P,rfl⟩
    rw [q4]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩
    let u := (q37 e).symm (P,Q)
    refine ⟨u,(q15 e).injective ?_⟩
    rw [q4]
    have h : q37 e u = (P,Q) := (q37 e).apply_symm_apply _
    rw [h]
    exact Prod.ext hP hQ

private def q132 (e : R ≃+* T × U) : Set (Mat T) × Set (Mat U) → Set (Mat R) :=
  fun p => (q15 e) ⁻¹' (p.1 ×ˢ p.2)

private lemma q115 (e : R ≃+* T × U) (A : Mat R) :
    q132 e (orb (q15 e A).1, orb (q15 e A).2) = orb A :=
  Set.ext (fun B => (q131 e A B).symm)

private lemma q127 (A : Mat R) : A ∈ orb A :=
  ⟨1, by simp⟩

private lemma q32 {S : Set (Mat R)} (h : S ∈ q34 R) : S.Nonempty := by
  obtain ⟨A,_,rfl⟩ := h
  exact ⟨A,q127 A⟩

private lemma q125 (e : R ≃+* T × U) :
    Set.BijOn (q132 e) (q34 T ×ˢ q34 U) (q34 R) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,t⟩ ⟨⟨A,hA,rfl⟩,⟨B,hB,rfl⟩⟩
    let C := (q15 e).symm (A,B)
    have hC : q15 e C = (A,B) := (q15 e).apply_symm_apply _
    refine ⟨C,(q114 e C).2 (by rw [hC]; exact ⟨hA,hB⟩),?_⟩
    simpa only [hC] using q115 e C
  · rintro ⟨s,t⟩ ⟨hs,ht⟩ ⟨s',t'⟩ ⟨hs',ht'⟩ h
    obtain ⟨x,hx⟩ := q32 hs
    obtain ⟨y,hy⟩ := q32 ht
    obtain ⟨x',hx'⟩ := q32 hs'
    obtain ⟨y',hy'⟩ := q32 ht'
    have eq : s ×ˢ t = s' ×ˢ t' := by
      apply Set.preimage_injective.mpr (q15 e).surjective
      exact h
    have test (A : Mat T) (B : Mat U) : A ∈ s ∧ B ∈ t ↔ A ∈ s' ∧ B ∈ t' :=
      Set.ext_iff.mp eq (A,B)
    exact Prod.ext
      (Set.ext (fun A => ⟨fun hA => ((test A y).1 ⟨hA,hy⟩).1,
        fun hA => ((test A y').2 ⟨hA,hy'⟩).1⟩))
      (Set.ext (fun B => ⟨fun hB => ((test x B).1 ⟨hx,hB⟩).2,
        fun hB => ((test x' B).2 ⟨hx',hB⟩).2⟩))
  · rintro S ⟨A,ha,rfl⟩
    exact ⟨(orb (q15 e A).1,orb (q15 e A).2),
      ⟨⟨_,((q114 e A).1 ha).1,rfl⟩,⟨_,((q114 e A).1 ha).2,rfl⟩⟩,q115 e A⟩

theorem q133 {m n : ℕ} (h : m.Coprime n) : a (m*n) = a m * a n := by
  change (q34 (ZMod (m*n))).ncard = (q34 (ZMod m)).ncard * (q34 (ZMod n)).ncard
  rw [← Set.ncard_prod]
  exact (q125 (ZMod.chineseRemainder h)).ncard_eq.symm

theorem q134 {m n : ℕ} (h : m.Coprime n) : s (m*n) = s m * s n := by
  let e := ZMod.chineseRemainder h
  change (q66 (ZMod (m*n))).ncard = (q66 (ZMod m)).ncard * (q66 (ZMod n)).ncard
  rw [← Set.ncard_prod]
  have iff (a : ZMod (m*n)) : a ∈ q66 _ ↔ e a ∈ (q66 (ZMod m) ×ˢ q66 (ZMod n)) := by
    change a^2 = 1 ↔ (e a).1^2 = 1 ∧ (e a).2^2 = 1
    rw [← e.injective.eq_iff, map_pow, map_one]
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · rintro ⟨h,k⟩
      exact Prod.ext h k
  apply Set.BijOn.ncard_eq (f := e)
  exact ⟨fun a ha => (iff a).1 ha, e.injective.injOn, fun b hb => by
    obtain ⟨a,rfl⟩ := e.surjective b
    exact ⟨a,(iff a).2 hb,rfl⟩⟩

noncomputable abbrev rhs (n : ℕ) := ∑ d ∈ n.divisors, d * s (n/d)

theorem q130 {m n : ℕ} (h : m.Coprime n) : rhs (m*n) = rhs m * rhs n := by
  classical
  unfold rhs
  rw [h.divisors_mul, Finset.sum_map, Finset.sum_mul_sum]
  rw [← Finset.sum_product' m.divisors n.divisors (fun x y => (x * s (m/x)) * (y * s (n/y)))]
  rw [← Finset.sum_attach ((m.divisors) ×ˢ (n.divisors)) (fun p => (p.1 * s (m/p.1)) * (p.2 * s (n/p.2)))]
  apply Finset.sum_congr rfl
  rintro ⟨⟨x,y⟩,hp⟩ _
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  change (x*y) * s (m*n/(x*y)) = (x*s (m/x))*(y*s (n/y))
  have xd := (Nat.mem_divisors.mp hx).1
  have yd := (Nat.mem_divisors.mp hy).1
  have xp : 0 < x := Nat.pos_of_dvd_of_pos xd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hx).2)
  have yp : 0 < y := Nat.pos_of_dvd_of_pos yd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hy).2)
  have q : m*n/(x*y) = (m/x)*(n/y) := by
    apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos xp yp)
    calc
      m*n = (x*(m/x))*(y*(n/y)) := by rw [Nat.mul_div_cancel' xd, Nat.mul_div_cancel' yd]
      _ = (x*y)*((m/x)*(n/y)) := by ac_rfl
  rw [q,q134 (Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd xd) (Nat.div_dvd_of_dvd yd) h)]
  ac_rfl

theorem q25 (hp : ∀ p k : ℕ, p.Prime → a (p^k) = rhs (p^k)) :
    ∀ n : ℕ, 1 ≤ n → a n = rhs n := by
  apply Nat.recOnPrimeCoprime
  · omega
  · intro p k prime _
    exact hp p k prime
  · intro m n hm hn h ih₁ ih₂ _
    rw [q133 h,q130 h,ih₁ (by omega),ih₂ (by omega)]

theorem one : a 1 = rhs 1 := by
  have hr : q66 (ZMod 1) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have ho : ∀ A : Mat (ZMod 1), orb A = {0} := by
    intro A
    ext B
    simp only [Set.mem_singleton_iff]
    exact ⟨fun _ => Subsingleton.elim _ _,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩
  have hc : q34 (ZMod 1) = {{0}} := by
    ext S
    simp only [Set.mem_singleton_iff]
    change (∃ A : Mat (ZMod 1), A.det = 1 ∧ S = orb A) ↔ S = {0}
    simp only [ho]
    exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨0,Subsingleton.elim _ _,h⟩⟩
  have hs : s 1 = 1 := by
    change (q66 (ZMod 1)).ncard = 1
    rw [hr,Set.ncard_univ]
    exact Nat.card_unique
  change (q34 (ZMod 1)).ncard = rhs 1
  simp [hc,rhs,hs]

theorem reducePos (hp : ∀ p k : ℕ, p.Prime → 0 < k → a (p^k) = rhs (p^k)) :
    ∀ n : ℕ, 1 ≤ n → a n = rhs n := by
  apply q25
  intro p k h
  by_cases hk : k = 0
  · simpa [hk] using one
  · exact hp p k h (Nat.pos_of_ne_zero hk)


end A364847CRT

namespace A364847Proof
open OMA.S_oeis_a364847 A364847Orbit A364847Canonical A364847DepthRep ScalarStrata

theorem solution : type_of% @OMA.S_oeis_a364847.main := by
  apply A364847CRT.reducePos
  intro p k hp _
  let _ : NeZero p := ⟨hp.ne_zero⟩
  refine q82 hp (q14 hp) ?_ (A364847Exhaust.canonicalRep_exhaust hp)
    (q103 hp)
  intro c
  apply (q46 (Nat.le_of_lt_succ c.1.isLt) _).mp
  unfold q14
  rw [q13]
  exact q123 hp c.2.1 c.2.2

end A364847Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364847.main := A364847Proof.solution
