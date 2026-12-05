import OMAStatements.S_mo_186352

namespace CiglerWeights

open OMA.S_mo_186352
open scoped BigOperators

variable {N : ℕ}
abbrev Square (N : ℕ) := Matrix (Fin (N+1)) (Fin (N+1)) ℚ

def lower (A : Square N) : Prop := ∀ i j, i < j → A i j = 0

def coherent (w : Square N) : Prop :=
  (∀ i, w i i = 1) ∧ ∀ i j k, j ≤ i → k ≤ j → w i j * w j k = w i k

def scale (w A : Square N) : Square N := fun i j => w i j * A i j

theorem lower_one : lower (1 : Square N) := by
  intro i j hij
  simp [ne_of_lt hij]

theorem lower_sub_one {A : Square N} (ha : lower A) : lower (A-1) := by
  intro i j hij
  simp [ha i j hij, ne_of_lt hij]

theorem lower_mul {A B : Square N} (ha : lower A) (hb : lower B) : lower (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : i < k
  · simp [ha i k h]
  · simp [hb k j (lt_of_le_of_lt (le_of_not_gt h) hij)]

theorem lower_pow {A : Square N} (ha : lower A) (q : ℕ) : lower (A^q) := by
  induction q with
  | zero => simpa using (lower_one (N := N))
  | succ q ih => simpa [pow_succ] using lower_mul ih ha

theorem scale_one {w : Square N} (hw : coherent w) : scale w 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [scale, hw.1]
  · simp [scale, h]

theorem scale_sub_one {w : Square N} (hw : coherent w) (A : Square N) :
    scale w (A-1) = scale w A - 1 := by
  have e := scale_one hw
  ext i j
  have z := congrFun (congrFun e i) j
  change w i j * (1 : Square N) i j = _ at z
  simp only [scale, Matrix.sub_apply, mul_sub, z]

theorem scale_mul {w A B : Square N} (hw : coherent w) (ha : lower A) (hb : lower B) :
    scale w (A*B) = scale w A * scale w B := by
  ext i j
  simp only [scale, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i < k
  · simp [ha i k h]
  by_cases h' : k < j
  · simp [hb k j h']
  rw [← hw.2 i k j (le_of_not_gt h) (le_of_not_gt h')]
  ring

theorem scale_pow {w A : Square N} (hw : coherent w) (ha : lower A) (q : ℕ) :
    scale w (A^q) = (scale w A)^q := by
  induction q with
  | zero => simpa using scale_one hw
  | succ q ih => simp only [pow_succ, scale_mul hw (lower_pow ha q) ha, ih]

theorem scale_log {w A : Square N} (hw : coherent w) (ha : lower A) :
    scale w (matrixLog A) = matrixLog (scale w A) := by
  ext i j
  simp only [scale, matrixLog, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have e := scale_pow hw (lower_sub_one ha) (q+1)
  rw [scale_sub_one hw] at e
  have z := congrFun (congrFun e i) j
  change w i j * ((A-1)^(q+1)) i j = _ at z
  change w i j * (_ * _) = _ * ((scale w A - 1)^(q+1)) i j
  rw [← z]
  ring

end CiglerWeights

namespace CiglerSubstitution

open PowerSeries CiglerWeights

abbrev Series := PowerSeries ℚ

noncomputable def subMat (s : Series) (N : ℕ) : Square N :=
  fun i j => PowerSeries.coeff i.val (s ^ j.val)

theorem low_coeff {s : Series} (hs : constantCoeff s = 0) {d i : ℕ}
    (hi : i < d) : coeff i (s^d) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hs) d) i hi

theorem truncated_subst {s : Series} (hs : constantCoeff s = 0) (f : Series)
    {N : ℕ} (i : Fin (N+1)) :
    coeff i.val (f.subst s) = ∑ k : Fin (N+1), coeff i.val (s^k.val) * coeff k.val f := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hs)]
  let u := fun k : ℕ => coeff k f • coeff i.val (s^k)
  have hsup : Function.support u ⊆ (Finset.range (N+1) : Set ℕ) := by
    intro k hk
    by_contra h
    have hi := i.isLt
    have hnk : N+1 ≤ k := by simpa using h
    exact hk (by simp [u, low_coeff hs (by omega : i.val < k)])
  rw [finsum_eq_sum_of_support_subset _ hsup, ← Fin.sum_univ_eq_sum_range u]
  apply Finset.sum_congr rfl
  intro j _
  simp [u, smul_eq_mul, mul_comm]

theorem matrix_comp {s : Series} (hs : constantCoeff s = 0) (t : Series) (N : ℕ) :
    subMat s N * subMat t N = subMat (t.subst s) N := by
  ext i j
  rw [Matrix.mul_apply]
  change _ = coeff i.val ((t.subst s)^j.val)
  rw [← PowerSeries.subst_pow (HasSubst.of_constantCoeff_zero' hs), truncated_subst hs]
  rfl

theorem matrix_variable (N : ℕ) : subMat (X : Series) N = 1 := by
  ext i j
  simp [subMat, PowerSeries.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

noncomputable def iterateSeries (s : Series) : ℕ → Series
  | 0 => X
  | n+1 => (iterateSeries s n).subst s

theorem subMat_pow {s : Series} (hs : constantCoeff s = 0) (N n : ℕ) :
    (subMat s N)^n = subMat (iterateSeries s n) N := by
  induction n with
  | zero => simp [iterateSeries, matrix_variable]
  | succ n ih => rw [pow_succ', ih, matrix_comp hs]; rfl

theorem iterate_constant {s : Series} (hs : constantCoeff s = 0) (n : ℕ) :
    constantCoeff (iterateSeries s n) = 0 := by
  induction n with
  | zero => simp [iterateSeries]
  | succ n ih => exact PowerSeries.constantCoeff_subst_eq_zero hs _ ih

end CiglerSubstitution

namespace CiglerInterpolation

open Polynomial

noncomputable def binomialPoly (k : ℕ) : ℚ[X] :=
  C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k

theorem eval_binomialPoly (n k : ℕ) :
    (binomialPoly k).eval (n:ℚ) = n.choose k := by
  simp only [binomialPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have h : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem deriv_desc (k : ℕ) :
    ((descPochhammer ℚ (k+1)).derivative).eval 0 = (-1:ℚ)^k*k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right ℚ (k+1), derivative_mul]
    simp [ih, Nat.factorial_succ, pow_succ] <;> ring

theorem deriv_binomialPoly (k : ℕ) :
    ((binomialPoly (k+1)).derivative).eval 0 = (-1:ℚ)^k / (k+1 : ℕ) := by
  simp only [binomialPoly, derivative_C_mul, eval_mul, eval_C, deriv_desc, Nat.factorial_succ,
    Nat.cast_mul]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

end CiglerInterpolation

namespace CiglerFlow

open Polynomial CiglerInterpolation CiglerWeights OMA.S_mo_186352
open scoped BigOperators

variable {N : ℕ}

def unipotent (A : Square N) : Prop :=
  ∀ i j, i ≤ j → A i j = if i = j then 1 else 0

theorem strict_power {A : Square N} (ha : unipotent A) (k : ℕ)
    (i j : Fin (N+1)) (hij : i.val < j.val+k) : ((A-1)^k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have h : i ≠ j := by intro h; subst j; omega
    simp [h]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : i.val < l.val+k
    · simp [ih i l h]
    · have hlj : l ≤ j := by change l.val ≤ j.val; omega
      simp only [Matrix.sub_apply, ha l j hlj, Matrix.one_apply, sub_self, mul_zero]

noncomputable def flow (A : Square N) (i j : Fin (N+1)) : ℚ[X] :=
  ∑ k ∈ Finset.range (N+1), binomialPoly k * C (((A-1)^k) i j)

theorem flow_deriv (A : Square N) (i j : Fin (N+1)) :
    ((flow A i j).derivative).eval 0 = matrixLog A i j := by
  simp only [flow, derivative_sum, derivative_mul, derivative_C, mul_zero, add_zero,
    eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_range_succ']
  simp only [binomialPoly, Nat.factorial_zero, Nat.cast_one, inv_one, C_1,
    descPochhammer_zero, mul_one, derivative_one, eval_zero, zero_mul, add_zero] at *
  simp only [matrixLog, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← deriv_binomialPoly]
  rfl

theorem flow_at_nat {A : Square N} (ha : unipotent A) (n : ℕ) (i j : Fin (N+1)) :
    (flow A i j).eval (n:ℚ) = (A^n) i j := by
  let b := A-1
  have hbin := (Commute.one_right b).add_pow n
  have hA : b+1 = A := sub_add_cancel _ _
  rw [hA] at hbin
  simp only [one_pow, mul_one, ← nsmul_eq_mul', b] at hbin
  rw [hbin]
  simp only [flow, eval_finsetSum, eval_mul, eval_C, eval_binomialPoly, Matrix.sum_apply,
    Matrix.smul_apply]
  simp only [nsmul_eq_mul]
  let f := fun k : ℕ => (n.choose k : ℚ) * (((A-1)^k) i j)
  change ∑ k ∈ Finset.range (N+1), f k = ∑ k ∈ Finset.range (n+1), f k
  by_cases h : N ≤ n
  · apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : N+1 ≤ n+1)) _ (by simp)
    intro k hk
    have hN := (Finset.mem_sdiff.mp hk).2
    simp only [Finset.mem_range, not_lt] at hN
    have hi := i.isLt
    simp [f, strict_power ha k i j (by omega)]
  · symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega : n+1 ≤ N+1)) _ (by simp)
    intro k hk
    have hn := (Finset.mem_sdiff.mp hk).2
    simp only [Finset.mem_range, not_lt] at hn
    simp [f, Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem polynomial_ext_nat {p q : ℚ[X]} (h : ∀ n : ℕ, p.eval (n:ℚ) = q.eval (n:ℚ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro x ⟨n,rfl⟩
  exact h n

end CiglerFlow

namespace CiglerSeries

open PowerSeries CiglerSubstitution CiglerWeights CiglerFlow

noncomputable def f : Series := X * ((mk 1 : Series).subst ((X : Series)^2))

theorem constant_f : constantCoeff f = 0 := by simp [f]

theorem coefficient (i p : ℕ) :
    coeff i (f^(p+1)) =
      if p+1 ≤ i ∧ 2 ∣ (i-(p+1)) then ((p+(i-(p+1))/2).choose p : ℚ) else 0 := by
  rw [f,mul_pow,coeff_X_pow_mul', ← PowerSeries.subst_pow (HasSubst.X_pow (by decide : 2 ≠ 0)),
    mk_one_pow_eq_mk_choose_add]
  simp only [coeff_subst_X_pow (by decide : 2 ≠ 0), coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs <;> simp_all

theorem tangent (N : ℕ) : unipotent (subMat f N) := by
  intro i j h
  change coeff i.val (f^j.val) = _
  cases jp : j.val with
  | zero =>
    have ip : i.val = 0 := by change i.val ≤ j.val at h; omega
    have eq : i = j := Fin.ext (ip.trans jp.symm)
    simp [eq,jp]
  | succ p =>
    rw [coefficient]
    by_cases he : i = j
    · subst i
      simp [jp]
    · have lt : i < j := lt_of_le_of_ne h he
      change i.val < j.val at lt
      simp [he, show ¬p+1 ≤ i.val by omega]

theorem odd_column (p k : ℕ) :
    coeff (p+1+2*k) (f^(p+1)) = ((p+k).choose p : ℚ) := by
  rw [coefficient]
  simp

theorem odd_column_complement (p k : ℕ) :
    coeff (p+1+2*k) (f^(p+1)) = ((p+k).choose k : ℚ) := by
  rw [odd_column,Nat.choose_symm_add]

end CiglerSeries

namespace CiglerDerivation

open Polynomial CiglerWeights CiglerFlow CiglerSubstitution OMA.S_mo_186352

variable {N : ℕ}

def firstIndex (i : Fin (N+1)) (a : Fin (i.val+1)) : Fin (N+1) :=
  ⟨a.val, by have := a.isLt; have := i.isLt; omega⟩

def secondIndex (i : Fin (N+1)) (a : Fin (i.val+1)) : Fin (N+1) :=
  ⟨i.val - a.val, by have := i.isLt; omega⟩

theorem column_product {s : Series} (hs : s.constantCoeff = 0)
    (hu : unipotent (subMat s N)) (i j k jk : Fin (N+1)) (hjk : jk.val = j.val+k.val) :
    flow (subMat s N) i jk =
      ∑ a : Fin (i.val+1), flow (subMat s N) (firstIndex i a) j *
        flow (subMat s N) (secondIndex i a) k := by
  apply polynomial_ext_nat
  intro n
  simp only [eval_finsetSum, eval_mul, flow_at_nat hu, subMat_pow hs, subMat,
    firstIndex,secondIndex,hjk,pow_add,PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]

theorem flow_zero {A : Square N} (hu : unipotent A) (i j : Fin (N+1)) :
    (flow A i j).eval 0 = if i = j then 1 else 0 := by
  simpa [Matrix.one_apply] using flow_at_nat hu 0 i j

theorem entry_add {s : Series} (hs : s.constantCoeff = 0)
    (hu : unipotent (subMat s N)) (i j k jk : Fin (N+1))
    (hp : jk.val = j.val+k.val) (hij : jk ≤ i) :
    matrixLog (subMat s N) i jk =
      matrixLog (subMat s N) ⟨i.val-k.val,by have := i.isLt; omega⟩ j +
      matrixLog (subMat s N) ⟨i.val-j.val,by have := i.isLt; omega⟩ k := by
  let A := subMat s N
  have h := congrArg (fun p : ℚ[X] => p.derivative.eval 0) (column_product hs hu i j k jk hp)
  simp only [derivative_sum, derivative_mul, eval_finsetSum, eval_add, eval_mul,
    flow_deriv, flow_zero hu, Finset.sum_add_distrib] at h
  rw [h]
  congr 1
  · let target : Fin (i.val+1) := ⟨i.val-k.val,by omega⟩
    rw [Finset.sum_eq_single target]
    · have eq : secondIndex i target = k := by
        apply Fin.ext
        change i.val - (i.val - k.val) = k.val
        change jk.val ≤ i.val at hij
        omega
      simp [eq, firstIndex, target]
    · intro a _ hne
      have ne : secondIndex i a ≠ k := by
        intro e
        apply hne
        apply Fin.ext
        have hval := congrArg Fin.val e
        change i.val - a.val = k.val at hval
        change a.val = i.val-k.val
        have := a.isLt
        omega
      simp [ne]
    · simp
  · let target : Fin (i.val+1) := ⟨j.val,by change jk.val ≤ i.val at hij; omega⟩
    rw [Finset.sum_eq_single target]
    · have eq : firstIndex i target = j := Fin.ext rfl
      simp [eq,secondIndex,target]
    · intro a _ hne
      have ne : firstIndex i a ≠ j := by
        intro e
        have ev := congrArg (fun q : Fin (N+1) => q.val) e
        exact hne (Fin.ext ev)
      simp [ne]
    · simp

end CiglerDerivation

namespace CiglerRestriction

open CiglerWeights CiglerFlow OMA.S_mo_186352

variable {N M offset : ℕ}

def shift (hw : offset+M ≤ N) : Fin (M+1) ↪ Fin (N+1) where
  toFun i := ⟨offset+i.val,by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have e := congrArg Fin.val h
    change offset+i.val = offset+j.val at e
    omega

def window (hw : offset+M ≤ N) (A : Square N) : Square M :=
  fun i j => A (shift hw i) (shift hw j)

theorem window_one (hw : offset+M ≤ N) : window hw (1 : Square N) = 1 := by
  ext i j
  simp [window,Matrix.one_apply]

theorem window_mul (hw : offset+M ≤ N) {A B : Square N} (ha : lower A) (hb : lower B) :
    window hw (A*B) = window hw A * window hw B := by
  ext i j
  let g := fun q => A (shift hw i) q * B q (shift hw j)
  change (A*B) (shift hw i) (shift hw j) = _
  simp only [Matrix.mul_apply,window]
  change ∑ q, g q = ∑ q, g (shift hw q)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  by_cases lo : k.val < offset
  · have h : k < shift hw j := by change k.val < offset+j.val; omega
    simp [g,hb _ _ h]
  · have hi : offset+M < k.val := by
      by_contra! he
      apply hk
      refine Finset.mem_map.mpr ⟨⟨k.val-offset,by omega⟩,Finset.mem_univ _,?_⟩
      apply Fin.ext
      change offset+(k.val-offset) = k.val
      omega
    have h : shift hw i < k := by change offset+i.val < k.val; have := i.isLt; omega
    simp [g,ha _ _ h]

theorem window_pow (hw : offset+M ≤ N) {A : Square N} (ha : lower A) (n : ℕ) :
    window hw (A^n) = (window hw A)^n := by
  induction n with
  | zero => simpa using window_one hw
  | succ n ih => rw [pow_succ,pow_succ, window_mul hw (lower_pow ha n) ha,ih]

theorem window_unipotent (hw : offset+M ≤ N) {A : Square N} (ha : unipotent A) :
    unipotent (window hw A) := by
  intro i j hij
  have hl : shift hw i ≤ shift hw j := by change offset+i.val ≤ offset+j.val; omega
  simp [window,ha _ _ hl]

theorem window_log (hw : offset+M ≤ N) {A : Square N} (ha : unipotent A) :
    window hw (matrixLog A) = matrixLog (window hw A) := by
  have hl : lower A := by
    intro i j h
    simp [ha _ _ h.le, ne_of_lt h]
  ext i j
  have hflow : flow A (shift hw i) (shift hw j) = flow (window hw A) i j := by
    apply polynomial_ext_nat
    intro n
    simp only [flow_at_nat ha,flow_at_nat (window_unipotent hw ha)]
    exact congrFun (congrFun (window_pow hw hl n) i) j
  simpa only [flow_deriv,window] using congrArg (fun p : Polynomial ℚ =>
    p.derivative.eval 0) hflow

end CiglerRestriction

namespace CiglerMoments

open CiglerWeights CiglerFlow CiglerSubstitution CiglerDerivation CiglerRestriction CiglerSeries
open OMA.S_mo_186352

noncomputable def h (k : ℕ) : ℚ :=
  matrixLog (subMat f (2*k+1)) (Fin.last _) ⟨1,by omega⟩

theorem stable_first {N : ℕ} (k : ℕ) (hk : 2*k+1 ≤ N) :
    matrixLog (subMat f N) ⟨2*k+1,by omega⟩ ⟨1,by omega⟩ = h k := by
  have bound : 0+(2*k+1) ≤ N := by omega
  have win : window bound (subMat f N) = subMat f (2*k+1) := by
    ext i j
    simp [window, shift,subMat]
  have w := window_log bound (tangent N)
  rw [win] at w
  simpa [window, shift,h] using congrFun (congrFun w (Fin.last _)) (⟨1,by omega⟩ : Fin (2*k+1+1))

theorem odd_difference {N : ℕ} (p k : ℕ) (hp : p+1+2*k ≤ N) :
    matrixLog (subMat f N) ⟨p+1+2*k,by omega⟩ ⟨p+1,by omega⟩ = (p+1:ℕ)*h k := by
  induction p with
  | zero =>
    have b := stable_first (N:=N) k (by omega)
    simpa [add_comm] using b
  | succ p ih =>
    let i : Fin (N+1) := ⟨p+1+1+2*k,by omega⟩
    let j : Fin (N+1) := ⟨p+1,by omega⟩
    let one : Fin (N+1) := ⟨1,by omega⟩
    let jk : Fin (N+1) := ⟨p+1+1,by omega⟩
    have e := entry_add constant_f (tangent N) i j one jk rfl (by change p+1+1 ≤ p+1+1+2*k; omega)
    change matrixLog (subMat f N) i jk = _
    rw [e]
    have idx : (⟨i.val-one.val,by have := i.isLt; omega⟩ : Fin (N+1)) =
        ⟨p+1+2*k,by omega⟩ := by apply Fin.ext; dsimp [i,one]; omega
    have idy : (⟨i.val-j.val,by have := i.isLt; omega⟩ : Fin (N+1)) =
        ⟨2*k+1,by omega⟩ := by apply Fin.ext; dsimp [i,j]; omega
    rw [idx,idy]
    change matrixLog (subMat f N) _ ⟨p+1,_⟩ + matrixLog (subMat f N) _ ⟨1,_⟩ = _
    rw [ih (by omega),stable_first k (by omega)]
    push_cast
    ring

theorem commutes {N : ℕ} (A : Square N) : Commute A (matrixLog A) := by
  unfold matrixLog
  apply Commute.sum_right
  intro q _
  have hA := ((Commute.refl A).sub_right (Commute.one_right A)).pow_right (q+1)
  unfold Commute SemiconjBy at *
  rw [Matrix.mul_smul, Matrix.smul_mul, hA]

end CiglerMoments

namespace CiglerInitial

open PowerSeries CiglerMoments CiglerSeries CiglerSubstitution OMA.S_mo_186352

theorem tabulate (n j : ℕ) :
    coeff n (f^j) =
      if j=0 then (if n=0 then 1 else 0)
      else if j ≤ n ∧ 2 ∣ (n-j) then (((j-1+(n-j)/2).choose (j-1) : ℕ) : ℚ) else 0 := by
  cases j with
  | zero => simp [PowerSeries.coeff_one]
  | succ j => simpa using coefficient n j

def small : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1,0,0,0; 0,1,0,0; 0,0,1,0; 0,1,0,1]

theorem small_matrix : subMat f 3 = small := by
  ext i j
  change coeff i.val (f^j.val) = _
  rw [tabulate]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem zero : h 0 = 0 := by
  have m : subMat f 1 = 1 := by
    ext i j
    change coeff i.val (f^j.val) = _
    rw [tabulate]
    fin_cases i <;> fin_cases j <;> decide +kernel
  change matrixLog (subMat f 1) _ _ = 0
  rw [m]
  simp [matrixLog]

theorem one : h 1 = 1 := by
  change matrixLog (subMat f 3) _ _ = 1
  rw [small_matrix]
  decide +kernel

end CiglerInitial

namespace CiglerOdd

open PowerSeries CiglerSeries

def oddIndex (n : ℕ) : Fin (n+1) ↪ Fin (2*n+2) where
  toFun j := ⟨2*j.val+1,by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    have he := congrArg Fin.val e
    apply Fin.ext
    change 2*i.val+1=2*j.val+1 at he
    omega

theorem sum_odd (n : ℕ) (F : Fin (2*n+2) → ℚ)
    (hz : ∀ i : Fin (2*n+2), i.val%2 = 0 → F i = 0) :
    ∑ i, F i = ∑ j, F (oddIndex n j) := by
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hz
  by_contra h
  have b := i.isLt
  apply hi
  refine Finset.mem_map.mpr ⟨⟨i.val/2,by omega⟩,Finset.mem_univ _,?_⟩
  apply Fin.ext
  change 2*(i.val/2)+1=i.val
  omega

theorem first_even (i : ℕ) : coeff (2*i) f = 0 := by
  have hc := coefficient (2*i) 0
  simp only [zero_add,pow_one] at hc
  rw [hc,if_neg]
  omega

theorem first_odd (i : ℕ) : coeff (2*i+1) f = 1 := by
  simpa [add_comm] using odd_column 0 i

theorem even_column (n j : ℕ) : coeff (2*n+1) (f^(2*j)) = 0 := by
  cases j with
  | zero => simp [PowerSeries.coeff_one]
  | succ j =>
    rw [show 2*(j+1)=(2*j+1)+1 by omega, coefficient, if_neg]
    omega

theorem odd_column_entry (n j : ℕ) (hj : j ≤ n) :
    coeff (2*n+1) (f^(2*j+1)) = ((n+j).choose (2*j) : ℚ) := by
  have h := odd_column (2*j) (n-j)
  simpa only [show 2*j+1+2*(n-j)=2*n+1 by omega,
    show 2*j+(n-j)=n+j by omega] using h

end CiglerOdd

namespace CiglerConstants

open OMA.S_mo_186352

def leadingSum (h : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∑ j : Fin (t+1), (((t+3+(j.val+1)-2).choose (t+3-(j.val+1)) : ℕ) : ℚ) * h (j.val+1)

theorem split_sum (h : ℕ → ℚ) (t : ℕ) :
    (∑ j : Fin (t+3), (((t+3+(j.val+1)-2).choose (t+3-(j.val+1)) : ℕ) : ℚ) * h (j.val+1)) =
      leadingSum h t + (2*(t:ℚ)+3)*h (t+2) + h (t+3) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have a : t+3+(t+1+1)-2 = 2*t+3 := by omega
  have b : t+3-(t+1+1) = 1 := by omega
  have c : t+3-(t+2+1) = 0 := by omega
  rw [a,b,c,Nat.choose_one_right,Nat.choose_zero_right]
  push_cast
  simp [leadingSum, Nat.add_assoc]

theorem coefficient_recurrence {h : ℕ → ℚ} (hh : julia h) (t : ℕ) :
    (2*((t:ℚ)+1))*h (t+2) = - leadingSum h t := by
  have eqn := hh.2.2 (t+3) (by omega)
  rw [split_sum] at eqn
  have hs : t+3-1 = t+2 := by omega
  rw [hs] at eqn
  linarith

def canonical : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | t+2 => -(∑ j : Fin (t+1), (((t+3+(j.val+1)-2).choose (t+3-(j.val+1)) : ℕ) : ℚ) *
      canonical (j.val+1)) / (2*((t:ℚ)+1))
termination_by n => n
decreasing_by have := j.isLt; omega

theorem canonical_julia : julia canonical := by
  refine ⟨by rw [canonical], by rw [canonical], ?_⟩
  intro N hN
  match N with
  | 0 => omega
  | 1 => norm_num [canonical, Fin.sum_univ_succ]
  | 2 => norm_num [canonical, Fin.sum_univ_succ]
  | t+3 =>
    rw [split_sum]
    have hs : t+3-1 = t+2 := by omega
    rw [hs]
    have den : (2*((t:ℚ)+1)) ≠ 0 := by positivity
    have coeff : canonical (t+2) = -leadingSum canonical t / (2*((t:ℚ)+1)) := by
      rw [canonical, leadingSum]
    have eqn := (eq_div_iff den).mp coeff
    linarith

theorem unique_julia {h : ℕ → ℚ} (hh : julia h) : h = canonical := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [canonical] using hh.1
    | 1 => simpa [canonical] using hh.2.1
    | t+2 =>
      have eql : leadingSum h t = leadingSum canonical t := by
        unfold leadingSum
        apply Finset.sum_congr rfl
        intro j _
        rw [ih (j.val+1) (by have := j.isLt; omega)]
      have eqn := coefficient_recurrence hh t
      rw [eql, ← coefficient_recurrence canonical_julia t] at eqn
      exact mul_left_cancel₀ (by positivity) eqn

theorem existence_and_uniqueness : ∃! h : ℕ → ℚ, julia h :=
  ⟨canonical, canonical_julia, fun _ h => unique_julia h⟩

theorem second {h : ℕ → ℚ} (hh : julia h) : h 2 = -1/2 := by
  rw [unique_julia hh]
  norm_num [canonical, Fin.sum_univ_succ]

end CiglerConstants

namespace CiglerSecondDifference

open OMA.S_mo_186352

def left (h : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n+1), (2*(((n-j : ℕ) : ℚ))+1)*h j

def right (h : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n+1), (((n+j).choose (2*j) : ℕ) : ℚ)*h j

theorem left_diff (h : ℕ → ℚ) (n : ℕ) :
    left h (n+2) - 2*left h (n+1) + left h n = h (n+2) + h (n+1) := by
  unfold left
  rw [Finset.sum_range_succ _ (n+2), Finset.sum_range_succ _ (n+1),
    Finset.sum_range_succ (fun j => (2*(((n+1-j : ℕ) : ℚ))+1)*h j) (n+1)]
  have s : ∑ j ∈ Finset.range (n+1),
      ((2*(((n+2-j : ℕ) : ℚ))+1)*h j-2*((2*(((n+1-j : ℕ) : ℚ))+1)*h j)
        +(2*(((n-j : ℕ) : ℚ))+1)*h j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have jle : j ≤ n := by simpa using hj
    rw [show n+2-j = n-j+2 by omega, show n+1-j = n-j+1 by omega]
    push_cast
    ring
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at s
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, one_mul,
    show n+2-(n+1) = 1 by omega, Nat.cast_one]
  linarith

theorem two_pascal (n j : ℕ) :
    ((((n+2)+(j+1)).choose (2*(j+1)) : ℕ) : ℚ) -
       2*((((n+1)+(j+1)).choose (2*(j+1)) : ℕ) : ℚ) +
       (((n+(j+1)).choose (2*(j+1)) : ℕ) : ℚ) =
       (((n+(j+1)).choose (2*j) : ℕ) : ℚ) := by
  have a : (n+2)+(j+1) = n+(j+1)+1+1 := by omega
  have b : (n+1)+(j+1) = n+(j+1)+1 := by omega
  rw [a,b,show 2*(j+1) = 2*j+1+1 by omega]
  simp only [Nat.choose_succ_succ,Nat.cast_add]
  ring

theorem right_diff (h : ℕ → ℚ) (h0 : h 0 = 0) (n : ℕ) :
    right h (n+2) - 2*right h (n+1) + right h n =
      ∑ j : Fin (n+2), ((((n+2)+(j.val+1)-2).choose ((n+2)-(j.val+1)) : ℕ) : ℚ) * h (j.val+1) := by
  let term := fun (m j : ℕ) => (((m+j).choose (2*j) : ℕ) : ℚ) * h j
  have extend (m : ℕ) (hm : m ≤ n+2) : right h m = ∑ j ∈ Finset.range (n+3), term m j := by
    apply Finset.sum_subset (Finset.range_mono (by omega : m+1 ≤ n+3))
    intro j _ hj
    have hlt : m < j := by simpa using hj
    simp [term,Nat.choose_eq_zero_of_lt (by omega : m+j < 2*j)]
  rw [extend _ (by omega),extend _ (by omega),extend _ (by omega),
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.sum_range_succ']
  simp only [term,h0,mul_zero,sub_zero,add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have fact := two_pascal n j.val
  rw [show n+2+(j.val+1)-2 = n+(j.val+1) by omega]
  have hj := j.isLt
  have hsym : (n+(j.val+1)).choose (n+2-(j.val+1)) = (n+(j.val+1)).choose (2*j.val) := by
    rw [← Nat.choose_symm (show 2*j.val ≤ n+(j.val+1) by omega)]
    congr 1
    omega
  rw [hsym]
  linear_combination h (j.val+1) * fact

theorem julia_of_commutation {h : ℕ → ℚ} (h0 : h 0 = 0) (h1 : h 1 = 1)
    (comm : ∀ n : ℕ, left h n = right h n) : julia h := by
  refine ⟨h0,h1,?_⟩
  intro n hn
  match n with
  | 0 => omega
  | 1 => simp [h0]
  | k+2 =>
    have hL := left_diff h k
    simp only [comm] at hL
    rw [← right_diff h h0 k]
    simpa using hL.symm

end CiglerSecondDifference

namespace CiglerCommutation

open OMA.S_mo_186352 CiglerMoments CiglerSeries CiglerSubstitution CiglerOdd
open CiglerSecondDifference
open PowerSeries

theorem reflected_sum (n : ℕ) (v : ℕ → ℚ) :
    ∑ j : Fin (n+1), ((2*j.val+1 : ℕ) : ℚ)*v (n-j.val) = left v n := by
  let t := fun j : ℕ => (2*(((n-j : ℕ) : ℚ))+1)*v j
  change _ = ∑ j ∈ Finset.range (n+1), t j
  have e := Finset.sum_range_reflect t (n+1)
  rw [← e]
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    simp only [t,Nat.add_sub_cancel,show n-(n-j.val)=j.val by omega]
    push_cast
    rfl

theorem coefficient_comm (n : ℕ) : left h n = right h n := by
  let A := subMat f (2*n+1)
  let L := matrixLog A
  let row : Fin (2*n+2) := Fin.last _
  let col : Fin (2*n+2) := ⟨1,by omega⟩
  have comm := congrFun (congrFun (commutes A).eq row) col
  simp only [Matrix.mul_apply] at comm
  have hl : (∑ q, L row q * A q col) = left h n := by
    rw [sum_odd,← reflected_sum n h]
    · apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      have ident : row = (⟨2*j.val+1+2*(n-j.val),by omega⟩ : Fin (2*n+2)) := by
        apply Fin.ext; dsimp [row]; omega
      have al : A (oddIndex n j) col = 1 := by
        change coeff (2*j.val+1) (f^1) = 1
        simpa using first_odd j.val
      rw [al,mul_one,ident]
      exact odd_difference (2*j.val) (n-j.val) (by omega)
    · intro i hi
      have v : i.val=2*(i.val/2) := by omega
      have al : A i col = 0 := by
        change coeff i.val (f^1) = 0
        simpa only [pow_one,← v] using first_even (i.val/2)
      simp [al]
  have hr : (∑ q, A row q * L q col) = right h n := by
    rw [sum_odd]
    · unfold right
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      have hj := j.isLt
      have aa : A row (oddIndex n j) = ((n+j.val).choose (2*j.val) : ℚ) :=
        odd_column_entry n j.val (by omega)
      rw [aa]
      congr 1
      exact stable_first j.val (by omega)
    · intro i hi
      have v : i.val=2*(i.val/2) := by omega
      have aa : A row i = 0 := by
        change coeff (2*n+1) (f^i.val) = 0
        simpa only [← v] using even_column n (i.val/2)
      simp [aa]
  exact hl.symm.trans (comm.symm.trans hr)

end CiglerCommutation

namespace CiglerUniversal

open OMA.S_mo_186352 CiglerMoments CiglerSeries CiglerSubstitution
open CiglerRestriction

theorem coefficients : julia h :=
  CiglerSecondDifference.julia_of_commutation CiglerInitial.zero CiglerInitial.one
    CiglerCommutation.coefficient_comm

def indexShift (m N : ℕ) : m+N ≤ m+N := le_rfl

noncomputable def binomialMatrix (m N : ℕ) : CiglerWeights.Square N :=
  window (indexShift m N) (subMat f (m+N))

theorem universal_entry {m N n k : ℕ} (hm : 0 < m) (hn : n ≤ N) (hk : 2*k ≤ n) :
    matrixLog (binomialMatrix m N) ⟨n,by omega⟩ ⟨n-2*k,by omega⟩ =
        ((m+n-2*k : ℕ) : ℚ) * h k := by
  rw [binomialMatrix,← window_log _ (tangent _)]
  let p := m+n-2*k-1
  have pdef : p+1 = m+n-2*k := by dsimp [p]; omega
  have row : p+1+2*k = m+n := by omega
  have col : p+1 = m+(n-2*k) := by omega
  have e := odd_difference (N:=m+N) p k (by omega)
  have hi : (⟨p+1+2*k,by omega⟩ : Fin (m+N+1)) = ⟨m+n,by omega⟩ := Fin.ext row
  have hj : (⟨p+1,by omega⟩ : Fin (m+N+1)) = ⟨m+(n-2*k),by omega⟩ := Fin.ext col
  rw [hi,hj] at e
  exact e.trans (by rw [pdef])

end CiglerUniversal

namespace CiglerParityScale

open CiglerWeights OMA.S_mo_186352
variable {N : ℕ}

def comparable (i j : Fin (N+1)) : Prop := j ≤ i ∧ i.val%2 = j.val%2

def supported (A : Square N) : Prop := ∀ i j, ¬ comparable i j → A i j = 0

def compatible (w : Square N) : Prop :=
  (∀ i, w i i = 1) ∧ ∀ i j k, comparable i j → comparable j k → w i j * w j k = w i k

theorem support_one : supported (1 : Square N) := by
  intro i j nh
  have ne : i ≠ j := by rintro rfl; exact nh ⟨le_rfl,rfl⟩
  simp [ne]

theorem support_sub_one {A : Square N} (ha : supported A) : supported (A-1) := by
  intro i j h
  simp only [Matrix.sub_apply, ha i j h, support_one i j h, sub_self]

theorem support_product {A B : Square N} (ha : supported A) (hb : supported B) :
    supported (A*B) := by
  intro i j ij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases ik : comparable i k
  · have kj : ¬ comparable k j := fun kj => ij ⟨kj.1.trans ik.1,ik.2.trans kj.2⟩
    simp [hb k j kj]
  · simp [ha i k ik]

theorem support_power {A : Square N} (ha : supported A) (q : ℕ) : supported (A^q) := by
  induction q with
  | zero => simpa using (support_one (N:=N))
  | succ q ih => simpa [pow_succ] using support_product ih ha

theorem scale_one {w : Square N} (hw : compatible w) : scale w 1 = 1 := by
  ext i j
  by_cases hh : i = j
  · subst j; simp [scale,hw.1]
  · simp [scale,hh]

theorem scale_sub_one {w : Square N} (hw : compatible w) (A : Square N) :
    scale w (A-1) = scale w A-1 := by
  ext i j
  have he := congrFun (congrFun (scale_one hw) i) j
  change w i j * (1 : Square N) i j = _ at he
  simp only [scale,Matrix.sub_apply,mul_sub,he]

theorem scale_product {w A B : Square N} (hw : compatible w) (ha : supported A)
    (hb : supported B) : scale w (A*B) = scale w A * scale w B := by
  ext i j
  simp only [scale,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ik : comparable i k
  · by_cases kj : comparable k j
    · rw [← hw.2 i k j ik kj]; ring
    · simp [hb k j kj]
  · simp [ha i k ik]

theorem scale_power {w A : Square N} (hw : compatible w) (ha : supported A) (q : ℕ) :
    scale w (A^q) = (scale w A)^q := by
  induction q with
  | zero => simpa using scale_one hw
  | succ q ih => simp only [pow_succ,scale_product hw (support_power ha q) ha,ih]

theorem scale_log {w A : Square N} (hw : compatible w) (ha : supported A) :
    scale w (matrixLog A) = matrixLog (scale w A) := by
  ext i j
  simp only [scale,matrixLog,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have e := scale_power hw (support_sub_one ha) (q+1)
  rw [scale_sub_one hw] at e
  have z := congrFun (congrFun e i) j
  change w i j * ((A-1)^(q+1)) i j = _ at z
  change w i j * (_ * _) = _ * ((scale w A - 1)^(q+1)) i j
  rw [← z]
  ring

end CiglerParityScale

namespace CiglerPathWeights

open CiglerWeights CiglerParityScale
open scoped BigOperators

def chordStep (r : Option ℕ) (b d : ℕ) : ℚ :=
  match r with
  | none => (2*d+b : ℕ) * ((2*d+b : ℚ)-1)
  | some t => (t : ℚ)*d*((t:ℚ)*(d+b)-1)

def path (r : Option ℕ) (i j : ℕ) : ℚ :=
  ∏ d ∈ Finset.Ico (j/2) (i/2), chordStep r (i%2) (d+1)

def factor {N : ℕ} (m : ℕ) (r : Option ℕ) : Square N := fun i j =>
  path r i.val j.val * ((m+j.val-1).factorial : ℚ) / (m+i.val-1).factorial

theorem path_comp (r : Option ℕ) {i j k : ℕ} (hji : j ≤ i) (hkj : k ≤ j)
    (hpar : i%2 = j%2) : path r i j * path r j k = path r i k := by
  unfold path
  rw [← hpar,mul_comm]
  exact Finset.prod_Ico_consecutive _ (by omega) (by omega)

theorem compatible_factor {N : ℕ} (m : ℕ) (r : Option ℕ) :
    compatible (factor (N:=N) m r) := by
  constructor
  · intro i
    simp [factor,path,Nat.factorial_ne_zero]
  · intro i j k hij hjk
    have path_eq := path_comp r hij.1 hjk.1 hij.2
    have hi : ((m+i.val-1).factorial : ℚ) ≠ 0 := by positivity
    have hj : ((m+j.val-1).factorial : ℚ) ≠ 0 := by positivity
    simp only [factor]
    rw [← path_eq]
    field_simp

end CiglerPathWeights

namespace CiglerProducts

open CiglerPathWeights OMA.S_mo_186352

def numerator (r : Option ℕ) (n k : ℕ) : ℚ :=
  match r with
  | none => (n.descFactorial (2*k) : ℕ)
  | some t => (t:ℚ)^k * ((n/2).descFactorial k : ℕ) *
      (∏ j ∈ Finset.range k, ((((n+1-2*j)/2 : ℕ) : ℚ)*t-1))

theorem numerator_weight (r : Option ℕ) (n k : ℕ) (hk : 2*k ≤ n) :
    numerator r n k = (k.factorial : ℚ)*weight r n k := by
  cases r with
  | none =>
    have f := Nat.factorial_mul_descFactorial hk
    have g : ((n-2*k).factorial : ℚ) * (n.descFactorial (2*k) : ℕ) = n.factorial := by exact_mod_cast f
    simp only [numerator,weight]
    rw [← g]
    field_simp
  | some t =>
    simp only [numerator,weight,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    ring

theorem step_numerator (r : Option ℕ) (n k : ℕ) (hk : 2*(k+1) ≤ n) :
    numerator r n (k+1) = numerator r n k * chordStep r (n%2) ((n-2*k)/2) := by
  have x : 2*((n-2*k)/2)+n%2 = n-2*k := by omega
  have y : n-(2*k+1) = (n-2*k)-1 := by omega
  have z : n/2-k = (n-2*k)/2 := by omega
  have u : (n+1-2*k)/2 = (n-2*k)/2+n%2 := by omega
  cases r with
  | none =>
    simp only [numerator, chordStep,show 2*(k+1)=2*k+1+1 by omega,
      Nat.descFactorial_succ,Nat.cast_mul,x,y]
    rw [Nat.cast_sub (by omega : 1 ≤ n-2*k)]
    push_cast
    have xx : 2*((((n-2*k)/2 : ℕ) : ℚ)) + ((n%2 : ℕ) : ℚ) = ((n-2*k : ℕ) : ℚ) := by exact_mod_cast x
    rw [xx]
    ring
  | some t =>
    simp only [numerator,chordStep,pow_succ,Finset.prod_range_succ,Nat.descFactorial_succ,
      Nat.cast_mul,z,u,Nat.cast_add]
    ring

theorem path_step (r : Option ℕ) (n k : ℕ) (hk : 2*(k+1) ≤ n) :
    path r n (n-2*(k+1)) = path r n (n-2*k) * chordStep r (n%2) ((n-2*k)/2) := by
  have h1 : n-2*k ≤ n := by omega
  have h2 : n-2*(k+1) ≤ n-2*k := by omega
  have h3 : n%2=(n-2*k)%2 := by omega
  rw [← path_comp r h1 h2 h3]
  congr 1
  unfold path
  have e : (n-2*k)/2 = (n-2*(k+1))/2+1 := by omega
  rw [e,← h3,Nat.Ico_succ_singleton,Finset.prod_singleton]

theorem path_weight (r : Option ℕ) (n k : ℕ) (hk : 2*k ≤ n) :
    path r n (n-2*k) = (k.factorial : ℚ)*weight r n k := by
  rw [← numerator_weight _ _ _ hk]
  induction k with
  | zero => cases r <;> simp [path,numerator]
  | succ k ih => rw [path_step r n k hk,step_numerator r n k hk,ih (by omega)]

end CiglerProducts

namespace CiglerOriginal

open OMA.S_mo_186352 CiglerSubstitution CiglerSeries CiglerWeights CiglerParityScale
open CiglerPathWeights CiglerProducts CiglerUniversal CiglerRestriction

theorem base_coeff (m N : ℕ) (hm : 0 < m) (i j : Fin (N+1)) :
    binomialMatrix m N i j = if j.val ≤ i.val ∧ (i.val-j.val)%2=0 then
      (((m+i.val-(i.val-j.val)/2-1).choose ((i.val-j.val)/2) : ℕ) : ℚ) else 0 := by
  change PowerSeries.coeff (m+i.val) (f^(m+j.val)) = _
  let p := m+j.val-1
  have hp : m+j.val=p+1 := by dsimp [p]; omega
  rw [hp,coefficient]
  split_ifs with h1 h2 h3
  · have e : p+((m+i.val-(p+1))/2) = m+i.val-(i.val-j.val)/2-1 := by omega
    have d : m+i.val-(p+1) = i.val-j.val := by omega
    rw [← e, ← d, Nat.choose_symm_add]
  · omega
  · omega
  · rfl

theorem base_supported (m N : ℕ) (hm : 0 < m) : supported (binomialMatrix m N) := by
  intro i j h
  rw [base_coeff m N hm,if_neg]
  intro hh
  apply h
  exact ⟨hh.1,by omega⟩

theorem triangle_eq_scale (m N : ℕ) (r : Option ℕ) (hm : 0 < m) :
    triangle m r N = scale (factor m r) (binomialMatrix m N) := by
  ext i j
  simp only [triangle,scale,base_coeff m N hm]
  split_ifs with hh
  · let k := (i.val-j.val)/2
    have row := i.isLt
    have hkj : i.val-2*k = j.val := by dsimp [k]; omega
    have hk : 2*k ≤ i.val := by dsimp [k]; omega
    have pf := path_weight r i.val k hk
    rw [hkj] at pf
    have hb : k ≤ m+i.val-k-1 := by omega
    have cb := Nat.choose_mul_factorial_mul_factorial hb
    have ef : (m+i.val-k-1)-k = m+j.val-1 := by omega
    rw [ef] at cb
    have castcb : (((m+i.val-k-1).choose k : ℕ) : ℚ)*k.factorial*(m+j.val-1).factorial =
        (m+i.val-k-1).factorial := by exact_mod_cast cb
    change entry m r i.val k = factor m r i j * (((m+i.val-k-1).choose k : ℕ) : ℚ)
    simp only [factor,entry,pf]
    rw [← castcb]
    ring
  · simp

end CiglerOriginal

namespace CiglerProof

open OMA.S_mo_186352 CiglerOriginal CiglerPathWeights CiglerProducts CiglerUniversal

theorem result : type_of% @OMA.S_mo_186352.main := by
  refine ⟨CiglerConstants.existence_and_uniqueness,?_⟩
  intro g hg
  refine ⟨CiglerConstants.second hg,?_⟩
  have gh : g = CiglerMoments.h :=
    (CiglerConstants.unique_julia hg).trans (CiglerConstants.unique_julia coefficients).symm
  subst g
  intro m r hm _ N n k hn hk
  rw [triangle_eq_scale m N r hm, ← CiglerParityScale.scale_log (compatible_factor m r)
    (base_supported m N hm)]
  simp only [CiglerWeights.scale,universal_entry hm hn hk,factor,path_weight r n k hk,entry]
  have hpos : m+n-2*k > 0 := by omega
  have eq : m+(n-2*k)-1 = m+n-2*k-1 := by omega
  have fac : ((m+n-2*k).factorial : ℚ) =
      ((m+n-2*k : ℕ) : ℚ) * (m+n-2*k-1).factorial := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m+n-2*k ≠ 0)
    rw [ha]
    simp [Nat.factorial_succ]
  rw [eq,fac]
  have hnz : ((m+n-k-1).factorial : ℚ) ≠ 0 := by positivity
  have hnz' : ((m+n-1).factorial : ℚ) ≠ 0 := by positivity
  field_simp

end CiglerProof

theorem OMA.solution : type_of% @OMA.S_mo_186352.main := CiglerProof.result
