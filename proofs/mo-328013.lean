import OMAStatements.S_mo_328013

/-!
# Coefficientwise positivity of Cigler's two determinants

We prove the full statement for all sizes and all positive shifts. For column
`j`, write `m = 2*j+k`. Its signed generating function, after removing the
initial shift by `j`, is

  (1 - q^m z²) / ∏_{h=0}^m (1 + q^h z).

Successive denominators acquire two linear factors. Eliminating one column
at a time consequently gives a polynomial recurrence over ℕ[q]. Its constant
terms in z are the desired minors for r = 0. Reversing q in each entry and
telescoping row and column factors gives the second determinant for r = 2.

Problem and reciprocity formula due to Johann Cigler. The original Lean
statement is credited to Sudharsan Rajendiran. Proof by UlteriorAI.

https://mathoverflow.net/questions/328013
https://arxiv.org/abs/1902.10468
-/

open Polynomial OMA.S_mo_328013
open scoped Matrix

namespace CiglerColumns
noncomputable section

abbrev K := RatFunc ℚ
abbrev inc := algebraMap ℚ[X] K
abbrev q : K := inc X
def ev (x : K) : ℚ[X] →+* K := Polynomial.eval₂RingHom (algebraMap ℚ K) x
def Regular (x : K) := ∀ n : ℕ, 1 - x ^ (n+1) ≠ 0

theorem ev_q : ev q = inc := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [ev, IsScalarTower.algebraMap_apply ℚ ℚ[X] K]
  · simp [ev]

theorem q_ne : q ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

theorem regular_q : Regular q := by
  intro n h
  have he : (X : ℚ[X]) ^ (n+1) = 1 := (RatFunc.algebraMap_injective ℚ) (by
    simpa only [map_pow, map_one] using (sub_eq_zero.mp h).symm)
  have hh := congrArg Polynomial.natDegree he
  simp at hh

theorem regular_inv {x : K} (h : Regular x) : Regular x⁻¹ := by
  intro n hn
  apply h n
  simpa [inv_pow, inv_eq_one] using sub_eq_zero.mpr ((by
    simpa using (sub_eq_zero.mp hn).symm) : x ^ (n+1) = 1).symm

def fac (x : K) : ℕ → K
  | 0 => 1
  | n+1 => fac x n * (1 - x^(n+1))

theorem fac_ne {x : K} (h : Regular x) (n) : fac x n ≠ 0 := by
  induction n with
  | zero => simp [fac]
  | succ n ih => exact mul_ne_zero ih (h n)

/-- Gaussian binomial coefficient in rectangle coordinates `(m,t)`, with top index `m+t`. -/
def g (x : K) (m t : ℕ) : K := fac x (m+t) / (fac x m * fac x t)

theorem g_zero {x : K} (h : Regular x) (n : ℕ) : g x n 0 = 1 ∧ g x 0 n = 1 := by
  simp [g, fac, fac_ne h]

theorem g_pascal {x : K} (h : Regular x) (m t : ℕ) :
    g x (m+1) (t+1) = g x (m+1) t + x^(t+1) * g x m (t+1) := by
  unfold g
  rw [show m+1+(t+1) = (m+t+1)+1 by omega, show m+1+t = m+t+1 by omega,
    show m+(t+1) = m+t+1 by omega]
  simp only [fac]
  field_simp [fac_ne h, h m, h t]
  ring_nf

theorem g_comm (x : K) (m t : ℕ) : g x m t = g x t m := by
  simp only [g, Nat.add_comm m t, mul_comm (fac x m)]

theorem g_other {x : K} (h : Regular x) (m t : ℕ) :
    g x (m+1) (t+1) = g x m (t+1) + x^(m+1) * g x (m+1) t := by
  simpa only [g_comm x (t+1) (m+1), g_comm x (t+1) m, g_comm x t (m+1)]
    using g_pascal h t m

theorem binom_above (n t : ℕ) (h : n < t) : qbinom n t = 0 := by
  induction n generalizing t with
  | zero => cases t <;> simp_all [qbinom]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t => simp [qbinom, ih t (by omega), ih (t+1) (by omega)]

theorem binom_diag (n : ℕ) : qbinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qbinom, ih, binom_above n (n+1) (by omega)]

theorem eval_binom {x : K} (h : Regular x) (m t : ℕ) :
    ev x (qbinom (m+t) t) = g x m t := by
  induction m generalizing t with
  | zero => simp [binom_diag, (g_zero h t).2]
  | succ m ih =>
    induction t with
    | zero => simp [qbinom, (g_zero h (m+1)).1]
    | succ t ht =>
      rw [show m+1+(t+1) = (m+1+t)+1 by omega, qbinom, map_add, map_mul, map_pow, ht,
        show m+1+t = m+(t+1) by omega, ih, g_pascal h]
      simp [ev]

theorem eval_qint (x : K) (n : ℕ) :
    ev x (qint n) * (1-x) = 1-x^n := by
  simpa [qint, ev] using geom_sum_mul_neg x n

/-- The difference of the two Gaussian coefficients in a determinant column. -/
def raw (x : K) (M t : ℕ) :=
  g x M t - if 2 ≤ t then x^M * g x M (t-2) else 0

/-- The q-integer quotient in the source, written in the fraction field. -/
def luc (x : K) (m t : ℕ) :=
  (1-x^(m+2*t)) / (1-x^(m+t)) * g x m t

theorem one_sub_pow_ne {x : K} (h : Regular x) {n : ℕ} (hn : 0 < n) :
    1-x^n ≠ 0 := by obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact h t

theorem raw_eq {x : K} (h : Regular x) (m t : ℕ) (ht : 0 < m+t) :
    raw x (m+1) t = luc x m t := by
  cases t with
  | zero =>
    simp [raw, luc, g_zero h, one_sub_pow_ne h (show 0 < m by omega)]
  | succ t =>
    cases t with
    | zero =>
      simp only [raw, luc, Nat.reduceLeDiff, ↓reduceIte, sub_zero, g]
      simp only [fac, Nat.add_one, one_mul, pow_one]
      field_simp [fac_ne h, h m, h 0]
    | succ t =>
      rw [raw, if_pos (by omega), luc]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, g]
      rw [show m+1+(t+1+1) = ((m+t+1)+1)+1 by omega,
        show m+(t+1+1) = (m+t+1)+1 by omega,
        show m+1+t = m+t+1 by omega]
      simp only [fac]
      field_simp [fac_ne h, h m, h t, h (t+1), h (m+t+1)]
      ring_nf

theorem eval_qint_ratio {x : K} (hx : Regular x) (u v : ℕ) (hv : 0 < v) :
    ev x (qint u) / ev x (qint v) = (1-x^u)/(1-x^v) := by
  have h1 : 1-x ≠ 0 := by simpa using hx 0
  have he (n) : ev x (qint n) = (1-x^n)/(1-x) :=
    (eq_div_iff h1).mpr (eval_qint x n)
  rw [he, he]
  field_simp [h1, one_sub_pow_ne hx hv]

theorem g_recip {x : K} (hx : x ≠ 0) (h : Regular x) (m t : ℕ) :
    g x m t = x^(m*t) * g x⁻¹ m t := by
  have hi := regular_inv h
  induction m generalizing t with
  | zero => simp [g_zero h, g_zero hi]
  | succ m ih =>
    induction t with
    | zero => simp [g_zero h, g_zero hi]
    | succ t ht =>
      rw [g_pascal h, g_other hi, ht, ih]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, pow_add, pow_one, inv_pow]
      field_simp [hx]
      ring

theorem raw_recip {x : K} (hx : x ≠ 0) (h : Regular x) (m t : ℕ) (ht : 0 < m+t) :
    raw x (m+1) t = x^((m+1)*t) * raw x⁻¹ (m+1) t := by
  rw [raw_eq h m t ht, raw_eq (regular_inv h) m t ht, luc, luc, g_recip hx h]
  have hu := one_sub_pow_ne h ht
  have invsub (n : ℕ) : 1 - x⁻¹^n = -(1-x^n)/x^n := by
    rw [inv_pow]
    field_simp [hx]
    ring
  rw [invsub, invsub]
  field_simp [hx, hu]
  ring

theorem entry_form (k r i j : ℕ) (hk : 1 ≤ k) :
    entry k r i j = if j ≤ i+1 then
      q^(r * choose2 ((i : ℤ) - j)) * raw q (2*j+k) (i+1-j) else 0 := by
  split_ifs with hj
  · let t := i+1-j
    let m := 2*j+k-1
    have hM : 2*j+k = m+1 := by dsimp [m]; omega
    have hN : i+j+k = m+t := by dsimp [m,t]; omega
    have hL : 2*i+k+1 = m+2*t := by dsimp [m,t]; omega
    have hpos : 0 < m+t := by omega
    have hz : (i : ℤ) - j + 1 = (t : ℤ) := by dsimp [t]; omega
    unfold entry
    rw [hM, raw_eq regular_q m t hpos, luc, hN, hL, hz]
    simp only [qbinomZ, not_lt.mpr (Int.natCast_nonneg t), ↓reduceIte,
      Int.toNat_natCast, map_mul, map_pow]
    have hb := eval_binom regular_q m t
    have hd := eval_qint_ratio regular_q (m+2*t) (m+t) hpos
    simp only [ev_q] at hb hd
    change q^_ * inc _ * inc _ / inc _ = _
    rw [hb, ← hd]
    ring
  · have hz : (i : ℤ) - j + 1 < 0 := by omega
    simp [entry, qbinomZ, hz]

def rawPoly (M t : ℕ) : ℚ[X] :=
  qbinom (M+t) t - if 2 ≤ t then X^M * qbinom (M+(t-2)) (t-2) else 0

theorem ev_raw {x : K} (h : Regular x) (M t : ℕ) :
    ev x (rawPoly M t) = raw x M t := by
  unfold rawPoly raw
  split_ifs <;> simp [eval_binom h, show ev x X = x by simp [ev]]

def linP {R : Type*} [CommSemiring R] (a : R) : R[X] := 1 + C a * X

def denP {R : Type*} [CommSemiring R] (x : R) (m : ℕ) : R[X] :=
  ∏ h ∈ Finset.range (m+1), linP (x^h)

/-- Delete the constant term, correct for the quadratic numerator, and advance the denominator. -/
def stepP {R : Type*} [CommSemiring R] (x : R) (m : ℕ) (p : R[X]) : R[X] :=
  (p.divX + X * C (x^m * p.coeff 0)) * (linP (x^(m+1)) * linP (x^(m+2)))

/-- The polynomial left over after eliminating the first `j` columns. -/
def residual {R : Type*} [CommSemiring R] (x : R) (k : ℕ) : ℕ → R[X]
  | 0 => denP x k
  | j+1 => stepP x (2*j+k) (residual x k j)

theorem map_residual {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x : R) (k j : ℕ) : (residual x k j).map f = residual (f x) k j := by
  have hl (a : R) : (linP a).map f = linP (f a) := by simp [linP]
  have hd (p : R[X]) : p.divX.map f = (p.map f).divX := by
    ext n; simp [Polynomial.coeff_divX]
  induction j with
  | zero => simp [residual, denP, Polynomial.map_prod, hl]
  | succ j ih =>
    have hc := congrArg (fun p : S[X] => p.coeff 0) ih
    simp only [Polynomial.coeff_map] at hc
    simp only [residual, stepP, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, map_mul, map_pow, hl, hd, hc, ih, Polynomial.map_pow]


/-- Signed complete homogeneous generating series for the alphabet `1,x,…,x^m`. -/
def hs (x : K) (m : ℕ) : PowerSeries K :=
  PowerSeries.mk fun t => (-1)^t * g x m t

theorem hs_step {x : K} (h : Regular x) (m : ℕ) :
    (linP (x^(m+1)) : PowerSeries K) * hs x (m+1) = hs x m := by
  simp only [linP, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, add_mul, one_mul, mul_assoc]
  ext t
  cases t with
  | zero => simp [hs, g_zero h]
  | succ t =>
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hs,
      PowerSeries.coeff_mk, g_other h, pow_succ]
    ring

theorem hs_start {x : K} (h : Regular x) :
    (denP x 0 : PowerSeries K) * hs x 0 = 1 := by
  simp only [denP, zero_add, Finset.prod_range_one, pow_zero, linP, map_one,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, one_mul,
    add_mul]
  ext t
  cases t with
  | zero => simp [hs, g_zero h]
  | succ t =>
    simp [hs, PowerSeries.coeff_succ_X_mul, g_zero h, pow_succ]

theorem hs_den {x : K} (h : Regular x) (m : ℕ) :
    (denP x m : PowerSeries K) * hs x m = 1 := by
  induction m with
  | zero => exact hs_start h
  | succ m ih =>
    rw [show denP x (m+1) = denP x m * linP (x^(m+1)) by
      simp only [denP, Finset.prod_range_succ _ (m+1)], Polynomial.coe_mul, mul_assoc,
      hs_step h, ih]

def col (x : K) (m : ℕ) : PowerSeries K :=
  (1 - (PowerSeries.C : K →+* PowerSeries K) (x^m) * (PowerSeries.X : PowerSeries K)^2) * hs x m

theorem eliminate {x : K} (h : Regular x) (m : ℕ) (p : K[X]) :
    (PowerSeries.C : K →+* PowerSeries K) (p.coeff 0) * col x m + (PowerSeries.X : PowerSeries K) * ((stepP x m p : PowerSeries K) * hs x (m+2)) =
      (p : PowerSeries K) * hs x m := by
  have hf : (linP (x^(m+1)) : PowerSeries K) * (linP (x^(m+2)) * hs x (m+2)) = hs x m := by
    rw [hs_step h (m+1), hs_step h]
  have hp : (PowerSeries.X : PowerSeries K) * (p.divX : PowerSeries K) + (PowerSeries.C : K →+* PowerSeries K) (p.coeff 0) = p := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C] using
      congrArg Polynomial.toPowerSeries (Polynomial.X_mul_divX_add p)
  simp only [col, stepP, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_mul, mul_assoc]
  rw [hf]
  linear_combination (hs x m) * hp

/-- A finite column elimination identity with its exact residual term. -/
theorem column_identity {x : K} (h : Regular x) (k n : ℕ) :
    (∑ j ∈ Finset.range n,
      (PowerSeries.X : PowerSeries K)^j * ((PowerSeries.C : K →+* PowerSeries K) ((residual x k j).coeff 0) * col x (2*j+k))) +
      (PowerSeries.X : PowerSeries K)^n * ((residual x k n : PowerSeries K) * hs x (2*n+k)) = 1 := by
  induction n with
  | zero => simpa [residual] using hs_den h k
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, pow_succ, mul_assoc, ← mul_add]
    rw [show 2*(n+1)+k = (2*n+k)+2 by omega, residual, eliminate h, ih]

theorem coeff_col (x : K) (m t : ℕ) :
    PowerSeries.coeff t (col x m) = (-1)^t * raw x m t := by
  simp only [col, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', hs, PowerSeries.coeff_mk, raw]
  split_ifs with h
  · have he : (-1 : K) ^ t = (-1)^(t-2) := by
      conv_lhs => rw [show t = t-2+2 by omega, pow_add]
      ring
    rw [he]
    ring
  · ring

def tab (x : K) (k i j : ℕ) : K :=
  if j ≤ i then raw x (2*j+k) (i-j) else 0

def minor (x : K) (k n : ℕ) : K :=
  (Matrix.of fun i j : Fin n => tab x k (i.val+1) j).det

theorem row_identity {x : K} (h : Regular x) (k n : ℕ) (i : Fin (n+1)) :
    ∑ j : Fin (n+1), tab x k i j * ((-1)^j.val * (residual x k j).coeff 0) =
      if i = 0 then 1 else 0 := by
  have he := congrArg (PowerSeries.coeff i.val) (column_identity h k (n+1))
  simp only [map_add, map_sum, PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le_of_lt i.isLt),
    add_zero, PowerSeries.coeff_C_mul, coeff_col, PowerSeries.coeff_one] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  calc
    _ = (-1 : K)^i.val * (∑ j : Fin (n+1), if j.val ≤ i.val then
        (residual x k j).coeff 0 * ((-1)^(i.val-j.val) * raw x (2*j.val+k) (i.val-j.val)) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold tab
      split_ifs with hj
      · have hsign : (-1 : K)^i.val * (-1)^(i.val-j.val) = (-1)^j.val := by
          conv_lhs => lhs; rw [← Nat.add_sub_of_le hj, pow_add]
          rw [mul_assoc, ← mul_pow]
          simp
        rw [← hsign]
        ring
      · ring
    _ = _ := by rw [he]; by_cases hi : i = 0 <;> simp_all [Fin.val_eq_zero_iff]

/-- The last entry of the first inverse column is a signed Hessenberg minor. -/
theorem minor_eq {x : K} (h : Regular x) (k n : ℕ) :
    minor x k n = (residual x k n).coeff 0 := by
  classical
  let A : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of fun i j => tab x k i j
  let v : Fin (n+1) → K := fun j => (-1)^j.val * (residual x k j).coeff 0
  have ht : A.IsLowerTriangular := by
    intro i j hij
    exact if_neg (show ¬ j.val ≤ i.val from not_le.mpr hij)
  have hd : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A ht]
    simp [A, tab, raw, g_zero h]
  have hv : A *ᵥ v = Pi.single 0 1 := by
    ext i
    simpa [A, v, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using row_identity h k n i
  have ha := congrArg (fun v' => (A.adjugate *ᵥ v') (Fin.last n)) hv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hd, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_single_one] at ha
  change (-1 : K)^n * (residual x k n).coeff 0 = A.adjugate (Fin.last n) 0 at ha
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at ha
  simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.succAbove_zero, Fin.succAbove_last] at ha
  have hs : A.submatrix Fin.succ Fin.castSucc = Matrix.of (fun i j : Fin n => tab x k (i.val+1) j) := by
    ext i j; simp [A, Matrix.submatrix_apply]
  rw [hs] at ha
  exact (mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))) ha).symm

def wt (k i : ℕ) : ℕ := i*(i+(k-1))
def rowWt (k i : ℕ) : ℤ := (wt k (i+1) : ℤ)-2*i
def colWt (k i : ℕ) : ℤ := 2*(i : ℤ)-wt k i

theorem twice_choose (z : ℤ) : ((2*choose2 z : ℕ) : ℤ) = z*(z-1) := by
  have hn : 0 ≤ z*(z-1) := by
    by_cases hz : z ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hd : 2 ∣ z*(z-1) := by
    rcases Int.even_or_odd z with ⟨a, ha⟩ | ⟨a, ha⟩
    · use a*(z-1)
      rw [ha]; ring
    · use z*a
      rw [ha]; ring
  simp only [choose2, Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg (Int.ediv_nonneg hn (show (0:ℤ) ≤ 2 by decide))]
  rw [mul_comm, Int.ediv_mul_cancel hd]

/-- Inversion of q identifies each second-case entry up to row and column factors. -/
theorem entry_two (k i j : ℕ) (hk : 1 ≤ k) :
    entry k 2 i j = q^(rowWt k i) * (q^(colWt k j) *
      (if j ≤ i+1 then raw q⁻¹ (2*j+k) (i+1-j) else 0)) := by
  rw [entry_form k 2 i j hk]
  split_ifs with hj
  · let t := i+1-j
    have hm : 2*j+k-1+1 = 2*j+k := by omega
    have hp : 0 < (2*j+k-1)+t := by dsimp [t]; omega
    have he := raw_recip q_ne regular_q (2*j+k-1) t hp
    rw [hm] at he
    change q ^ (2*choose2 ((i:ℤ)-j)) * raw q (2*j+k) t = _
    rw [he, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [← zpow_natCast, ← zpow_add₀ q_ne]
    congr 1
    have ht : (t : ℤ) = (i:ℤ)+1-j := by dsimp [t]; omega
    rw [twice_choose]
    simp [rowWt, colWt, wt, Nat.cast_sub hk, ht]
    ring
  · simp

theorem telescopes (k n : ℕ) :
    ∏ i ∈ Finset.range n, (q^(rowWt k i) * q^(colWt k i)) = q^(wt k n) := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [← zpow_natCast, ← zpow_add₀ q_ne]
    congr 1
    simp only [rowWt, colWt]
    ring

theorem b_polynomial (k n r : ℕ) (hk : 1 ≤ k) :
    ∃ P : ℚ[X], b n k r = inc P := by
  let M : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j =>
    if j.val ≤ i.val+1 then X^(r*choose2 ((i.val:ℤ)-j.val)) *
      rawPoly (2*j.val+k) (i.val+1-j.val) else 0
  refine ⟨M.det, ?_⟩
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change entry k r i j = inc (M i j)
  rw [entry_form k r i j hk]
  have he := ev_raw regular_q
  simp only [ev_q] at he
  simp only [M, Matrix.of_apply]
  split_ifs <;> simp [he]

def witness (k n : ℕ) : ℚ[X] := (residual (X : ℚ[X]) k n).coeff 0

theorem witness_nonneg (k n t : ℕ) : 0 ≤ (witness k n).coeff t := by
  let f := Polynomial.mapRingHom (Nat.castRingHom ℚ)
  have he := congrArg (fun p : (ℚ[X])[X] => (p.coeff 0).coeff t)
    (map_residual f (X : ℕ[X]) k n)
  simp only [f, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.coeff_map] at he
  change 0 ≤ ((residual (X : ℚ[X]) k n).coeff 0).coeff t
  rw [← he]
  exact Nat.cast_nonneg _

theorem ev_witness (x : K) (k n : ℕ) :
    ev x (witness k n) = (residual x k n).coeff 0 := by
  simpa only [witness, Polynomial.coeff_map, show ev x X = x by simp [ev]] using
    congrArg (fun p : K[X] => p.coeff 0) (map_residual (ev x) X k n)

theorem zero_eval (k n : ℕ) (hk : 1 ≤ k) : b n k 0 = inc (witness k n) := by
  have hm : b n k 0 = minor q k n := by
    unfold b minor
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.of_apply, entry_form k 0 i j hk, zero_mul, pow_zero, one_mul, tab]
  rw [hm, minor_eq regular_q, ← ev_witness, ev_q]

theorem two_eval (k n : ℕ) (hk : 1 ≤ k) :
    b n k 2 = q^(wt k n) * ev q⁻¹ (witness k n) := by
  let A : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => tab q⁻¹ k (i.val+1) j)
  let S : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => q^(colWt k j) * A i j)
  have hm : (Matrix.of (fun i j : Fin n => entry k 2 i j)) =
      Matrix.of (fun i j : Fin n => q^(rowWt k i) * S i j) := by
    ext i j
    simp only [Matrix.of_apply, S, A, tab]
    exact entry_two k i j hk
  have hp : (∏ i : Fin n, q^(rowWt k i)) * (∏ j : Fin n, q^(colWt k j)) = q^(wt k n) := by
    rw [← Finset.prod_mul_distrib, Fin.prod_univ_eq_prod_range (fun i : ℕ => q^(rowWt k i) * q^(colWt k i))]
    exact telescopes k n
  unfold b
  rw [hm, Matrix.det_mul_column, show S.det = (∏ j : Fin n, q^(colWt k j)) * A.det from
    Matrix.det_mul_row _ A, ← mul_assoc, hp]
  change _ * minor q⁻¹ k n = _
  rw [minor_eq (regular_inv regular_q), ev_witness]

/-- A reciprocal polynomial that becomes polynomial after a monomial shift retains nonnegative coefficients. -/
theorem reflected_nonneg {P U : ℚ[X]} (d : ℕ) (hp : ∀ t, 0 ≤ P.coeff t)
    (hu : inc U = q^d * ev q⁻¹ P) : ∀ t, 0 ≤ U.coeff t := by
  let s := P.natDegree
  let := invertibleOfNonzero (inv_ne_zero q_ne)
  have he := Polynomial.eval₂_reflect_mul_pow (algebraMap ℚ K) q⁻¹ (d+s) P (by dsimp [s]; omega)
  simp only [invOf_eq_inv, inv_inv, inv_pow] at he
  change ev q (reflect (d+s) P) * (q^(d+s))⁻¹ = ev q⁻¹ P at he
  rw [ev_q] at he
  have hr : inc (reflect (d+s) P) = ev q⁻¹ P * q^(d+s) :=
    (div_eq_iff (pow_ne_zero _ q_ne)).mp (by simpa [div_eq_mul_inv] using he : inc (reflect (d+s) P) / q^(d+s) = ev q⁻¹ P)
  have hpol : U * X^s = reflect (d+s) P := by
    apply RatFunc.algebraMap_injective ℚ
    change inc (U * X^s) = inc _
    rw [map_mul, map_pow, hu, hr, pow_add]
    ring
  intro t
  have hc := congrArg (fun F : ℚ[X] => F.coeff (t+s)) hpol
  simp only [Polynomial.coeff_mul_X_pow, Polynomial.coeff_reflect] at hc
  exact hc ▸ hp _

end
end CiglerColumns

open CiglerColumns in
theorem OMA.solution : type_of% @OMA.S_mo_328013.main := by
  intro n k hk
  refine ⟨⟨witness k n, witness_nonneg k n, zero_eval k n hk⟩, ?_⟩
  obtain ⟨U, hU⟩ := b_polynomial k n 2 hk
  exact ⟨U, reflected_nonneg (wt k n) (witness_nonneg k n) (hU.symm.trans (two_eval k n hk)), hU⟩
