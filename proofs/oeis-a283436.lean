import OMAStatements.S_oeis_a283436
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# The generating function and recurrence of the Hankel transform A283436

Credit: @jiyongparkphysics
Source: https://oeis.org/A283436 (Colin Barker's conjectures of February 9, 2018).

Let M denote the central-binomial moment functional and L the moment functional
of A191529. The degree-k monic orthogonal polynomials for M satisfy a
second-order recurrence. The shift identity L(X²p) = M((X−1)²p) reduces the
original Hankel determinant to four rows of evaluations on these polynomials.
The four rows have affine formulas on each residue class modulo 12. Their
determinant gives a quadratic on each class, from which the recurrence and
the identity of formal power series follow for all indices.
-/

namespace A283436
open Polynomial

abbrev P := ℤ[X]
abbrev b := OMA.S_oeis_a283436.middle

noncomputable def q : ℕ → P
  | 0 => 1
  | 1 => X-1
  | n+2 => X*q (n+1) - q n

theorem q_zero : q 0 = 1 := rfl
theorem q_one : q 1 = X-1 := rfl
theorem q_next (n : ℕ) : q (n+2) = X*q (n+1)-q n := rfl

private theorem q_shape (n : ℕ) : (q n).Monic ∧ (q n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [q]
  | one =>
    rw [q_one, ← (map_one C : C (1:ℤ) = 1)]
    exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more n h0 h1 =>
    have hd : (X*q (n+1)).natDegree = n+2 := by
      rw [natDegree_mul (X_ne_zero) h1.1.ne_zero, natDegree_X, h1.2]; omega
    have hl : (q n).natDegree < (X*q (n+1)).natDegree := by rw [h0.2, hd]; omega
    rw [q_next]
    exact ⟨(monic_X.mul h1.1).sub_of_left (degree_lt_degree hl),
      (natDegree_sub_eq_left_of_natDegree_lt hl).trans hd⟩

theorem q_monic (n : ℕ) : (q n).Monic := (q_shape n).1
theorem q_degree (n : ℕ) : (q n).natDegree = n := (q_shape n).2

noncomputable def moment (s : ℕ → ℤ) : P →ₗ[ℤ] ℤ :=
  Polynomial.lsum fun j => s j • LinearMap.id

theorem moment_monom (s : ℕ → ℤ) (j : ℕ) (r : ℤ) :
    moment s (C r*X^j) = r*s j := by
  rw [C_mul_X_pow_eq_monomial]
  simp [moment, lsum_apply, sum_monomial_index, mul_comm]

noncomputable def M : P →ₗ[ℤ] ℤ := moment b
noncomputable def L : P →ₗ[ℤ] ℤ := moment OMA.S_oeis_a283436.s

theorem M_pow (n : ℕ) : M (X^n) = b n := by simpa [M] using moment_monom b n 1
theorem L_pow (n : ℕ) : L (X^n) = OMA.S_oeis_a283436.s n := by
  simpa [L] using moment_monom OMA.S_oeis_a283436.s n 1

theorem shift (p : P) : L (X^2*p) = M ((X-1)^2*p) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [mul_add,map_add,hp,hr]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial]
    have h₁ : X^2 * (C c * X^k) = C c*X^(k+2) := by ring
    have h₂ : (X-1)^2 * (C c * X^k) =
        C c*X^(k+2) - C (2*c)*X^(k+1) + C c*X^k := by simp only [map_mul, map_ofNat]; ring
    rw [h₁,h₂,map_add,map_sub,L,M]
    simp only [moment_monom, OMA.S_oeis_a283436.s]
    ring

end A283436

namespace A283436
open Polynomial Finset

/-- Moments of x^n q_k; outside the triangle the coefficient is zero. -/
private def entry (n k : ℕ) : ℤ :=
  if k ≤ n then (n.choose ((n-k)/2) : ℤ) else 0

private lemma entry_step (n k : ℕ) : entry (n+1) (k+1) = entry n k + entry n (k+2) := by
  by_cases h : k+2 ≤ n
  · simp only [entry, if_pos (by omega : k+1 ≤ n+1), if_pos (by omega : k ≤ n), if_pos h]
    have h1 : (n+1-(k+1))/2 = (n-(k+2))/2+1 := by omega
    have h2 : (n-k)/2 = (n-(k+2))/2+1 := by omega
    rw [h1,h2,Nat.choose_succ_succ,Nat.cast_add]
    ring
  · by_cases h' : k ≤ n
    · simp [entry, h, h', show (n-k)/2=0 by omega]
    · simp [entry,h,h',show ¬k+1≤n+1 by omega]

private lemma entry_one (n : ℕ) : b (n+1) = b n + entry n 1 := by
  cases n with
  | zero => decide
  | succ m =>
    have h : (m+1+1)/2 = m/2+1 := by omega
    simp only [b, OMA.S_oeis_a283436.middle, entry, Nat.succ_sub_one, Nat.succ_eq_add_one,
      if_pos (by omega : 1 ≤ m+1), h, Nat.choose_succ_succ (m+1), Nat.cast_add]
    have eqv : (m+1).choose (m/2+1) = (m+1).choose ((m+1)/2) := by
      by_cases e : m/2+1=(m+1)/2
      · rw [e]
      · rw [← Nat.choose_symm (by omega : (m+1)/2 ≤ m+1)]
        congr 1; omega
    rw [eqv]
    ring

private lemma M_xq (k n : ℕ) : M (X^n*q k) = entry n k := by
  induction k using Nat.twoStepInduction generalizing n with
  | zero => simp [q_zero,M_pow,entry,b,OMA.S_oeis_a283436.middle]
  | one =>
    rw [q_one, mul_sub, mul_one, ← pow_succ, map_sub, M_pow, M_pow, entry_one]
    ring
  | more k h0 h1 =>
    rw [q_next, mul_sub, ← mul_assoc, ← pow_succ, map_sub, h1, h0, entry_step]
    ring

private lemma M_mul_q (p : P) (k : ℕ) (h : p.natDegree ≤ k) :
    M (p*q k) = p.coeff k := by
  have ep := p.as_sum_range_C_mul_X_pow' (n:=k+1) (by omega)
  calc
    _ = M ((∑ i ∈ range (k+1), C (p.coeff i)*X^i)*q k) :=
      congrArg (fun f : P => M (f*q k)) ep
    _ = ∑ i ∈ range (k+1), p.coeff i * entry i k := by
      simp only [Finset.sum_mul, map_sum, ← smul_eq_C_mul, smul_mul_assoc,
        map_smul, smul_eq_mul, M_xq]
    _ = _ := by
      rw [Finset.sum_eq_single k]
      · simp [entry]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        simp [entry,show ¬ k ≤ j by omega]
      · simp

theorem ortho (i j : ℕ) : M (q i*q j) = if i=j then 1 else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [M_mul_q _ _ (by rw [q_degree]; omega),coeff_eq_zero_of_natDegree_lt (by rw [q_degree]; omega),if_neg (by omega)]
  · rw [M_mul_q _ _ (by rw [q_degree]), if_pos rfl]
    simpa only [q_degree] using (q_monic i).coeff_natDegree
  · rw [mul_comm,M_mul_q _ _ (by rw [q_degree]; omega),coeff_eq_zero_of_natDegree_lt (by rw [q_degree]; omega),if_neg (by omega)]

end A283436

namespace A283436Hankel

open Polynomial Matrix Finset

abbrev P := ℤ[X]
abbrev Func := P →ₗ[ℤ] ℤ

noncomputable def c : ℕ → P
  | 0 => 1
  | 1 => X-1
  | k+2 => (X-1)^2 * X^k

private lemma changeColumns {N : ℕ} (row : Fin N → Func) (p : ℕ → P)
    (deg : ∀ i, (p i).natDegree=i) (mon : ∀ i, (p i).Monic) :
    (Matrix.of fun i j : Fin N => row i (p j)).det =
      (Matrix.of fun i j : Fin N => row i (X^j.val)).det := by
  let B : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => (p j).coeff i
  have hb : B.det = 1 := Matrix.det_matrixOfPolynomials _ (fun i => deg i) (fun i => mon i)
  have hmatrix : (Matrix.of fun i j : Fin N => row i (p j)) =
      (Matrix.of fun i j : Fin N => row i (X^j.val)) * B := by
    ext i j
    have he := (p j).as_sum_range_C_mul_X_pow' (n:=N) (by rw [deg]; exact j.isLt)
    rw [← Fin.sum_univ_eq_sum_range] at he
    change row i (p j) = _
    conv_lhs => rw [he]
    simp only [← Polynomial.smul_eq_C_mul, map_sum, map_smul, smul_eq_mul,
      Matrix.mul_apply, Matrix.of_apply, B]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hmatrix, Matrix.det_mul, hb, mul_one]

private def border (f : Fin 4 → ℕ → ℤ) (n : ℕ) : Matrix (Fin (n+4)) (Fin (n+4)) ℤ :=
  Matrix.of fun i j => if h : i.val < 4 then f ⟨i.val,h⟩ j.val
    else if i.val = j.val+4 then 1 else 0

private lemma borderDet (f : Fin 4 → ℕ → ℤ) (n : ℕ) :
    (border f n).det = (Matrix.of fun i j : Fin 4 => f i (n+j.val)).det := by
  induction n generalizing f with
  | zero =>
    congr 1
    ext i j
    simp [border]
  | succ n ih =>
    let r : Fin ((n+4)+1) := ⟨4,by omega⟩
    rw [Matrix.det_succ_row (border f (n+1)) r, Finset.sum_eq_single (0 : Fin ((n+4)+1))]
    · have hm : (border f (n+1)).submatrix r.succAbove (0 : Fin ((n+4)+1)).succAbove =
            border (fun i j => f i (j+1)) n := by
        ext i j
        by_cases h : i.val < 4
        · rw [Matrix.submatrix_apply, Fin.succAbove_of_castSucc_lt _ _ (by exact h)]
          simp [border, h]
        · rw [Matrix.submatrix_apply, Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_gt h)]
          simp [border, h, show ¬ i.val+1<4 by omega]
      rw [hm, ih]
      have hr : border f (n+1) r 0 = 1 := by simp [border,r]
      rw [hr]
      norm_num [r]
      congr 1
      ext i j
      simp only [Matrix.of_apply]
      congr 1
      omega
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [border,r,hj]
    · simp

private lemma dropFirst {n : ℕ} (a : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h : ∀ j, a 0 j = if j.val=0 then 1 else 0) :
    a.det = (a.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · simp [h]
  · intro j _ hj
    have h' : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [h,h']
  · simp



private noncomputable def mulArg (L : Func) (u : P) : Func where
  toFun v := L (u*v)
  map_add' v w := by rw [mul_add, map_add]
  map_smul' r v := by rw [Algebra.mul_smul_comm, map_smul]; rfl

private noncomputable def basisRow (q : ℕ → P) : ℕ → P
  | 0 => 1
  | 1 => X
  | k+2 => X^2 * q k

private lemma cMon : ∀ k, (c k).Monic
  | 0 => monic_one
  | 1 => by simpa [c] using monic_X_sub_C (1 : ℤ)
  | k+2 => ((cMon 1).pow 2).mul (monic_X_pow k)

private lemma cDeg : ∀ k, (c k).natDegree=k
  | 0 => natDegree_one
  | 1 => by simpa [c] using natDegree_X_sub_C (1 : ℤ)
  | k+2 => by
    change ((c 1)^2 * X^k).natDegree = _
    rw [natDegree_mul (pow_ne_zero _ (cMon 1).ne_zero) (pow_ne_zero _ X_ne_zero),
      natDegree_pow, cDeg 1, natDegree_X_pow]
    omega

private lemma bMon (q : ℕ → P) (hq : ∀ i, (q i).Monic) : ∀ k, (basisRow q k).Monic
  | 0 => monic_one
  | 1 => monic_X
  | k+2 => (monic_X_pow 2).mul (hq k)

private lemma bDeg (q : ℕ → P) (deg : ∀ i, (q i).natDegree=i) (mon : ∀ i, (q i).Monic) :
    ∀ k, (basisRow q k).natDegree=k
  | 0 => natDegree_one
  | 1 => natDegree_X
  | k+2 => by
    change ((X:P)^2 * q k).natDegree = _
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (mon k).ne_zero, natDegree_X_pow, deg]
    omega

private noncomputable def augRow (q : ℕ → P) (M : Func) (F : Fin 4 → Func) (i : ℕ) : Func :=
  if h : i < 4 then F ⟨i,h⟩ else mulArg M (q (i-4))

theorem hankelFour (n : ℕ) (q : ℕ → P) (L M : Func) (F : Fin 4 → Func)
    (deg : ∀ i, (q i).natDegree=i) (mon : ∀ i, (q i).Monic)
    (ortho : ∀ i j, M (q i * q j) = if i=j then 1 else 0)
    (shift : ∀ f : P, L (X^2 * f) = M ((X-1)^2 * f))
    (fzero : ∀ i : Fin 4, F i (c 0) = if i.val=0 then 1 else 0)
    (fone : ∀ i : Fin 4, F i (c 1) = if i.val=1 then 1 else 0)
    (frest : ∀ (i : Fin 4) (k : ℕ), F i (c (k+2)) =
      if i.val=2 then L (X^k) else if i.val=3 then L (X^(k+1)) else 0) :
    (Matrix.of fun i j : Fin (n+2) => L (X^(i.val+j.val))).det =
      (Matrix.of fun i j : Fin 4 => F i (q (n+j.val))).det := by
  let ar := augRow q M F
  let K : Matrix (Fin (n+4)) (Fin (n+4)) ℤ := Matrix.of fun i j => ar i.val (c j.val)
  have htop : ∀ j : Fin (n+4), K 0 j = if j.val=0 then 1 else 0 := by
    intro j
    change F 0 (c j.val) = _
    obtain ⟨k,hk⟩ := j
    rcases k with _|_|k
    · simp [fzero]
    · simp [fone]
    · simp [frest]
  have hnext : ∀ j : Fin (n+3), (K.submatrix Fin.succ Fin.succ) 0 j =
      if j.val=0 then 1 else 0 := by
    intro j
    change F 1 (c (j.val+1)) = _
    obtain ⟨k,hk⟩ := j
    rcases k with _|k
    · simp [fone]
    · simp [frest]
  have hlower : (K.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ =
      (Matrix.of fun i j : Fin (n+2) => mulArg L (X^i.val) (basisRow q j.val))ᵀ := by
    ext i j
    change ar (i.val+2) (c (j.val+2)) = L (X^j.val * basisRow q i.val)
    obtain ⟨i,hi⟩ := i
    rcases i with _|_|k
    · change F 2 (c (j.val+2)) = _
      simp [frest,basisRow]
    · change F 3 (c (j.val+2)) = _
      simp [frest,basisRow,pow_succ]
    · change M (q k * ((X-1)^2 * X^j.val)) = L (X^j.val*(X^2*q k))
      rw [show X^j.val*(X^2*q k) = X^2*(q k*X^j.val) by ring, shift]
      congr 1
      ring
  have hH : K.det = (Matrix.of fun i j : Fin (n+2) => L (X^(i.val+j.val))).det := by
    rw [dropFirst K htop, dropFirst _ hnext, hlower, Matrix.det_transpose,
      changeColumns _ _ (bDeg q deg mon) (bMon q mon)]
    simp [mulArg,pow_add]
  have hr : K.det = (Matrix.of fun i j : Fin (n+4) => ar i.val (q j.val)).det :=
    (changeColumns (fun i => ar i.val) c cDeg cMon).trans
      (changeColumns (fun i => ar i.val) q deg mon).symm
  have hborder : (Matrix.of fun i j : Fin (n+4) => ar i.val (q j.val)) =
      border (fun i k => F i (q k)) n := by
    ext i j
    by_cases h : i.val < 4
    · simp [ar,augRow,border,h]
    · simp only [ar,augRow,border,Matrix.of_apply,dif_neg h,mulArg,LinearMap.coe_mk,
        AddHom.coe_mk,ortho]
      by_cases e : i.val-4 = j.val
      · simp [show i.val = j.val+4 by omega]
      · simp [e,show ¬ i.val = j.val+4 by omega]
  rw [← hH, hr, hborder, borderDet]

end A283436Hankel

namespace OMA.S_oeis_a283436

private def rowBase (i k : ℕ) : ℤ :=
  match i with
  | 0 => [1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1].getD k 0
  | 1 => [0, 1, 1, -1, -3, -2, 2, 5, 3, -3, -7, -4].getD k 0
  | 2 => [0, 0, 1, 1, -1, -3, -2, 3, 7, 2, -9, -10].getD k 0
  | _ => [0, 0, 0, 1, 1, -1, -2, 0, 2, 1, -1, -1].getD k 0

private def rowSlope (i k : ℕ) : ℤ :=
  match i with
  | 1 => [4, 8, 4, -4, -8, -4, 4, 8, 4, -4, -8, -4].getD k 0
  | 2 => [4, 14, 4, -10, -8, 2, 4, 2, 4, 2, -8, -10].getD k 0
  | _ => 0

/-- The four coefficient rows, affine in the quotient on the twelve residue classes. -/
def terminalRow (i : Fin 4) (n : ℕ) : ℤ :=
  rowBase i.val (n % 12) + (n / 12 : ℕ) * rowSlope i.val (n % 12)

private def termBase (k : ℕ) : ℤ :=
  [1, 1, 1, 1, -2, -3, -10, -10, -17, -20, -27, -31].getD k 0

private def termSlope (k : ℕ) : ℤ :=
  [2, 2, -12, -18, -26, -32, -46, -46, -60, -66, -74, -80].getD k 0

/-- The closed form on the twelve residue classes, including the term of index zero. -/
def terminalValue (n : ℕ) : ℤ :=
  termBase (n % 12) + (n / 12 : ℕ) * termSlope (n % 12) - 48 * (n / 12 : ℕ)^2

private theorem blockMod (q s : ℕ) : (12*q+s)%12 = s%12 := by omega
private theorem blockDiv (q s : ℕ) : (12*q+s)/12 = q+s/12 := by omega

private theorem rowAt (i : Fin 4) (q s : ℕ) :
    terminalRow i (12*q+s) =
    rowBase i.val (s%12) + ((q:ℤ) + (s/12:ℕ)) * rowSlope i.val (s%12) := by
  simp [terminalRow, blockDiv]

private theorem termAt (q s : ℕ) :
    terminalValue (12*q+s) = termBase (s%12) + ((q:ℤ)+(s/12:ℕ)) * termSlope (s%12)
      - 48 * ((q:ℤ)+(s/12:ℕ))^2 := by
  simp [terminalValue, blockDiv]

private theorem blocks (n : ℕ) : ∃ q r : ℕ, r<12 ∧ n=12*q+r :=
  ⟨n/12,n%12,Nat.mod_lt _ (by decide),by omega⟩

set_option maxHeartbeats 1000000 in
/-- Direct substitution of the four affine tables into the moment recurrences. -/
theorem terminalRow_steps (k : ℕ) :
    terminalRow 0 (k+2) = terminalRow 0 (k+1) - terminalRow 0 k ∧
    terminalRow 1 (k+2) = terminalRow 0 (k+1) + terminalRow 1 (k+1) - terminalRow 1 k ∧
    terminalRow 2 (k+2) = terminalRow 3 (k+1) + terminalRow 1 (k+1) - terminalRow 2 k ∧
    terminalRow 3 (k+2) = -terminalRow 0 (k+1) - terminalRow 3 k := by
  obtain ⟨q,r,hr,rfl⟩ := blocks k
  interval_cases r <;> simp only [Nat.add_assoc, rowAt] <;>
    norm_num [rowBase, rowSlope, List.getD]
  all_goals (repeat' apply And.intro)
  all_goals ring

theorem terminalRow_zero :
    terminalRow 0 0 = 1 ∧ terminalRow 1 0 = 0 ∧ terminalRow 2 0 = 0 ∧
    terminalRow 3 0 = 0 := by decide

theorem terminalRow_one :
    terminalRow 0 1 = 0 ∧ terminalRow 1 1 = 1 ∧ terminalRow 2 1 = 0 ∧
    terminalRow 3 1 = 0 := by decide

private def lastRowsMinor (M : Matrix (Fin 4) (Fin 4) ℤ) (i j k : Fin 4) : ℤ :=
  M 1 i * M 2 j * M 3 k - M 1 i * M 2 k * M 3 j -
  M 1 j * M 2 i * M 3 k + M 1 j * M 2 k * M 3 i +
  M 1 k * M 2 i * M 3 j - M 1 k * M 2 j * M 3 i

private theorem detFour (M : Matrix (Fin 4) (Fin 4) ℤ) : M.det =
      M 0 0 * lastRowsMinor M 1 2 3 - M 0 1 * lastRowsMinor M 0 2 3 +
      M 0 2 * lastRowsMinor M 0 1 3 - M 0 3 * lastRowsMinor M 0 1 2 := by
  rw [Matrix.det_succ_row_zero (n := 3)]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:ℤ)^0 * M 0 0 * lastRowsMinor M 1 2 3 +
      ((-1)^1 * M 0 1 * lastRowsMinor M 0 2 3 +
      ((-1)^2 * M 0 2 * lastRowsMinor M 0 1 3 + (-1)^3 * M 0 3 * lastRowsMinor M 0 1 2)) = _
  ring

set_option maxHeartbeats 3500000 in
/-- The four-by-four minor has the stated quadratic on each residue class. -/
theorem terminalDet (k : ℕ) :
    (Matrix.det (Matrix.of fun i j : Fin 4 => terminalRow i (k+j.val))) = terminalValue (k+1) := by
  obtain ⟨q,r,hr,rfl⟩ := blocks k
  rw [detFour]
  simp only [lastRowsMinor, Matrix.of_apply]
  interval_cases r <;>
    simp only [Nat.add_assoc, rowAt, termAt] <;>
    norm_num [rowBase, rowSlope, termBase, termSlope, List.getD] <;> ring

private theorem valueStep (k : ℕ) :
    terminalValue (k+11) = terminalValue (k+9) + terminalValue (k+8) -
    terminalValue (k+6) + terminalValue (k+5) - terminalValue (k+3) -
    terminalValue (k+2) + terminalValue k := by
  obtain ⟨q,r,hr,rfl⟩ := blocks k
  interval_cases r <;> simp only [Nat.add_assoc, termAt] <;>
    norm_num [termBase, termSlope, List.getD] <;> ring

set_option maxHeartbeats 1300000 in
open PowerSeries in
theorem finish283436 (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hdet : ∀ k : ℕ, a (k+1) = Matrix.det (Matrix.of fun i j : Fin 4 => terminalRow i (k+j.val))) :
    mk a * ((1-X)^3 * (1+X)^2 * (1-X+X^2) * (1+X+X^2)^2) =
      1+X-X^3-4*X^4-4*X^5-9*X^6-5*X^7-3*X^8-X^9+X^10 ∧
    ∀ n : ℕ, 10 < n →
      a n = a (n-2)+a (n-3)-a (n-5)+a (n-6)-a (n-8)-a (n-9)+a (n-11) := by
  have hv (n : ℕ) : a n = terminalValue n := by
    cases n with
    | zero => rw [h0]; decide
    | succ k => exact (hdet k).trans (terminalDet k)
  have recu (n : ℕ) (hn : 10 < n) :
      a n = a (n-2)+a (n-3)-a (n-5)+a (n-6)-a (n-8)-a (n-9)+a (n-11) := by
    simp only [hv]
    simpa only [show n-11+11=n by omega, show n-11+9=n-2 by omega,
      show n-11+8=n-3 by omega, show n-11+6=n-5 by omega,
      show n-11+5=n-6 by omega, show n-11+3=n-8 by omega,
      show n-11+2=n-9 by omega] using valueStep (n-11)
  refine ⟨?_,recu⟩
  let F : PowerSeries ℤ := mk a
  change F * _ = _
  calc
    F * ((1-X)^3*(1+X)^2*(1-X+X^2)*(1+X+X^2)^2) =
      F - F*X^2 - F*X^3 + F*X^5 - F*X^6 + F*X^8 + F*X^9 - F*X^11 := by ring
    _ = 1 + X^1 - X^3 - 4 • X^4 - 4 • X^5 - 9 • X^6 - 5 • X^7 -
      3 • X^8 - X^9 + X^10 := by
      ext n
      simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow,
        coeff_one, F, coeff_mk]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      by_cases hn : 10 < n
      · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
        linarith [recu n hn]
      · interval_cases n <;> norm_num [hv, terminalValue, termBase, termSlope, List.getD]
    _ = _ := by simp only [nsmul_eq_mul]; ring

end OMA.S_oeis_a283436

namespace A283436
open Polynomial

/-- First divided difference at 1. -/
private noncomputable def dd (p : P) : P := p /ₘ (X-C (1:ℤ))

private lemma dd_spec (p : P) : (X-1)*dd p = p-C (p.eval 1) := by
  have h := modByMonic_add_div p (X-C (1:ℤ))
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  simpa only [map_one, dd] using (eq_sub_of_add_eq' h)

private lemma xm_ne : (X-1 : P) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:ℤ))

private lemma dd_add (p t : P) : dd (p+t) = dd p + dd t := by
  apply mul_left_cancel₀ xm_ne
  simp only [mul_add, dd_spec, eval_add, map_add]
  ring

private noncomputable def D : P →ₗ[ℤ] P :=
  ({toFun := dd, map_zero' := by
      apply mul_left_cancel₀ xm_ne
      simp [dd_spec]
    map_add' := dd_add} : P →+ P).toIntLinearMap

private lemma D_spec (p : P) : (X-1)*D p = p-C (p.eval 1) := dd_spec p

private lemma D_C (z : ℤ) : D (C z) = 0 := by
  apply mul_left_cancel₀ xm_ne
  rw [D_spec]
  simp

private lemma D_mul (p : P) : D ((X-1)*p) = p := by
  apply mul_left_cancel₀ xm_ne
  rw [D_spec]
  simp

private lemma D_X (p : P) : D (X*p) = X*D p + C (p.eval 1) := by
  apply mul_left_cancel₀ xm_ne
  rw [D_spec]
  simp only [eval_mul,eval_X,one_mul]
  linear_combination -X * D_spec p

private noncomputable def atOne : P →ₗ[ℤ] ℤ := (aeval (1:ℤ)).toLinearMap

private lemma atOne_apply (p : P) : atOne p = p.eval 1 := by
  simp [atOne,aeval_def]

private noncomputable def rowA := atOne
private noncomputable def rowB := atOne.comp D
private noncomputable def rowJ := L.comp (D.comp D)
private noncomputable def rowK := (L.comp (LinearMap.mulLeft ℤ (X:P))).comp (D.comp D)

/-- The two Taylor coefficients and the two moment functionals on the remainder. -/
noncomputable def F : Fin 4 → P →ₗ[ℤ] ℤ := ![rowA,rowB,rowJ,rowK]

private lemma D_one : D 1 = 0 := by simpa using D_C 1
private lemma D_xm : D (X-1) = 1 := by simpa using D_mul 1
private lemma D_sq (p : P) : D ((X-1)^2*p) = (X-1)*p := by
  rw [show (X-1)^2*p = (X-1)*((X-1)*p) by ring, D_mul]

theorem rows_zero (i : Fin 4) : F i 1 = if i.val = 0 then 1 else 0 := by
  fin_cases i <;>
    simp [F,rowA,rowB,rowJ,rowK,atOne_apply,D_one]

theorem rows_one (i : Fin 4) : F i (X-1) = if i.val = 1 then 1 else 0 := by
  fin_cases i <;>
    simp [F,rowA,rowB,rowJ,rowK,atOne_apply,D_xm,D_one]

theorem rows_tail (i : Fin 4) (k : ℕ) : F i ((X-1)^2*X^k) =
    if i.val = 2 then L (X^k) else if i.val = 3 then L (X^(k+1)) else 0 := by
  fin_cases i <;>
    simp [F,rowA,rowB,rowJ,rowK,atOne_apply,D_sq,D_mul,LinearMap.mulLeft_apply]
  rw [pow_succ']

private lemma L_one : L 1 = 1 := by simpa [OMA.S_oeis_a283436.s] using L_pow 0
private lemma L_X : L X = 0 := by simpa [OMA.S_oeis_a283436.s] using L_pow 1
private lemma M_one : M 1 = 1 := by simpa [b,OMA.S_oeis_a283436.middle] using M_pow 0
private lemma M_X : M X = 1 := by simpa [b,OMA.S_oeis_a283436.middle] using M_pow 1

private lemma D2_X (p : P) : D (D (X*p)) = X*D (D p) + C ((D p).eval 1) := by
  rw [D_X,map_add,D_X,D_C,add_zero]

private lemma moment_C (H : P →ₗ[ℤ] ℤ) (z : ℤ) : H (C z) = z*H 1 := by
  rw [show C z = z • (1:P) by simp [smul_eq_C_mul], map_smul,smul_eq_mul]

private lemma moment_xC (H : P →ₗ[ℤ] ℤ) (z : ℤ) : H (X*C z) = z*H X := by
  rw [show X*C z = z • (X:P) by simp [smul_eq_C_mul,mul_comm], map_smul,smul_eq_mul]

private lemma D2_remainder (p : P) :
    (X-1)^2*D (D p) = p-C (p.eval 1)-(X-1)*C ((D p).eval 1) := by
  linear_combination (X-1)*D_spec (D p) + D_spec p

private lemma shifted_D (p : P) : L (X^2*D (D p)) = M p - p.eval 1 := by
  rw [shift,D2_remainder,map_sub,map_sub,sub_mul,one_mul,map_sub,moment_xC,moment_C,moment_C,
    M_one,M_X]
  ring

private lemma row_steps (horth : ∀ n, M (q (n+1)) = 0) (k : ℕ) :
    F 0 (q (k+2)) = F 0 (q (k+1)) - F 0 (q k) ∧
    F 1 (q (k+2)) = F 0 (q (k+1)) + F 1 (q (k+1)) - F 1 (q k) ∧
    F 2 (q (k+2)) = F 3 (q (k+1)) + F 1 (q (k+1)) - F 2 (q k) ∧
    F 3 (q (k+2)) = -F 0 (q (k+1)) - F 3 (q k) := by
  have e0 (p : P) : F 0 p = p.eval 1 := atOne_apply p
  have e1 (p : P) : F 1 p = (D p).eval 1 := atOne_apply _
  have e2 (p : P) : F 2 p = L (D (D p)) := rfl
  have e3 (p : P) : F 3 p = L (X*D (D p)) := rfl
  have h2 (p : P) : F 2 (X*p) = F 3 p + F 1 p := by
    rw [e2,e3,e1,D2_X,map_add,moment_C,L_one,mul_one]
  have h3 (p : P) : F 3 (X*p) = M p - F 0 p := by
    rw [e3,e0,D2_X,mul_add,map_add,← mul_assoc,← pow_two,shifted_D,moment_xC,L_X,mul_zero,
      add_zero]
  have h0 (p : P) : F 0 (X*p) = F 0 p := by rw [e0,e0,eval_mul,eval_X,one_mul]
  have h1 (p : P) : F 1 (X*p) = F 0 p + F 1 p := by
    rw [e1,e0,e1,D_X,eval_add,eval_mul,eval_X,one_mul,eval_C,add_comm]
  rw [q_next]
  simp only [map_sub,h0,h1,h2,h3,horth,zero_sub,and_self]

theorem rows_eq (r : Fin 4 → ℕ → ℤ)
    (hz : r 0 0 = 1 ∧ r 1 0 = 0 ∧ r 2 0 = 0 ∧ r 3 0 = 0)
    (ho : r 0 1 = 0 ∧ r 1 1 = 1 ∧ r 2 1 = 0 ∧ r 3 1 = 0)
    (hs : ∀ k, r 0 (k+2) = r 0 (k+1) - r 0 k ∧
      r 1 (k+2) = r 0 (k+1) + r 1 (k+1) - r 1 k ∧
      r 2 (k+2) = r 3 (k+1) + r 1 (k+1) - r 2 k ∧
      r 3 (k+2) = -r 0 (k+1) - r 3 k)
    (i : Fin 4) (k : ℕ) : F i (q k) = r i k := by
  have horth (n : ℕ) : M (q (n+1)) = 0 := by simpa [q_zero] using ortho (n+1) 0
  induction k using Nat.twoStepInduction generalizing i with
  | zero =>
    rw [q_zero,rows_zero]
    fin_cases i <;> simp [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  | one =>
    rw [q_one,rows_one]
    fin_cases i <;> simp [ho.1,ho.2.1,ho.2.2.1,ho.2.2.2]
  | more k h0 h1 =>
    have h := row_steps horth k
    have t := hs k
    fin_cases i
    · change F 0 (q (k+2)) = r 0 (k+2)
      rw [h.1,t.1,h0,h1]
    · change F 1 (q (k+2)) = r 1 (k+2)
      rw [h.2.1,t.2.1,h0,h1,h1]
    · change F 2 (q (k+2)) = r 2 (k+2)
      rw [h.2.2.1,t.2.2.1,h0,h1,h1]
    · change F 3 (q (k+2)) = r 3 (k+2)
      rw [h.2.2.2,t.2.2.2,h0,h1]

end A283436

open OMA.S_oeis_a283436 A283436

theorem OMA.solution : type_of% @OMA.S_oeis_a283436.main := by
  apply finish283436 a
  · rw [a, Matrix.det_fin_one]
    rfl
  · intro k
    have h := A283436Hankel.hankelFour k q L M F q_degree q_monic ortho shift
      rows_zero rows_one rows_tail
    simpa only [a, L_pow,
      rows_eq terminalRow terminalRow_zero terminalRow_one terminalRow_steps] using h
