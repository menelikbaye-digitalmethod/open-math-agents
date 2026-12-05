import OMAStatements.S_oeis_a239230
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Proof of OEIS A239230 (Mathar's recurrence and Kurkov's binomial formula)

1. For Mathar's seven-step D-finite recurrence, we express `A` in the 4-dimensional
   `ℚ(X)`-basis `{1, S, T, S * T}` and split `A = U0 + U1 + U2` along the three
   `θ`-invariant subspaces `{1}`, `{S}`, and `{T, S * T}` (where `θ = X d/dX`).
   Each subspace yields a cleared-denominator polynomial identity checked in `ℤ[X]`,
   showing that the operator `∑ k, Q_k(X) θ^k` maps `A` to a degree-7 polynomial
   whose degree-7 coefficient is `1138854670092`.
2. For Kurkov's coefficient formula, setting `F = 1 - V` gives the algebraic
   relation `F^4 + F^3 - X F^2 - X F + X^2 = 0`, whose compositional inverse is
   `G(Y) = Y / Φ(Y)` with `Φ(Y) = (1 + Y)^{-1} C̃(Y / (1 + Y))` and `C̃` the Catalan
   series. A self-contained formal power series Lagrange inversion lemma yields
   both the Catalan convolution formula `[Z^i] C̃^n = n / (n + 2i) * C(n + 2i, i)`
   and `[X^n] A = [Y^{n-1}] (Φ^n / (1 - Y)) = kurkov n`.
-/

namespace OMA.A239230Proof

open PowerSeries OMA.S_oeis_a239230

noncomputable section

/-! ## Basic helpers on `PowerSeries ℚ` -/

lemma ofNat_ne_zero_ps (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  simp only [map_ofNat, map_zero] at hc
  exact NeZero.ne (OfNat.ofNat n : ℚ) hc

lemma derivative_one_ps : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  rw [← map_one C, derivative_C]

lemma subst_C' {G : PowerSeries ℚ} (r : ℚ) : PowerSeries.subst G (C r) = C r :=
  PowerSeries.subst_C r

lemma subst_zero' {G : PowerSeries ℚ} : PowerSeries.subst G (0 : PowerSeries ℚ) = 0 := by
  rw [← map_zero C, subst_C', map_zero]

lemma subst_one' {G : PowerSeries ℚ} : PowerSeries.subst G (1 : PowerSeries ℚ) = 1 := by
  rw [← map_one C, subst_C', map_one]

lemma subst_ofNat' {G : PowerSeries ℚ} (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.subst G (OfNat.ofNat n : PowerSeries ℚ) = OfNat.ofNat n := by
  rw [← map_ofNat C n, subst_C', map_ofNat]

lemma subst_sum {ι : Type*} (s : Finset ι) {G : PowerSeries ℚ} (hG : PowerSeries.HasSubst G)
    (f : ι → PowerSeries ℚ) :
    PowerSeries.subst G (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.subst G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subst_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PowerSeries.subst_add hG, ih, Finset.sum_insert ha]

/-! ## Euler operator `theta = X * derivative ℚ` -/

def theta (F : PowerSeries ℚ) : PowerSeries ℚ := X * derivative ℚ F

lemma theta_add (F G : PowerSeries ℚ) : theta (F + G) = theta F + theta G := by
  simp [theta, map_add, mul_add]

lemma theta_sub (F G : PowerSeries ℚ) : theta (F - G) = theta F - theta G := by
  simp [theta, map_sub, mul_sub]

lemma theta_neg (F : PowerSeries ℚ) : theta (-F) = -theta F := by
  simp [theta, map_neg]

lemma theta_C (c : ℚ) : theta (C c) = 0 := by
  simp [theta, derivative_C]

lemma theta_one : theta (1 : PowerSeries ℚ) = 0 := by
  rw [← map_one C, theta_C]

lemma theta_ofNat (n : ℕ) [n.AtLeastTwo] : theta (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
  rw [← map_ofNat C n, theta_C]

lemma theta_X : theta (X : PowerSeries ℚ) = X := by
  simp [theta, derivative_X]

lemma theta_mul (F G : PowerSeries ℚ) : theta (F * G) = F * theta G + G * theta F := by
  simp only [theta, Derivation.leibniz, smul_eq_mul]
  ring

lemma theta_pow (F : PowerSeries ℚ) (n : ℕ) :
    theta (F ^ n) = C (n : ℚ) * F ^ (n - 1) * theta F := by
  simp only [theta, derivative_pow, map_natCast]
  ring

lemma theta_iter_add (k : ℕ) (F G : PowerSeries ℚ) :
    theta^[k] (F + G) = theta^[k] F + theta^[k] G := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, theta_add, ih]

lemma coeff_theta (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (theta F) = (n : ℚ) * coeff n F := by
  cases n with
  | zero =>
    simp [theta]
  | succ n =>
    rw [theta, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma coeff_theta_iter (k : ℕ) (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (theta^[k] F) = (n : ℚ) ^ k * coeff n F := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_theta, pow_succ']
    ring

/-! ## Integer polynomial arithmetic via `List ℤ` for fast kernel verification -/

def padd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: padd as bs

def pneg : List ℤ → List ℤ
  | [] => []
  | a :: as => (-a) :: pneg as

def psub (a b : List ℤ) : List ℤ := padd a (pneg b)

def pscale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (c * a) :: pscale c as

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => padd (pscale a b) (0 :: pmul as b)

def ppow (a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => pmul a (ppow a n)

def pdiffAux (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: as => ((k : ℤ) * a) :: pdiffAux (k + 1) as

def ptheta (a : List ℤ) : List ℤ := pdiffAux 0 a

def pnorm : List ℤ → List ℤ
  | [] => []
  | a :: l =>
    match pnorm l with
    | [] => if a = 0 then [] else [a]
    | l' => a :: l'

def evalPS : List ℤ → PowerSeries ℚ
  | [] => 0
  | a :: l => C (a : ℚ) + X * evalPS l

lemma evalPS_padd (a b : List ℤ) : evalPS (padd a b) = evalPS a + evalPS b := by
  induction a generalizing b with
  | nil => simp [padd, evalPS]
  | cons x xs ih =>
    cases b with
    | nil => simp [padd, evalPS]
    | cons y ys =>
      simp only [padd, evalPS, ih, Int.cast_add, map_add]
      ring

lemma evalPS_pneg (a : List ℤ) : evalPS (pneg a) = -evalPS a := by
  induction a with
  | nil => simp [pneg, evalPS]
  | cons x xs ih =>
    simp only [pneg, evalPS, ih, Int.cast_neg, map_neg]
    ring

lemma evalPS_psub (a b : List ℤ) : evalPS (psub a b) = evalPS a - evalPS b := by
  rw [psub, evalPS_padd, evalPS_pneg, sub_eq_add_neg]

lemma evalPS_pscale (c : ℤ) (a : List ℤ) : evalPS (pscale c a) = C (c : ℚ) * evalPS a := by
  induction a with
  | nil => simp [pscale, evalPS]
  | cons x xs ih =>
    simp only [pscale, evalPS, ih, Int.cast_mul, map_mul]
    ring

lemma evalPS_pmul (a b : List ℤ) : evalPS (pmul a b) = evalPS a * evalPS b := by
  induction a with
  | nil => simp [pmul, evalPS]
  | cons x xs ih =>
    simp only [pmul, evalPS_padd, evalPS_pscale, evalPS, ih, Int.cast_zero, map_zero, zero_add]
    ring

lemma evalPS_ppow (a : List ℤ) (n : ℕ) : evalPS (ppow a n) = evalPS a ^ n := by
  induction n with
  | zero => simp [ppow, evalPS]
  | succ n ih => simp [ppow, evalPS_pmul, ih, pow_succ']

lemma evalPS_pdiffAux (k : ℕ) (a : List ℤ) :
    evalPS (pdiffAux k a) = C (k : ℚ) * evalPS a + theta (evalPS a) := by
  induction a generalizing k with
  | nil => simp [pdiffAux, evalPS, theta]
  | cons x xs ih =>
    simp only [pdiffAux, evalPS, ih, theta_add, theta_C, theta_mul, theta_X]
    push_cast
    rw [map_mul, map_add, map_one]
    ring

lemma evalPS_ptheta (a : List ℤ) : evalPS (ptheta a) = theta (evalPS a) := by
  rw [ptheta, evalPS_pdiffAux]
  simp

lemma evalPS_pnorm (a : List ℤ) : evalPS (pnorm a) = evalPS a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [pnorm]
    cases h : pnorm xs with
    | nil =>
      rw [h] at ih
      simp only [evalPS] at ih
      by_cases hx : x = 0
      · subst hx; simp [evalPS, ← ih]
      · simp [hx, evalPS, ← ih]
    | cons y ys =>
      rw [h] at ih
      change C (x : ℚ) + X * evalPS (y :: ys) = C (x : ℚ) + X * evalPS xs
      rw [ih]

lemma coeff_evalPS (l : List ℤ) (n : ℕ) :
    coeff n (evalPS l) = ((l.getD n 0 : ℤ) : ℚ) := by
  induction l generalizing n with
  | nil => simp [evalPS]
  | cons a l ih =>
    cases n with
    | zero => simp [evalPS]
    | succ n =>
      rw [evalPS, map_add, coeff_C, if_neg (Nat.succ_ne_zero n), zero_add,
          coeff_succ_X_mul, ih, List.getD_cons_succ]

lemma evalPS_eq_sum (l : List ℤ) :
    evalPS l = ∑ j ∈ Finset.range l.length, C ((l.getD j 0 : ℤ) : ℚ) * X ^ j := by
  induction l with
  | nil => simp [evalPS]
  | cons a l ih =>
    simp only [evalPS, List.length_cons, Finset.sum_range_succ']
    rw [ih, Finset.mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-! ## Part 1 & 2: Mathar's 7-step recurrence -/

def d1L : List ℤ := [1, -4]
def d2L : List ℤ := [4, 9]
def d3L : List ℤ := [2, -2, 1]
def d13L : List ℤ := pmul d1L d3L
def MstepL : List ℤ := pscale 2 (pmul d1L (pmul d2L d3L))

def QL : ℕ → List ℤ
  | 0 => [80283325584, -133019955264, -998671055928, 4721766903480,
          -806049932496, 3135420860496, 1603822687368, -2277709340184]
  | 1 => [-298512866472, 635061104744, 2636335148684, -12578674363484,
          8152517812904, 5841878663034, 5010672448268, -9246510632160]
  | 2 => [342315933792, -1014801595980, -1746858549010, 8737195062540,
          -12168980181335, 3314943889862, 6138528512140, -12392172993960]
  | 3 => [-141607619832, 621277126288, 513337723900, -3436487333440,
          541878644620, 4740695618958, 6379070909848, -6616584659520]
  | 4 => [17521226928, -108516679788, -57647707646, 1104332263320,
          -587491214125, -2373849695822, 2628244359392, -1193212957536]
  | _ => []

def RpolyL : List ℤ :=
  [0, 0, 0, 103948668000, -414143562744, -1058136530640, -801911343684, 1138854670092]

def u0L : ℕ → List ℤ
  | 0 => [0, 1, -1]
  | k + 1 =>
    let prev := u0L k
    pnorm (psub (pmul d3L (ptheta prev)) (pscale (k + 1 : ℤ) (pmul (ptheta d3L) prev)))

def u1L : ℕ → List ℤ
  | 0 => [0, 1, 1]
  | k + 1 =>
    let prev := u1L k
    pnorm (psub (pmul d3L (psub (pmul d1L (ptheta prev)) (pmul [0, 2] prev)))
      (pscale (k + 1 : ℤ) (pmul (ptheta d13L) prev)))

def u2L : ℕ → List ℤ × List ℤ
  | 0 => ([1, 3, -3], [-1, -1])
  | k + 1 =>
    let ab := u2L k
    let a := ab.1
    let b := ab.2
    let dlog := pscale 2 (padd
      (padd (pscale (k : ℤ) (pmul (ptheta d1L) (pmul d2L d3L)))
            (pscale (k + 1 : ℤ) (pmul d1L (pmul (ptheta d2L) d3L))))
      (pscale (k + 1 : ℤ) (pmul d1L (pmul d2L (ptheta d3L)))))
    let na := padd (padd (psub (pmul MstepL (ptheta a)) (pmul dlog a))
                         (pmul a (pmul d3L [2, 1, -36])))
                   (pmul b (pmul d3L [-2, 11, -12]))
    let nb := padd (padd (padd (psub (pmul MstepL (ptheta b)) (pmul dlog b))
                               (pmul b (pmul [0, -4] (pmul d2L d3L))))
                         (pmul a (pmul d3L [-2, 3])))
                   (pmul b (pmul d3L [2, 1, -36]))
    (pnorm na, pnorm nb)

def sumList : ℕ → (ℕ → List ℤ) → List ℤ
  | 0, _ => []
  | k + 1, f => padd (sumList k f) (f k)

lemma evalPS_sumList (n : ℕ) (f : ℕ → List ℤ) :
    evalPS (sumList n f) = ∑ k ∈ Finset.range n, evalPS (f k) := by
  induction n with
  | zero => simp [sumList, evalPS]
  | succ n ih =>
    rw [sumList, evalPS_padd, ih, Finset.sum_range_succ]

lemma id_u0L :
    pnorm (sumList 5 (fun k => pmul (QL k) (pmul (ppow d3L (4 - k)) (u0L k)))) =
      pnorm (pscale 2 (pmul (ppow d3L 5) RpolyL)) := by
  decide

lemma id_u1L :
    pnorm (sumList 5 (fun k => pmul (QL k) (pmul (ppow d13L (4 - k)) (u1L k)))) = [] := by
  decide

lemma id_u2aL :
    pnorm (sumList 5 (fun k => pmul (QL k) (pmul (ppow MstepL (4 - k)) (u2L k).1))) = [] := by
  decide

lemma id_u2bL :
    pnorm (sumList 5 (fun k => pmul (QL k) (pmul (ppow MstepL (4 - k)) (u2L k).2))) = [] := by
  decide

lemma sum_QL_eq_multiplier (j : ℕ) (hj : j < 8) (n : ℚ) :
    ∑ k ∈ Finset.range 5, (((QL k).getD j 0 : ℤ) : ℚ) * (n - (j : ℚ)) ^ k = multiplier j n := by
  interval_cases j <;> simp [Finset.sum_range_succ, QL, multiplier] <;> ring

def matharOp (F : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range 5, evalPS (QL k) * theta^[k] F

lemma matharOp_add (F G : PowerSeries ℚ) : matharOp (F + G) = matharOp F + matharOp G := by
  simp only [matharOp, theta_iter_add, mul_add, Finset.sum_add_distrib]

lemma coeff_matharOp (F : PowerSeries ℚ) (n : ℕ) (hn : 7 ≤ n) :
    coeff n (matharOp F) = residual F n := by
  rw [matharOp, map_sum]
  have hlen : ∀ k ∈ Finset.range 5, (QL k).length = 8 := by
    intro k hk
    simp only [Finset.mem_range] at hk
    interval_cases k <;> rfl
  have h1 : ∀ k ∈ Finset.range 5,
      coeff n (evalPS (QL k) * theta^[k] F) =
        ∑ j ∈ Finset.range 8,
          (((QL k).getD j 0 : ℤ) : ℚ) * ((n : ℚ) - (j : ℚ)) ^ k * coeff (n - j) F := by
    intro k hk
    rw [evalPS_eq_sum, hlen k hk, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hjn : j ≤ n := by omega
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos hjn, coeff_theta_iter,
        Nat.cast_sub hjn]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [OMA.S_oeis_a239230.residual]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [← Finset.sum_mul, sum_QL_eq_multiplier j hj (n : ℚ)]

lemma evalPS_d1L : evalPS d1L = (1 - 4 * X : PowerSeries ℚ) := by
  simp [d1L, evalPS, map_ofNat]; ring

lemma evalPS_d2L : evalPS d2L = (4 + 9 * X : PowerSeries ℚ) := by
  simp [d2L, evalPS, map_ofNat]; ring

lemma evalPS_d3L : evalPS d3L = (2 - 2 * X + X ^ 2 : PowerSeries ℚ) := by
  simp [d3L, evalPS, map_ofNat]; ring

lemma isUnit_of_constantCoeff_ne_zero {F : PowerSeries ℚ} (h : constantCoeff F ≠ 0) :
    IsUnit F :=
  isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

lemma u0_spec (U0 : PowerSeries ℚ) (hU0 : 2 * evalPS d3L * U0 = evalPS (u0L 0)) :
    ∀ k : ℕ, 2 * evalPS d3L ^ (k + 1) * theta^[k] U0 = evalPS (u0L k) := by
  intro k
  induction k with
  | zero => simpa using hU0
  | succ k ih =>
    have hd := congrArg theta ih
    rw [theta_mul, theta_mul, theta_ofNat 2, theta_pow, mul_zero, add_zero] at hd
    have hk1 : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
    rw [hk1] at hd
    have hstep : 2 * evalPS d3L ^ (k + 2) * theta (theta^[k] U0) =
        evalPS d3L * theta (evalPS (u0L k)) -
          C ((k + 1 : ℕ) : ℚ) * theta (evalPS d3L) * evalPS (u0L k) := by
      linear_combination evalPS d3L * hd - C ((k + 1 : ℕ) : ℚ) * theta (evalPS d3L) * ih
    rw [Function.iterate_succ_apply', hstep]
    simp only [u0L, evalPS_pnorm, evalPS_psub, evalPS_pmul, evalPS_pscale, evalPS_ptheta]
    push_cast
    ring

lemma u1_spec {S U1 : PowerSeries ℚ}
    (hθS : evalPS d1L * theta S = -2 * X * S)
    (hU1 : 2 * evalPS d13L * U1 = evalPS (u1L 0) * S) :
    ∀ k : ℕ, 2 * evalPS d13L ^ (k + 1) * theta^[k] U1 = evalPS (u1L k) * S := by
  intro k
  induction k with
  | zero => simpa using hU1
  | succ k ih =>
    have hd := congrArg theta ih
    rw [theta_mul, theta_mul, theta_mul, theta_ofNat 2, theta_pow, mul_zero, add_zero] at hd
    have hk1 : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
    rw [hk1] at hd
    have hd13 : evalPS d13L = evalPS d1L * evalPS d3L := evalPS_pmul d1L d3L
    have hstep : 2 * evalPS d13L ^ (k + 2) * theta (theta^[k] U1) =
        (evalPS d3L * (evalPS d1L * theta (evalPS (u1L k)) - 2 * X * evalPS (u1L k)) -
          C ((k + 1 : ℕ) : ℚ) * theta (evalPS d13L) * evalPS (u1L k)) * S := by
      have hcomb : 2 * evalPS d13L ^ (k + 2) * theta (theta^[k] U1) =
          evalPS d13L * (evalPS (u1L k) * theta S + S * theta (evalPS (u1L k))) -
            C ((k + 1 : ℕ) : ℚ) * theta (evalPS d13L) * (evalPS (u1L k) * S) := by
        linear_combination evalPS d13L * hd - C ((k + 1 : ℕ) : ℚ) * theta (evalPS d13L) * ih
      rw [hcomb, hd13]
      linear_combination evalPS d3L * evalPS (u1L k) * hθS
    rw [Function.iterate_succ_apply', hstep]
    simp only [u1L, evalPS_pnorm, evalPS_psub, evalPS_pmul, evalPS_pscale, evalPS_ptheta]
    have h02 : evalPS [0, 2] = 2 * X := by simp [evalPS, map_ofNat]; ring
    rw [h02]
    push_cast
    ring

lemma u2_spec {S T U2 : PowerSeries ℚ}
    (hS2 : S ^ 2 = 1 - 4 * X)
    (hθS : evalPS d1L * theta S = -2 * X * S)
    (hθT : 2 * evalPS d1L * evalPS d2L * theta T =
      (evalPS [2, 1, -36] + evalPS [-2, 3] * S) * T)
    (hU2 : 2 * evalPS d2L * evalPS d3L * U2 =
      (evalPS (u2L 0).1 + evalPS (u2L 0).2 * S) * T) :
    ∀ k : ℕ, 2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ k * theta^[k] U2 =
      (evalPS (u2L k).1 + evalPS (u2L k).2 * S) * T := by
  intro k
  induction k with
  | zero => simpa using hU2
  | succ k ih =>
    have hMstep : evalPS MstepL = 2 * evalPS d1L * evalPS d2L * evalPS d3L := by
      simp only [MstepL, evalPS_pscale, evalPS_pmul, Int.cast_ofNat, map_ofNat]
      ring
    have hθMstep : theta (evalPS MstepL) =
        2 * (theta (evalPS d1L) * evalPS d2L * evalPS d3L +
             evalPS d1L * theta (evalPS d2L) * evalPS d3L +
             evalPS d1L * evalPS d2L * theta (evalPS d3L)) := by
      rw [hMstep, theta_mul, theta_mul, theta_mul, theta_ofNat 2]
      ring
    have hθST : 2 * evalPS d1L * evalPS d2L * (S * theta T) =
        (evalPS [-2, 11, -12] + evalPS [2, 1, -36] * S) * T := by
      have h1 : evalPS [-2, 3] * (1 - 4 * X) = evalPS [-2, 11, -12] := by
        simp [evalPS, map_ofNat]; ring
      linear_combination S * hθT + evalPS [-2, 3] * T * hS2 + T * h1
    have hcoeff : theta (2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ k) * evalPS MstepL =
        (2 * (C (k : ℚ) * theta (evalPS d1L) * evalPS d2L * evalPS d3L +
              C ((k + 1 : ℕ) : ℚ) * evalPS d1L * theta (evalPS d2L) * evalPS d3L +
              C ((k + 1 : ℕ) : ℚ) * evalPS d1L * evalPS d2L * theta (evalPS d3L))) *
          (2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ k) := by
      rw [theta_mul, theta_mul, theta_mul, theta_ofNat 2, theta_pow]
      cases k with
      | zero =>
        simp only [pow_zero, mul_one, Nat.cast_zero, map_zero, zero_mul, zero_add,
          Nat.cast_one, map_one]
        rw [hMstep]
        ring
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hpow : evalPS MstepL ^ (m + 1) = evalPS MstepL ^ m * evalPS MstepL := by ring
        rw [hpow, hθMstep, hMstep]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
    have hd' := congrArg theta ih
    conv_lhs at hd' => rw [theta_mul]
    conv_rhs at hd' => rw [theta_mul, theta_add, theta_mul]
    have hmul : 2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ (k + 1) * theta (theta^[k] U2) =
        evalPS MstepL * ((evalPS (u2L k).1 + evalPS (u2L k).2 * S) * theta T +
          T * (theta (evalPS (u2L k).1) +
            (evalPS (u2L k).2 * theta S + S * theta (evalPS (u2L k).2)))) -
        (2 * (C (k : ℚ) * theta (evalPS d1L) * evalPS d2L * evalPS d3L +
              C ((k + 1 : ℕ) : ℚ) * evalPS d1L * theta (evalPS d2L) * evalPS d3L +
              C ((k + 1 : ℕ) : ℚ) * evalPS d1L * evalPS d2L * theta (evalPS d3L))) *
          ((evalPS (u2L k).1 + evalPS (u2L k).2 * S) * T) := by
      linear_combination evalPS MstepL * hd' - theta^[k] U2 * hcoeff -
        (2 * (C (k : ℚ) * theta (evalPS d1L) * evalPS d2L * evalPS d3L +
              C ((k + 1 : ℕ) : ℚ) * evalPS d1L * theta (evalPS d2L) * evalPS d3L +
              C ((k + 1 : ℕ) : ℚ) * evalPS d1L * evalPS d2L * theta (evalPS d3L))) * ih
    rw [Function.iterate_succ_apply', hmul]
    simp only [u2L, evalPS_pnorm, evalPS_padd, evalPS_psub, evalPS_pmul, evalPS_pscale,
      evalPS_ptheta, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one, map_ofNat]
    have h04 : evalPS [0, -4] = -4 * X := by simp [evalPS, map_ofNat]; ring
    rw [h04]
    push_cast
    linear_combination
      evalPS d3L * evalPS (u2L k).1 * hθT +
      evalPS d3L * evalPS (u2L k).2 * hθST +
      2 * evalPS d2L * evalPS d3L * evalPS (u2L k).2 * T * hθS +
      ((evalPS (u2L k).1 + evalPS (u2L k).2 * S) * theta T +
        T * evalPS (u2L k).2 * theta S) * hMstep

lemma mathar_part {S T V A : PowerSeries ℚ}
    (hS2 : S ^ 2 = 1 - 4 * X)
    (hT2 : T ^ 2 = 12 * X + 2 * S + 2)
    (hV : 4 * V = 5 + S - T) (hA : A * V = -X * derivative ℚ V) :
    (∀ n : ℕ, 8 ≤ n → residual A n = 0) ∧ residual A 7 = 1138854670092 := by
  have hd1_ne : evalPS d1L ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [evalPS_d1L, map_ofNat] at this
  have hd2_ne : evalPS d2L ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [evalPS_d2L, map_ofNat] at this
  have hd3_ne : evalPS d3L ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [evalPS_d3L, map_ofNat] at this
  have hX_ne : (X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
  -- Step 1: theta S and theta T
  have hθS : evalPS d1L * theta S = -2 * X * S := by
    have h1 := congrArg theta hS2
    rw [theta_pow, theta_sub, theta_one, theta_mul, theta_ofNat 4, theta_X] at h1
    simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one, zero_sub] at h1
    have h2 : 2 * (evalPS d1L * theta S) = 2 * (-2 * X * S) := by
      rw [evalPS_d1L]
      linear_combination S * h1 - 2 * theta S * hS2
    exact mul_left_cancel₀ (ofNat_ne_zero_ps 2) h2
  have hθT : 2 * evalPS d1L * evalPS d2L * theta T =
      (evalPS [2, 1, -36] + evalPS [-2, 3] * S) * T := by
    have h1 := congrArg theta hT2
    rw [theta_pow, theta_add, theta_add, theta_mul, theta_mul, theta_X,
        theta_ofNat 12, theta_ofNat 2] at h1
    simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one, add_zero] at h1
    have hdT : evalPS d1L * T * theta T = 2 * X * (3 * evalPS d1L - S) := by
      have h2 : 2 * (evalPS d1L * T * theta T) = 2 * (2 * X * (3 * evalPS d1L - S)) := by
        linear_combination evalPS d1L * h1 + 2 * hθS
      exact mul_left_cancel₀ (ofNat_ne_zero_ps 2) h2
    have hnormT : T ^ 2 * (12 * X + 2 - 2 * S) = 16 * X * evalPS d2L := by
      rw [evalPS_d2L]
      linear_combination (12 * X + 2 - 2 * S) * hT2 - 4 * hS2
    have hmul : 16 * X * evalPS d1L * evalPS d2L * theta T =
        2 * X * (3 * evalPS d1L - S) * (12 * X + 2 - 2 * S) * T := by
      linear_combination T * (12 * X + 2 - 2 * S) * hdT - evalPS d1L * theta T * hnormT
    have hpoly : (3 * evalPS d1L - S) * (12 * X + 2 - 2 * S) =
        4 * (evalPS [2, 1, -36] + evalPS [-2, 3] * S) := by
      have hp1 : evalPS [2, 1, -36] = 2 + X - 36 * X ^ 2 := by simp [evalPS, map_ofNat]; ring
      have hp2 : evalPS [-2, 3] = -2 + 3 * X := by simp [evalPS, map_ofNat]; ring
      rw [hp1, hp2, evalPS_d1L]
      linear_combination 2 * hS2
    have h8X : (8 * X : PowerSeries ℚ) ≠ 0 := mul_ne_zero (ofNat_ne_zero_ps 8) hX_ne
    apply mul_left_cancel₀ h8X
    linear_combination hmul + 2 * X * T * hpoly
  -- Step 2: Explicit formula for A in basis {1, S, T, S * T}
  have hAV : 4 * A * V = theta T - theta S := by
    have h1 := congrArg theta hV
    rw [theta_mul, theta_ofNat 4, theta_sub, theta_add, theta_ofNat 5] at h1
    simp only [mul_zero, add_zero, zero_add] at h1
    have hA' : A * V = -theta V := by simpa [theta] using hA
    linear_combination 4 * hA' - h1
  have hnormV : 4 * V * (5 + S + T) * (3 - 2 * X - S) = 32 * evalPS d3L := by
    have hstep1 : 4 * V * (5 + S + T) = 8 * (3 - 2 * X + S) := by
      linear_combination (5 + S + T) * hV - hT2 + hS2
    rw [hstep1, evalPS_d3L]
    linear_combination -8 * hS2
  have hA_basis : 2 * evalPS d1L * evalPS d2L * evalPS d3L * A =
      evalPS (u0L 0) * evalPS d1L * evalPS d2L +
      evalPS (u1L 0) * evalPS d2L * S +
      (evalPS (u2L 0).1 + evalPS (u2L 0).2 * S) * evalPS d1L * T := by
    apply mul_left_cancel₀ (ofNat_ne_zero_ps 32)
    have hlhs : 32 * (2 * evalPS d1L * evalPS d2L * evalPS d3L * A) =
        (2 * evalPS d1L * evalPS d2L * theta T - 2 * evalPS d2L * (evalPS d1L * theta S)) *
          (5 + S + T) * (3 - 2 * X - S) := by
      linear_combination
        -2 * evalPS d1L * evalPS d2L * A * hnormV +
        2 * evalPS d1L * evalPS d2L * (5 + S + T) * (3 - 2 * X - S) * hAV
    rw [hlhs, hθT, hθS]
    have hp1 : evalPS [2, 1, -36] = 2 + X - 36 * X ^ 2 := by simp [evalPS, map_ofNat]; ring
    have hp2 : evalPS [-2, 3] = -2 + 3 * X := by simp [evalPS, map_ofNat]; ring
    have hu0 : evalPS (u0L 0) = X - X ^ 2 := by simp [u0L, evalPS]; ring
    have hu1 : evalPS (u1L 0) = X + X ^ 2 := by simp [u1L, evalPS]; ring
    have hu2a : evalPS (u2L 0).1 = 1 + 3 * X - 3 * X ^ 2 := by simp [u2L, evalPS, map_ofNat]; ring
    have hu2b : evalPS (u2L 0).2 = -1 - X := by simp [u2L, evalPS]; ring
    rw [hp1, hp2, hu0, hu1, hu2a, hu2b, evalPS_d1L, evalPS_d2L]
    have hstep1 : (((2 + X - 36 * X ^ 2) + (-2 + 3 * X) * S) * T -
        2 * (4 + 9 * X) * (-2 * X * S)) * (5 + S + T) =
        ((64 * X - 112 * X ^ 2 - 576 * X ^ 3) + (64 * X + 144 * X ^ 2) * S) +
        ((8 + 16 * X - 192 * X ^ 2) + (-8 + 32 * X) * S) * T := by
      linear_combination ((2 + X - 36 * X ^ 2) + (-2 + 3 * X) * S) * hT2 +
        (-4 + 22 * X + 36 * X ^ 2 + (-2 + 3 * X) * T) * hS2
    rw [hstep1]
    linear_combination (-64 * X - 144 * X ^ 2 + (8 - 32 * X) * T) * hS2
  -- Step 3: Split A = U0 + U1 + U2
  have hu0_unit : IsUnit (2 * evalPS d3L) :=
    isUnit_of_constantCoeff_ne_zero (by simp [evalPS_d3L, map_ofNat])
  have hu1_unit : IsUnit (2 * evalPS d13L) :=
    isUnit_of_constantCoeff_ne_zero (by simp [d13L, evalPS_pmul, evalPS_d1L, evalPS_d3L, map_ofNat])
  have hu2_unit : IsUnit (2 * evalPS d2L * evalPS d3L) :=
    isUnit_of_constantCoeff_ne_zero (by simp [evalPS_d2L, evalPS_d3L, map_ofNat])
  obtain ⟨inv0, hinv0⟩ := hu0_unit.exists_right_inv
  obtain ⟨inv1, hinv1⟩ := hu1_unit.exists_right_inv
  obtain ⟨inv2, hinv2⟩ := hu2_unit.exists_right_inv
  let U0 : PowerSeries ℚ := inv0 * evalPS (u0L 0)
  let U1 : PowerSeries ℚ := inv1 * (evalPS (u1L 0) * S)
  let U2 : PowerSeries ℚ := inv2 * ((evalPS (u2L 0).1 + evalPS (u2L 0).2 * S) * T)
  have hU0 : 2 * evalPS d3L * U0 = evalPS (u0L 0) := by
    dsimp only [U0]; rw [← mul_assoc, hinv0, one_mul]
  have hU1 : 2 * evalPS d13L * U1 = evalPS (u1L 0) * S := by
    dsimp only [U1]; rw [← mul_assoc, hinv1, one_mul]
  have hU2 : 2 * evalPS d2L * evalPS d3L * U2 =
      (evalPS (u2L 0).1 + evalPS (u2L 0).2 * S) * T := by
    dsimp only [U2]; rw [← mul_assoc, hinv2, one_mul]
  have hA_split : A = U0 + U1 + U2 := by
    have hD_ne : 2 * evalPS d1L * evalPS d2L * evalPS d3L ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (ofNat_ne_zero_ps 2) hd1_ne) hd2_ne) hd3_ne
    apply mul_left_cancel₀ hD_ne
    have hd13 : evalPS d13L = evalPS d1L * evalPS d3L := evalPS_pmul d1L d3L
    linear_combination hA_basis - evalPS d1L * evalPS d2L * hU0 -
      evalPS d2L * hU1 - evalPS d1L * hU2 + 2 * evalPS d2L * U1 * hd13
  -- Step 4: Evaluate matharOp on U0, U1, U2 using our kernel-verified List ℤ identities
  have hOp0 : matharOp U0 = evalPS RpolyL := by
    have hD_ne : 2 * evalPS d3L ^ 5 ≠ 0 :=
      mul_ne_zero (ofNat_ne_zero_ps 2) (pow_ne_zero 5 hd3_ne)
    apply mul_left_cancel₀ hD_ne
    rw [matharOp, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range 5,
        2 * evalPS d3L ^ 5 * (evalPS (QL k) * theta^[k] U0) =
          evalPS (pmul (QL k) (pmul (ppow d3L (4 - k)) (u0L k))) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      have hspec := u0_spec U0 hU0 k
      have hexp : (4 - k) + (k + 1) = 5 := by omega
      simp only [evalPS_pmul, evalPS_ppow]
      rw [← hspec]
      calc 2 * evalPS d3L ^ 5 * (evalPS (QL k) * theta^[k] U0)
          = evalPS (QL k) * (evalPS d3L ^ ((4 - k) + (k + 1)) * (2 * theta^[k] U0)) := by
              rw [hexp]; ring
        _ = evalPS (QL k) * (evalPS d3L ^ (4 - k) * (2 * evalPS d3L ^ (k + 1) * theta^[k] U0)) := by
              rw [pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← evalPS_sumList, ← evalPS_pnorm, id_u0L, evalPS_pnorm]
    simp only [evalPS_pscale, evalPS_pmul, evalPS_ppow, Int.cast_ofNat, map_ofNat]
    ring
  have hOp1 : matharOp U1 = 0 := by
    have hd13_ne : evalPS d13L ≠ 0 := by
      dsimp only [d13L]; rw [evalPS_pmul]; exact mul_ne_zero hd1_ne hd3_ne
    have hD_ne : 2 * evalPS d13L ^ 5 ≠ 0 :=
      mul_ne_zero (ofNat_ne_zero_ps 2) (pow_ne_zero 5 hd13_ne)
    apply mul_left_cancel₀ hD_ne
    rw [mul_zero, matharOp, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range 5,
        2 * evalPS d13L ^ 5 * (evalPS (QL k) * theta^[k] U1) =
          evalPS (pmul (QL k) (pmul (ppow d13L (4 - k)) (u1L k))) * S := by
      intro k hk
      simp only [Finset.mem_range] at hk
      have hspec := u1_spec hθS hU1 k
      have hexp : (4 - k) + (k + 1) = 5 := by omega
      simp only [evalPS_pmul, evalPS_ppow]
      calc 2 * evalPS d13L ^ 5 * (evalPS (QL k) * theta^[k] U1)
          = evalPS (QL k) * (evalPS d13L ^ ((4 - k) + (k + 1)) * (2 * theta^[k] U1)) := by
              rw [hexp]; ring
        _ = evalPS (QL k) * (evalPS d13L ^ (4 - k) * (2 * evalPS d13L ^ (k + 1) * theta^[k] U1)) := by
              rw [pow_add]; ring
        _ = evalPS (QL k) * (evalPS d13L ^ (4 - k) * (evalPS (u1L k) * S)) := by rw [hspec]
        _ = evalPS (QL k) * (evalPS d13L ^ (4 - k) * evalPS (u1L k)) * S := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← evalPS_sumList, ← evalPS_pnorm,
        id_u1L, evalPS, zero_mul]
  have hOp2 : matharOp U2 = 0 := by
    have hMstep_ne : evalPS MstepL ≠ 0 := by
      simp only [MstepL, evalPS_pscale, evalPS_pmul, Int.cast_ofNat, map_ofNat]
      exact mul_ne_zero (ofNat_ne_zero_ps 2) (mul_ne_zero hd1_ne (mul_ne_zero hd2_ne hd3_ne))
    have hD_ne : 2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (ofNat_ne_zero_ps 2) hd2_ne) hd3_ne)
        (pow_ne_zero 4 hMstep_ne)
    apply mul_left_cancel₀ hD_ne
    rw [mul_zero, matharOp, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range 5,
        2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ 4 * (evalPS (QL k) * theta^[k] U2) =
          (evalPS (pmul (QL k) (pmul (ppow MstepL (4 - k)) (u2L k).1)) +
           evalPS (pmul (QL k) (pmul (ppow MstepL (4 - k)) (u2L k).2)) * S) * T := by
      intro k hk
      simp only [Finset.mem_range] at hk
      have hspec := u2_spec hS2 hθS hθT hU2 k
      have hexp : (4 - k) + k = 4 := by omega
      simp only [evalPS_pmul, evalPS_ppow]
      calc 2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ 4 * (evalPS (QL k) * theta^[k] U2)
          = evalPS (QL k) * (evalPS MstepL ^ ((4 - k) + k) *
              (2 * evalPS d2L * evalPS d3L * theta^[k] U2)) := by
                rw [hexp]; ring
        _ = evalPS (QL k) * (evalPS MstepL ^ (4 - k) *
              (2 * evalPS d2L * evalPS d3L * evalPS MstepL ^ k * theta^[k] U2)) := by
                rw [pow_add]; ring
        _ = evalPS (QL k) * (evalPS MstepL ^ (4 - k) *
              ((evalPS (u2L k).1 + evalPS (u2L k).2 * S) * T)) := by rw [hspec]
        _ = (evalPS (QL k) * (evalPS MstepL ^ (4 - k) * evalPS (u2L k).1) +
             evalPS (QL k) * (evalPS MstepL ^ (4 - k) * evalPS (u2L k).2) * S) * T := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← evalPS_sumList, ← evalPS_sumList,
        ← evalPS_pnorm (sumList 5 _), ← evalPS_pnorm (sumList 5 _),
        id_u2aL, id_u2bL]
    simp [evalPS]
  have hOpA : matharOp A = evalPS RpolyL := by
    rw [hA_split, matharOp_add, matharOp_add, hOp0, hOp1, hOp2, add_zero, add_zero]
  constructor
  · intro n hn
    rw [← coeff_matharOp A n (by omega), hOpA, coeff_evalPS]
    have hlen : RpolyL.length ≤ n := by simp [RpolyL]; omega
    rw [List.getD_eq_default _ _ hlen]
    simp
  · rw [← coeff_matharOp A 7 (le_refl 7), hOpA, coeff_evalPS]
    norm_num [RpolyL]

/-! ## Part 3: Kurkov's binomial formula via formal Lagrange inversion -/

lemma X_pow_split (B : PowerSeries ℚ) (n : ℕ) :
    ∃ R : PowerSeries ℚ, B = (∑ m ∈ Finset.range n, C (coeff m B) * X ^ m) + X ^ n * R := by
  have hdvd : X ^ n ∣ B - ∑ m ∈ Finset.range n, C (coeff m B) * X ^ m := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum]
    have hterm : ∀ j ∈ Finset.range n, coeff m (C (coeff j B) * X ^ j) =
        if j = m then coeff m B else 0 := by
      intro j _
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs with h1 h2 h2
      · subst h1; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range n) m,
        if_pos (Finset.mem_range.mpr hm), sub_self]
  obtain ⟨R, hR⟩ := hdvd
  exact ⟨R, by linear_combination hR⟩

lemma constantCoeff_subst_of_zero {G F : PowerSeries ℚ} (hG0 : constantCoeff G = 0) :
    constantCoeff (PowerSeries.subst G F) = constantCoeff F := by
  have hG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  obtain ⟨R, hR⟩ := X_pow_split F 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one] at hR
  conv_lhs => rw [hR]
  rw [PowerSeries.subst_add hG, subst_C', PowerSeries.subst_mul hG,
      PowerSeries.subst_X hG, map_add, map_mul, constantCoeff_C, hG0, zero_mul, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeff_deriv_mul_pow_eq_zero {G Φ : PowerSeries ℚ} (hGΦ : G * Φ = X)
    {k : ℕ} (hk : 0 < k) :
    coeff k (derivative ℚ G * Φ ^ (k + 1)) = 0 := by
  have hderiv : derivative ℚ G * Φ + G * derivative ℚ Φ = 1 := by
    have h := congrArg (derivative ℚ) hGΦ
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  have hpow2 : Φ ^ k = Φ * Φ ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ']
  have hrel : C (k : ℚ) * (derivative ℚ G * Φ ^ (k + 1)) =
      C (k : ℚ) * Φ ^ k - theta (Φ ^ k) := by
    rw [theta_pow, theta]
    linear_combination C (k : ℚ) * Φ ^ k * hderiv -
      C (k : ℚ) * Φ ^ (k - 1) * derivative ℚ Φ * hGΦ -
      C (k : ℚ) * G * derivative ℚ Φ * hpow2
  have hc := congrArg (coeff k) hrel
  rw [coeff_C_mul, map_sub, coeff_C_mul, coeff_theta, sub_self] at hc
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hc).resolve_left hk_ne

lemma coeff_zero_deriv_mul {G Φ : PowerSeries ℚ} (hGΦ : G * Φ = X)
    (hG0 : constantCoeff G = 0) :
    coeff 0 (derivative ℚ G * Φ) = 1 := by
  have hderiv : derivative ℚ G * Φ + G * derivative ℚ Φ = 1 := by
    have h := congrArg (derivative ℚ) hGΦ
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  have h0 := congrArg constantCoeff hderiv
  rw [map_add, map_mul, map_mul, map_one, hG0, zero_mul, add_zero] at h0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  exact h0

/-- Formal power series Lagrange inversion lemma in `PowerSeries ℚ`. -/
lemma coeff_subst_mul_deriv_mul_pow {G Φ B : PowerSeries ℚ}
    (hGΦ : G * Φ = X) (hG0 : constantCoeff G = 0) (n : ℕ) :
    coeff n (PowerSeries.subst G B * derivative ℚ G * Φ ^ (n + 1)) = coeff n B := by
  have hG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  obtain ⟨R, hR⟩ := X_pow_split B (n + 1)
  conv_lhs => rw [hR]
  rw [PowerSeries.subst_add hG, subst_sum _ hG, PowerSeries.subst_mul hG,
      PowerSeries.subst_pow hG, PowerSeries.subst_X hG]
  have hrem : G ^ (n + 1) * PowerSeries.subst G R * derivative ℚ G * Φ ^ (n + 1) =
      X ^ (n + 1) * (PowerSeries.subst G R * derivative ℚ G) := by
    calc G ^ (n + 1) * PowerSeries.subst G R * derivative ℚ G * Φ ^ (n + 1)
        = (G * Φ) ^ (n + 1) * (PowerSeries.subst G R * derivative ℚ G) := by
            rw [mul_pow]; ring
      _ = X ^ (n + 1) * (PowerSeries.subst G R * derivative ℚ G) := by rw [hGΦ]
  rw [add_mul, add_mul, hrem, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero,
      Finset.sum_mul, Finset.sum_mul, map_sum]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      coeff n (PowerSeries.subst G (C (coeff m B) * X ^ m) * derivative ℚ G * Φ ^ (n + 1)) =
        if m = n then coeff n B else 0 := by
    intro m hm
    simp only [Finset.mem_range] at hm
    have hmn : m ≤ n := by omega
    rw [PowerSeries.subst_mul hG, subst_C', PowerSeries.subst_pow hG, PowerSeries.subst_X hG]
    have hre : C (coeff m B) * G ^ m * derivative ℚ G * Φ ^ (n + 1) =
        C (coeff m B) * (X ^ m * (derivative ℚ G * Φ ^ ((n - m) + 1))) := by
      have hexp : m + ((n - m) + 1) = n + 1 := by omega
      calc C (coeff m B) * G ^ m * derivative ℚ G * Φ ^ (n + 1)
          = C (coeff m B) * (G ^ m * Φ ^ (m + ((n - m) + 1)) * derivative ℚ G) := by
              rw [hexp]; ring
        _ = C (coeff m B) * ((G * Φ) ^ m * (derivative ℚ G * Φ ^ ((n - m) + 1))) := by
              rw [pow_add, mul_pow]; ring
        _ = C (coeff m B) * (X ^ m * (derivative ℚ G * Φ ^ ((n - m) + 1))) := by rw [hGΦ]
    rw [hre, coeff_C_mul, coeff_X_pow_mul', if_pos hmn]
    split_ifs with hmeq
    · subst hmeq
      simp only [Nat.sub_self, zero_add, pow_one, coeff_zero_deriv_mul hGΦ hG0, mul_one]
    · rw [coeff_deriv_mul_pow_eq_zero hGΦ (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) n,
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_self n))]

/-! ### Negative binomial power series `(1 - X)⁻¹` and `(1 + X)⁻¹` -/

def invOneSubX : PowerSeries ℚ := mk (fun _ => 1)
def invOneAddX : PowerSeries ℚ := mk (fun k => (-1 : ℚ) ^ k)

lemma one_sub_X_mul_invOneSubX : (1 - X : PowerSeries ℚ) * invOneSubX = 1 := by
  ext n
  cases n with
  | zero => simp [invOneSubX, sub_mul]
  | succ n => simp [invOneSubX, sub_mul, coeff_succ_X_mul]

lemma one_add_X_mul_invOneAddX : (1 + X : PowerSeries ℚ) * invOneAddX = 1 := by
  ext n
  cases n with
  | zero => simp [invOneAddX, add_mul]
  | succ n => simp [invOneAddX, add_mul, coeff_succ_X_mul, pow_succ]

lemma coeff_invOneSubX_pow (m : ℕ) :
    invOneSubX ^ (m + 1) = mk (fun k => (Nat.choose (m + k) k : ℚ)) := by
  induction m with
  | zero =>
    ext k; simp [invOneSubX]
  | succ m ih =>
    have h1mX : (1 - X : PowerSeries ℚ) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp at this
    apply mul_left_cancel₀ h1mX
    have hlhs : (1 - X) * invOneSubX ^ (m + 2) = invOneSubX ^ (m + 1) := by
      calc (1 - X) * invOneSubX ^ (m + 2)
          = ((1 - X) * invOneSubX) * invOneSubX ^ (m + 1) := by ring
        _ = invOneSubX ^ (m + 1) := by rw [one_sub_X_mul_invOneSubX, one_mul]
    rw [hlhs, ih]
    ext k
    cases k with
    | zero => simp [sub_mul]
    | succ k =>
      simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_mk]
      have hch := Nat.choose_succ_succ (m + 1 + k) k
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      have h2 : m + (k + 1) = m + 1 + k := by omega
      rw [h1, h2, hch]
      push_cast
      ring

lemma coeff_invOneAddX_pow (m : ℕ) :
    invOneAddX ^ (m + 1) = mk (fun k => (-1 : ℚ) ^ k * (Nat.choose (m + k) k : ℚ)) := by
  induction m with
  | zero =>
    ext k; simp [invOneAddX]
  | succ m ih =>
    have h1pX : (1 + X : PowerSeries ℚ) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp at this
    apply mul_left_cancel₀ h1pX
    have hlhs : (1 + X) * invOneAddX ^ (m + 2) = invOneAddX ^ (m + 1) := by
      calc (1 + X) * invOneAddX ^ (m + 2)
          = ((1 + X) * invOneAddX) * invOneAddX ^ (m + 1) := by ring
        _ = invOneAddX ^ (m + 1) := by rw [one_add_X_mul_invOneAddX, one_mul]
    rw [hlhs, ih]
    ext k
    cases k with
    | zero => simp [add_mul]
    | succ k =>
      simp only [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_mk]
      have hch := Nat.choose_succ_succ (m + 1 + k) k
      have h1 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      have h2 : m + (k + 1) = m + 1 + k := by omega
      rw [h1, h2, hch, pow_succ]
      push_cast
      ring

/-! ### Catalan convolution formula via Lagrange inversion -/

lemma catalan_pow_coeff {S Ctilde : PowerSeries ℚ}
    (hS2 : S ^ 2 = 1 - 4 * X)
    (hCtilde : 2 * X * Ctilde = 1 - S)
    {n : ℕ} (hn : 0 < n) (i : ℕ) :
    coeff i (Ctilde ^ n) = (n : ℚ) * (Nat.choose (n + 2 * i) i : ℚ) / (n + 2 * i : ℕ) := by
  let U : PowerSeries ℚ := X * Ctilde
  let H : PowerSeries ℚ := X * (1 - X)
  have hH0 : constantCoeff H = 0 := by simp [H]
  have hH : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero hH0
  have hHΨ : H * invOneSubX = X := by
    dsimp only [H]
    rw [mul_assoc, one_sub_X_mul_invOneSubX, mul_one]
  have hU_eq : 1 - 2 * U = S := by
    dsimp only [U]; linear_combination -hCtilde
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hsubstU : PowerSeries.subst H U = X := by
    have hsq : (1 - 2 * PowerSeries.subst H U) ^ 2 = (1 - 2 * X) ^ 2 := by
      have h1 : 1 - 2 * PowerSeries.subst H U = PowerSeries.subst H S := by
        conv_rhs => rw [← hU_eq, PowerSeries.subst_sub hH, PowerSeries.subst_mul hH,
          subst_one', subst_ofNat' 2]
      rw [h1, ← PowerSeries.subst_pow hH, hS2, PowerSeries.subst_sub hH,
          PowerSeries.subst_mul hH, PowerSeries.subst_X hH, subst_one', subst_ofNat' 4]
      dsimp only [H]; ring
    have hfac : ((1 - 2 * PowerSeries.subst H U) - (1 - 2 * X)) *
        ((1 - 2 * PowerSeries.subst H U) + (1 - 2 * X)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · have h2 : (2 : PowerSeries ℚ) * PowerSeries.subst H U = 2 * X := by
        linear_combination -h
      exact mul_left_cancel₀ (ofNat_ne_zero_ps 2) h2
    · exfalso
      have hc0 := congrArg constantCoeff h
      rw [map_add, map_sub, map_sub, map_mul, map_mul, map_one, map_zero,
          constantCoeff_subst_of_zero hH0, hU0] at hc0
      simp at hc0
  have hderivH : derivative ℚ H = 1 - 2 * X := by
    dsimp only [H]
    rw [Derivation.leibniz, derivative_X, map_sub, derivative_X, derivative_one_ps,
        smul_eq_mul, smul_eq_mul]
    ring
  have hlag := coeff_subst_mul_deriv_mul_pow hHΨ hH0 (n + i) (B := U ^ n)
  rw [PowerSeries.subst_pow hH, hsubstU, hderivH] at hlag
  have hUn : coeff (n + i) (U ^ n) = coeff i (Ctilde ^ n) := by
    dsimp only [U]
    rw [mul_pow, add_comm n i, coeff_X_pow_mul]
  rw [hUn] at hlag
  rw [← hlag, mul_assoc]
  conv_lhs => arg 1; rw [add_comm n i]
  rw [coeff_X_pow_mul, coeff_invOneSubX_pow (n + i)]
  cases i with
  | zero =>
    have h2X0 : (1 - 2 * X : PowerSeries ℚ) * mk (fun k => (Nat.choose (n + k) k : ℚ)) =
        mk (fun k => (Nat.choose (n + k) k : ℚ)) -
        C (2 : ℚ) * (X * mk (fun k => (Nat.choose (n + k) k : ℚ))) := by
      simp only [map_ofNat]; ring
    simp only [Nat.add_zero, mul_zero]
    rw [h2X0, map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_mk]
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_zero, sub_zero, mul_one]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  | succ i' =>
    have h2X : (1 - 2 * X : PowerSeries ℚ) * mk (fun k => (Nat.choose (n + (i' + 1) + k) k : ℚ)) =
        mk (fun k => (Nat.choose (n + (i' + 1) + k) k : ℚ)) -
        C (2 : ℚ) * (X * mk (fun k => (Nat.choose (n + (i' + 1) + k) k : ℚ))) := by
      simp only [map_ofNat]; ring
    rw [h2X, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk]
    have hch := Nat.add_one_mul_choose_eq (n + 2 * i' + 1) i'
    have hcast : ((n + 2 * (i' + 1) : ℕ) : ℚ) * (Nat.choose (n + (i' + 1) + i') i' : ℚ) =
        ((i' + 1 : ℕ) : ℚ) * (Nat.choose (n + (i' + 1) + (i' + 1)) (i' + 1) : ℚ) := by
      have ha : n + (i' + 1) + i' = n + 2 * i' + 1 := by omega
      have hb : n + (i' + 1) + (i' + 1) = (n + 2 * i' + 1) + 1 := by omega
      have hc : n + 2 * (i' + 1) = (n + 2 * i' + 1) + 1 := by omega
      rw [ha, hb, hc]
      exact_mod_cast (by linarith : ((n + 2 * i' + 1) + 1) * (n + 2 * i' + 1).choose i' =
        (i' + 1) * ((n + 2 * i' + 1) + 1).choose (i' + 1))
    have hden : ((n + 2 * (i' + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hidx : n + (i' + 1) + (i' + 1) = n + 2 * (i' + 1) := by omega
    rw [eq_div_iff hden]
    rw [hidx] at hcast ⊢
    push_cast at hcast ⊢
    linear_combination -2 * hcast

/-! ### Putting Kurkov's formula together -/

lemma coeff_one_mul_of_zero {P Q : PowerSeries ℚ}
    (hP : constantCoeff P = 0) (hQ : constantCoeff Q = 0) :
    coeff 1 (P * Q) = 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a P * coeff b Q) 1]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self]
  have hP0 : coeff 0 P = 0 := by simpa using hP
  have hQ0 : coeff 0 Q = 0 := by simpa using hQ
  simp [hP0, hQ0]

lemma kurkov_part {S T V A : PowerSeries ℚ}
    (hS0 : constantCoeff S = 1) (hS2 : S ^ 2 = 1 - 4 * X)
    (hT0 : constantCoeff T = 2) (hT2 : T ^ 2 = 12 * X + 2 * S + 2)
    (hV : 4 * V = 5 + S - T) (hA : A * V = -X * derivative ℚ V) :
    ∀ n : ℕ, 0 < n → coeff n A = kurkov n := by
  -- Construct Ctilde from S
  have h1mS_dvd : X ^ 1 ∣ (1 - S) := by
    rw [X_pow_dvd_iff]
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    have : constantCoeff (1 - S) = 0 := by rw [map_sub, map_one, hS0, sub_self]
    simpa using this
  obtain ⟨Uraw, hUraw⟩ := h1mS_dvd
  rw [pow_one] at hUraw
  let Ctilde : PowerSeries ℚ := C (1 / 2 : ℚ) * Uraw
  have hCtilde : 2 * X * Ctilde = 1 - S := by
    dsimp only [Ctilde]
    have h2 : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    calc 2 * X * (C (1 / 2 : ℚ) * Uraw)
        = (2 * C (1 / 2 : ℚ)) * (X * Uraw) := by ring
      _ = 1 - S := by rw [h2, one_mul, ← hUraw]
  have hCtilde_eq : Ctilde = 1 + X * Ctilde ^ 2 := by
    have h4X : (4 * X : PowerSeries ℚ) ≠ 0 :=
      mul_ne_zero (ofNat_ne_zero_ps 4) PowerSeries.X_ne_zero
    apply mul_left_cancel₀ h4X
    linear_combination (1 - 2 * X * Ctilde + S) * hCtilde - hS2
  -- Define Z = X / (1 + X), Φ = (1 + X)⁻¹ * Ctilde(Z), G = X * (1 + X) * (1 - X * Φ)
  let Z : PowerSeries ℚ := X * invOneAddX
  have hZ0 : constantCoeff Z = 0 := by simp [Z]
  have hZ : PowerSeries.HasSubst Z := PowerSeries.HasSubst.of_constantCoeff_zero hZ0
  let CtildeZ : PowerSeries ℚ := PowerSeries.subst Z Ctilde
  let Φ : PowerSeries ℚ := invOneAddX * CtildeZ
  have hΦ_eq : (1 + X) * (1 - X * Φ) * Φ = 1 := by
    have h1 := congrArg (PowerSeries.subst Z) hCtilde_eq
    conv_rhs at h1 =>
      rw [PowerSeries.subst_add hZ, PowerSeries.subst_mul hZ, PowerSeries.subst_pow hZ,
          PowerSeries.subst_X hZ, subst_one']
    have h2 : Φ = invOneAddX + X * Φ ^ 2 := by
      dsimp only [Φ, CtildeZ, Z] at h1 ⊢
      linear_combination invOneAddX * h1
    linear_combination (1 + X) * h2 + one_add_X_mul_invOneAddX
  let G : PowerSeries ℚ := X * (1 + X) * (1 - X * Φ)
  have hGΦ : G * Φ = X := by
    dsimp only [G]
    calc X * (1 + X) * (1 - X * Φ) * Φ
        = X * ((1 + X) * (1 - X * Φ) * Φ) := by ring
      _ = X := by rw [hΦ_eq, mul_one]
  have hG0 : constantCoeff G = 0 := by simp [G]
  have hG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  have hG_alg : X ^ 4 + X ^ 3 - G * X ^ 2 - G * X + G ^ 2 = 0 := by
    dsimp only [G]
    linear_combination -X ^ 3 * (1 + X) * hΦ_eq
  -- Set F = 1 - V and show F^4 + F^3 - X F^2 - X F + X^2 = 0
  let F : PowerSeries ℚ := 1 - V
  have hF0 : constantCoeff F = 0 := by
    have h4V0 := congrArg constantCoeff hV
    simp only [map_mul, map_sub, map_add, map_ofNat, hS0, hT0] at h4V0
    have hV0 : constantCoeff V = 1 := by linarith
    simp [F, hV0]
  have hF_alg : F ^ 4 + F ^ 3 - X * F ^ 2 - X * F + X ^ 2 = 0 := by
    have h1 : 4 * V - 5 - S = -T := by linear_combination hV
    have hFV : 4 * V - 5 = -4 * F - 1 := by dsimp only [F]; ring
    have hsq : (-4 * F - 1 - S) ^ 2 = T ^ 2 := by
      rw [← hFV, h1]; ring
    have h2 : 8 * (2 * F ^ 2 + F - 2 * X + F * S) = 0 := by
      linear_combination hsq + hT2 - hS2
    have h3 : 2 * F ^ 2 + F - 2 * X = -F * S := by
      have h2' : 2 * F ^ 2 + F - 2 * X + F * S = 0 :=
        mul_left_cancel₀ (ofNat_ne_zero_ps 8) (h2.trans (mul_zero _).symm)
      linear_combination h2'
    have h4 : 4 * (F ^ 4 + F ^ 3 - X * F ^ 2 - X * F + X ^ 2) = 0 := by
      linear_combination (2 * F ^ 2 + F - 2 * X - F * S) * h3 + F ^ 2 * hS2
    exact mul_left_cancel₀ (ofNat_ne_zero_ps 4) (h4.trans (mul_zero _).symm)
  -- Show subst G F = X
  have hsubstGF : PowerSeries.subst G F = X := by
    set FG := PowerSeries.subst G F
    have hFG_alg : FG ^ 4 + FG ^ 3 - G * FG ^ 2 - G * FG + G ^ 2 = 0 := by
      have h := congrArg (PowerSeries.subst G) hF_alg
      simp only [PowerSeries.subst_add hG, PowerSeries.subst_sub hG, PowerSeries.subst_mul hG,
        PowerSeries.subst_pow hG, PowerSeries.subst_X hG, subst_zero'] at h
      exact h
    let Hfac : PowerSeries ℚ :=
      FG ^ 3 + FG ^ 2 * X + FG * X ^ 2 + X ^ 3 + FG ^ 2 + FG * X + X ^ 2 - G * (FG + X) - G
    have hprod : (FG - X) * Hfac = 0 := by
      dsimp only [Hfac]
      linear_combination hFG_alg - hG_alg
    have hFG0 : constantCoeff FG = 0 := by
      rw [constantCoeff_subst_of_zero hG0, hF0]
    have hX0 : constantCoeff (X : PowerSeries ℚ) = 0 := by simp
    have hG1 : coeff 1 G = 1 := by
      dsimp only [G]
      rw [mul_assoc, coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp
    have hHfac_ne : Hfac ≠ 0 := by
      intro h0
      have hc1 := congrArg (coeff 1) h0
      dsimp only [Hfac] at hc1
      have hFG2_0 : constantCoeff (FG ^ 2) = 0 := by simp [hFG0]
      have hX2_0 : constantCoeff ((X : PowerSeries ℚ) ^ 2) = 0 := by simp
      have hFGX_0 : constantCoeff (FG + X) = 0 := by simp [hFG0]
      have c1 : coeff 1 (FG ^ 3) = 0 := by
        rw [show FG ^ 3 = FG ^ 2 * FG by ring]; exact coeff_one_mul_of_zero hFG2_0 hFG0
      have c2 : coeff 1 (FG ^ 2 * X) = 0 := coeff_one_mul_of_zero hFG2_0 hX0
      have c3 : coeff 1 (FG * X ^ 2) = 0 := coeff_one_mul_of_zero hFG0 hX2_0
      have c4 : coeff 1 ((X : PowerSeries ℚ) ^ 3) = 0 := by
        rw [show (X : PowerSeries ℚ) ^ 3 = X ^ 2 * X by ring]
        exact coeff_one_mul_of_zero hX2_0 hX0
      have c5 : coeff 1 (FG ^ 2) = 0 := by
        rw [sq]; exact coeff_one_mul_of_zero hFG0 hFG0
      have c6 : coeff 1 (FG * X) = 0 := coeff_one_mul_of_zero hFG0 hX0
      have c7 : coeff 1 ((X : PowerSeries ℚ) ^ 2) = 0 := by
        rw [sq]; exact coeff_one_mul_of_zero hX0 hX0
      have c8 : coeff 1 (G * (FG + X)) = 0 := coeff_one_mul_of_zero hG0 hFGX_0
      simp only [map_sub, map_add, c1, c2, c3, c4, c5, c6, c7, c8, hG1, map_zero] at hc1
      norm_num at hc1
    have hsub0 : FG - X = 0 := (mul_eq_zero.mp hprod).resolve_right hHfac_ne
    linear_combination hsub0
  -- Relate A to invOneSubX * Φ^n via Lagrange inversion
  have hAF : A * (1 - F) = X * derivative ℚ F := by
    have hVF : V = 1 - F := by dsimp only [F]; ring
    have hdV : derivative ℚ V = -derivative ℚ F := by
      rw [hVF, map_sub, derivative_one_ps, zero_sub]
    rw [hdV, hVF] at hA
    linear_combination hA
  have hAG : PowerSeries.subst G A * derivative ℚ G * (1 - X) = G := by
    have h1 := congrArg (PowerSeries.subst G) hAF
    rw [PowerSeries.subst_mul hG, PowerSeries.subst_sub hG, subst_one',
        hsubstGF, PowerSeries.subst_mul hG, PowerSeries.subst_X hG] at h1
    have hchain : PowerSeries.subst G (derivative ℚ F) * derivative ℚ G = 1 := by
      rw [← PowerSeries.derivative_subst hG, hsubstGF, derivative_X]
    linear_combination derivative ℚ G * h1 + G * hchain
  -- Now prove coeff n A = kurkov n for all n > 0
  intro n hn
  have hrel : PowerSeries.subst G A * derivative ℚ G * Φ ^ (n + 1) =
      X * (invOneSubX * Φ ^ n) := by
    calc PowerSeries.subst G A * derivative ℚ G * Φ ^ (n + 1)
        = (PowerSeries.subst G A * derivative ℚ G * (1 - X)) * invOneSubX * Φ ^ (n + 1) := by
            have h1 := one_sub_X_mul_invOneSubX
            linear_combination -PowerSeries.subst G A * derivative ℚ G * Φ ^ (n + 1) * h1
      _ = G * invOneSubX * Φ ^ (n + 1) := by rw [hAG]
      _ = (G * Φ) * (invOneSubX * Φ ^ n) := by ring
      _ = X * (invOneSubX * Φ ^ n) := by rw [hGΦ]
  have hA_coeff : coeff n A = coeff (n - 1) (invOneSubX * Φ ^ n) := by
    rw [← coeff_subst_mul_deriv_mul_pow hGΦ hG0 n, hrel]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [coeff_succ_X_mul, Nat.add_sub_cancel]
  rw [hA_coeff]
  -- Expand Φ^n = invOneAddX^n * subst Z (Ctilde^n)
  obtain ⟨R, hR⟩ := X_pow_split (Ctilde ^ n) n
  have hΦn : invOneSubX * Φ ^ n =
      (∑ i ∈ Finset.range n,
        C (coeff i (Ctilde ^ n)) * (X ^ i * (invOneSubX * invOneAddX ^ (n + i)))) +
      X ^ n * (invOneSubX * invOneAddX ^ (2 * n) * PowerSeries.subst Z R) := by
    have h1 : Φ ^ n = invOneAddX ^ n * PowerSeries.subst Z (Ctilde ^ n) := by
      dsimp only [Φ, CtildeZ]
      rw [mul_pow, PowerSeries.subst_pow hZ]
    rw [h1]
    conv_lhs => rw [hR]
    rw [PowerSeries.subst_add hZ, subst_sum _ hZ, PowerSeries.subst_mul hZ,
        PowerSeries.subst_pow hZ, PowerSeries.subst_X hZ, mul_add, mul_add, Finset.mul_sum,
        Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [PowerSeries.subst_mul hZ, subst_C', PowerSeries.subst_pow hZ, PowerSeries.subst_X hZ]
      dsimp only [Z]
      rw [mul_pow, pow_add]
      ring
    · dsimp only [Z]
      rw [mul_pow, show 2 * n = n + n by omega, pow_add]
      ring
  rw [hΦn, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero, map_sum]
  rw [kurkov]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega : i ≤ n - 1),
      catalan_pow_coeff hS2 hCtilde hn i]
  -- Evaluate coeff (n - 1 - i) (invOneSubX * invOneAddX ^ (n + i))
  have hni_eq : n + i = (n + i - 1) + 1 := by omega
  have hinner : coeff (n - 1 - i) (invOneSubX * invOneAddX ^ (n + i)) =
      (-1 : ℚ) ^ (n + i - 1) *
        (∑ j ∈ Finset.range (2 * n - 1), Polynomial.C ((-1 : ℚ) ^ j) *
          (1 + Polynomial.X : Polynomial ℚ) ^ (2 * n - 2 - j)).coeff (n + i - 1) := by
    rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => coeff a invOneSubX * coeff b (invOneAddX ^ (n + i))) (n - 1 - i)]
    conv_lhs => arg 2; ext k; rw [hni_eq, coeff_invOneAddX_pow (n + i - 1)]
    have hpoly : (∑ j ∈ Finset.range (2 * n - 1), Polynomial.C ((-1 : ℚ) ^ j) *
          (1 + Polynomial.X : Polynomial ℚ) ^ (2 * n - 2 - j)).coeff (n + i - 1) =
        ∑ j ∈ Finset.range (2 * n - 1),
          (-1 : ℚ) ^ j * (Nat.choose (2 * n - 2 - j) (n + i - 1) : ℚ) := by
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j _
      rw [Polynomial.coeff_C_mul, add_comm (1 : Polynomial ℚ) Polynomial.X,
          Polynomial.coeff_X_add_one_pow]
    rw [hpoly, Finset.mul_sum]
    have hrange : n - 1 - i + 1 ≤ 2 * n - 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hrange)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [invOneSubX, coeff_mk, one_mul]
      have hsum_idx : n + i - 1 + (n - 1 - i - j) = 2 * n - 2 - j := by omega
      have hsymm : Nat.choose (2 * n - 2 - j) (n - 1 - i - j) =
          Nat.choose (2 * n - 2 - j) (n + i - 1) := by
        have hle : n + i - 1 ≤ 2 * n - 2 - j := by omega
        have hsub : 2 * n - 2 - j - (n + i - 1) = n - 1 - i - j := by omega
        rw [← hsub, Nat.choose_symm hle]
      have hsign : (-1 : ℚ) ^ (n - 1 - i - j) = (-1 : ℚ) ^ (n + i - 1) * (-1 : ℚ) ^ j := by
        rw [← pow_add]
        have heven : Even ((n + i - 1 + j) - (n - 1 - i - j)) := by
          refine ⟨i + j, by omega⟩
        have hle2 : n - 1 - i - j ≤ n + i - 1 + j := by omega
        calc (-1 : ℚ) ^ (n - 1 - i - j)
            = (-1 : ℚ) ^ (n - 1 - i - j) * (-1 : ℚ) ^ ((n + i - 1 + j) - (n - 1 - i - j)) := by
                rw [heven.neg_one_pow, mul_one]
          _ = (-1 : ℚ) ^ (n + i - 1 + j) := by
                rw [← pow_add, Nat.add_sub_of_le hle2]
      rw [hsum_idx, hsymm, hsign]
      ring
    · intro j hj1 hj2
      simp only [Finset.mem_range] at hj1 hj2
      have hlt : 2 * n - 2 - j < n + i - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [hinner]
  ring

end

end OMA.A239230Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a239230.main := by
  intro S T V A hS0 hS2 hT0 hT2 hV hA
  have ⟨h1, h2⟩ := OMA.A239230Proof.mathar_part hS2 hT2 hV hA
  have h3 := OMA.A239230Proof.kurkov_part hS0 hS2 hT0 hT2 hV hA
  exact ⟨h1, h2, h3⟩
