import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.DivMod
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-
Finite arctangent nonintegrality through 2^230. All new code and exact
witnesses independently written by MattGaiser/d5. Finite Newton-block method:
@mattdorman PR12274 and its 27 Nov 2026 note; signed residue interface:
@mattdorman PR7215. Type-valued serial certificates: @rodolfoquint note107626.
Classical finite Chu-Vandermonde identity: NIST DLMF15.4.24, A.B.Olde Daalhuis.
Mathlib Binomial/Pochhammer: Scott Carnahan and Kim Morrison; Lucas criterion:
Bolton Bailey. The original conjecture is Amdeberhan-Medina-Moll (2008),
DOI10.1016/j.jnt.2007.05.008; Ono arXiv2607.05739 gives context, not an assumed
asymptotic lemma. Previous own finite proof: PR50162. Full credits and scope
belong in the PR body. The unrestricted conjecture remains open.
-/

namespace D5ArctanPhase
open Arxiv.«2607.05739»

def d5serial_canonical_initial : PLift (A 0=1 ∧ B 0=0) := ⟨by
  simp [A,B,gaussProd]
⟩

lemma canonical_initial : A 0=1 ∧ B 0=0 := d5serial_canonical_initial.down

def d5serial_canonical_recurrences : PLift (∀ (n : ℕ),
  A (n+1)=A n-((n:ℤ)+1)*B n ∧ B (n+1)=((n:ℤ)+1)*A n+B n) := ⟨by
  intro n
  have hg : gaussProd (n+1)=gaussProd n*(⟨1,((n+1:ℕ):ℤ)⟩:GaussianInt) :=
    Finset.prod_Icc_succ_top (by omega : 1≤ n+1) _
  constructor <;> simp [A,B,hg,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
⟩

lemma canonical_recurrences : ∀ (n : ℕ),
  A (n+1)=A n-((n:ℤ)+1)*B n ∧ B (n+1)=((n:ℤ)+1)*A n+B n := d5serial_canonical_recurrences.down

end D5ArctanPhase


/- Component Computation -/

/- Computable fixed-point Newton certificate verifier. Research draft: its
arithmetic checks alone are not a proof of arctangent nonintegrality. -/
namespace D5NewtonData

abbrev State := ℕ × ℤ × ℤ × ℕ

def scale : ℤ := 2 ^ 320

def quotientBits (n : ℕ) : ℕ :=
  if n ≤ 2^18 then 32 else
  if n ≤ 2^34 then 64 else
  if n ≤ 2^65 then 100 else
  if n ≤ 2^128 then 160 else
  if n ≤ 2^144 then 200 else 256

def errorRaw (b : ℕ) : ℤ := 2048 + (b : ℤ) * 2^32

def safe (st : State) (L : ℕ) : Bool :=
  let n := st.1
  let c : ℤ := ((min st.2.1.natAbs st.2.2.1.natAbs : ℕ) : ℤ)
  let d : ℤ := ((n + 2 - L : ℕ) : ℤ)
  let Q : ℤ := 2 ^ quotientBits n
  decide ((c - 2 * errorRaw st.2.2.2) * d * Q >
    2 * scale * ((L - 1 : ℕ) : ℤ) * Q + 2 * scale * d)

def termLoop (N L : ℕ) : ℕ → ℕ → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ)
  | 0, _, _, total => total
  | fuel + 1, j, t, total =>
    let d : ℤ := (((j + 1) * (N + 1 + j) : ℕ) : ℤ)
    let a : ℤ := -((L - j : ℕ) : ℤ)
    let tx := (a * ((j : ℤ) * t.1 - t.2)) / d
    let ty := (a * (t.1 + (j : ℤ) * t.2)) / d
    termLoop N L fuel (j + 1) (tx, ty) (total.1 + tx, total.2 + ty)

def termSum (N L R : ℕ) : ℤ × ℤ :=
  if R = 0 then (0, 0) else termLoop N L (R - 1) 0 (scale, 0) (scale, 0)

def next (st : State) (p : ℕ × ℕ × ℕ) : State :=
  let t := termSum st.1 p.1 p.2.2
  let x := (st.2.1 * t.1 - st.2.2.1 * t.2) / scale
  let y := (st.2.1 * t.2 + st.2.2.1 * t.1) / scale
  (st.1 + p.1, x, y, st.2.2.2 + 1)

end D5NewtonData


/- Component Identity -/

/- Finite Newton expansion for a normalized Gaussian product block.
The block method credits @mattdorman PR12274 and the root brief's
2026-11-27T16:07 note. The proof below is independently written from
Mathlib's already proved Pochhammer Chu-Vandermonde identity. -/
noncomputable section
namespace D5Newton
open Polynomial Finset
variable {K : Type*} [CommRing K]

def asc (x : K) (n : ℕ) : K := (ascPochhammer K n).eval x

lemma desc_smeval_eval (x : K) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer K n).eval x := by
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval,
    _root_.descPochhammer_eval_eq_ascPochhammer]

lemma desc_neg (x : K) (n : ℕ) :
    (descPochhammer K n).eval (-x) = (-1 : K)^n * asc x n := by
  have he : asc x n = (-1 : K)^n * (descPochhammer K n).eval (-x) := by
    simpa only [asc, neg_neg] using
      _root_.ascPochhammer_eval_neg_eq_descPochhammer (R:=K) (-x) n
  have hn : (-1 : K)^n * (-1 : K)^n = 1 := by
    rw [← mul_pow]
    simp
  have hh := congrArg (fun y : K => (-1 : K)^n*y) he
  rw [← mul_assoc, hn, one_mul] at hh
  exact hh.symm

theorem newton_numerator (c z : K) (L : ℕ) :
    asc (c-z) L = ∑ j ∈ range (L+1),
      (-1 : K)^j * (L.choose j : K) * asc z j * asc (c+(j:K)) (L-j) := by
  have h := Ring.descPochhammer_smeval_add (r:=-z) (s:=c+(L:K)-1) L
    (Commute.all _ _)
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval] at h
  have harg : -z+(c+(L:K)-1)-(L:K)+1=c-z := by ring
  rw [harg, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  change asc (c-z) L = _ at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [desc_smeval_eval, desc_neg,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  have he : c+(L:K)-1-((L-j:ℕ):K)+1=c+(j:K) := by
    rw [Nat.cast_sub hjL]
    ring
  rw [he]
  change (L.choose j : K) * (((-1 : K)^j * asc z j) * asc (c+(j:K)) (L-j)) = _
  ring

end D5Newton


/- Component Normalized -/

noncomputable section
namespace D5Newton
open Polynomial Finset
variable {K : Type*} [Field K] [CharZero K]

lemma asc_nat (N j : ℕ) : asc (N : K) j = (N.ascFactorial j : K) := by
  exact _root_.ascPochhammer_nat_eq_natCast_ascFactorial K N j

lemma asc_nat_ne_zero (N j : ℕ) : asc ((N+1 : ℕ) : K) j ≠ 0 := by
  rw [asc_nat]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.ascFactorial_pos N j))

lemma asc_add (c : K) (j k : ℕ) :
    asc c (j+k) = asc c j * asc (c+(j:K)) k := by
  have h := congrArg (fun p : Polynomial K => p.eval c)
    (_root_.ascPochhammer_mul (S:=K) j k)
  simpa only [asc, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast] using h.symm

theorem newton_normalized (N L : ℕ) (z : K) :
    asc (((N+1 : ℕ) : K)-z) L / asc ((N+1 : ℕ) : K) L =
      ∑ j ∈ range (L+1),
        (-1 : K)^j * (L.choose j : K) * asc z j / asc ((N+1 : ℕ) : K) j := by
  rw [newton_numerator, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : L=j+(L-j) := by omega
  have hsplit := asc_add ((N+1 : ℕ) : K) j (L-j)
  rw [← he] at hsplit
  have hn := asc_nat_ne_zero (K:=K) N L
  rw [hsplit] at hn
  obtain ⟨hp,ht⟩ := mul_ne_zero_iff.mp hn
  rw [hsplit]
  field_simp [hp,ht] <;> ring

end D5Newton


/- Component Bounds -/

/- Finite coefficient bounds for the Newton block. This file is a draft until
its exact Lean check passes. There is no numerical or infinite-series oracle. -/
noncomputable section
namespace D5Newton
open Finset Polynomial

lemma asc_succ {K : Type*} [CommRing K] (x : K) (j : ℕ) :
    asc x (j+1)=asc x j*(x+(j:K)) := by
  exact _root_.ascPochhammer_succ_eval j x

theorem norm_asc_le_factorial (z : ℂ) (hz : ‖z‖≤1) (j : ℕ) :
    ‖asc z j‖≤(j.factorial : ℝ) := by
  induction j with
  | zero => simp [asc]
  | succ j ih =>
    have hadd : ‖z+(j:ℂ)‖≤1+(j:ℝ) := by
      calc
        _ ≤ ‖z‖+‖(j:ℂ)‖ := norm_add_le _ _
        _ = ‖z‖+(j:ℝ) := by simp
        _ ≤ _ := by linarith [hz]
    calc
      ‖asc z (j+1)‖=‖asc z j‖*‖z+(j:ℂ)‖ := by rw [asc_succ,norm_mul]
      _ ≤ (j.factorial:ℝ)*(1+(j:ℝ)) :=
        mul_le_mul ih hadd (norm_nonneg _) (Nat.cast_nonneg _)
      _ = ((j+1).factorial:ℝ) := by simp [Nat.factorial_succ]; ring

lemma choose_factorial_le_pow (L j : ℕ) : L.choose j*j.factorial≤ L^j := by
  rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
  exact L.descFactorial_le_pow j

lemma pow_le_asc_factorial (N j : ℕ) :
    (N+1)^j≤(N+1).ascFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Nat.ascFactorial_succ]
    simpa only [Nat.mul_comm] using
      Nat.mul_le_mul ih (show N+1≤ N+1+j by omega)

def newtonTerm (N L j : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^j*(L.choose j : ℂ)*asc z j/((N+1).ascFactorial j : ℂ)

theorem norm_newtonTerm_le (N L j : ℕ) (z : ℂ) (hz : ‖z‖≤1) :
    ‖newtonTerm N L j z‖≤((L:ℝ)/((N+1:ℕ):ℝ))^j := by
  have hd : 0<((N+1).ascFactorial j : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos N j
  have hp : 0<((N+1:ℕ):ℝ)^j := by positivity
  have hn : (L.choose j:ℝ)*(j.factorial:ℝ)≤(L:ℝ)^j := by
    exact_mod_cast choose_factorial_le_pow L j
  have ha : ((N+1:ℕ):ℝ)^j≤((N+1).ascFactorial j:ℝ) := by
    exact_mod_cast pow_le_asc_factorial N j
  calc
    ‖newtonTerm N L j z‖ =
        ((L.choose j:ℝ)*‖asc z j‖)/((N+1).ascFactorial j:ℝ) := by
      simp [newtonTerm,norm_mul,norm_div]
    _ ≤ ((L.choose j:ℝ)*(j.factorial:ℝ))/((N+1).ascFactorial j:ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_asc_le_factorial z hz j) (Nat.cast_nonneg _)) hd.le
    _ ≤ (L:ℝ)^j/((N+1).ascFactorial j:ℝ) :=
      div_le_div_of_nonneg_right hn hd.le
    _ ≤ (L:ℝ)^j/((N+1:ℕ):ℝ)^j :=
      div_le_div_of_nonneg_left (by positivity) hp ha
    _ = ((L:ℝ)/((N+1:ℕ):ℝ))^j := (div_pow _ _ _).symm

end D5Newton


/- Component FiniteGeometric -/

/- Finite geometric estimates for the Newton truncation. No infinite series
or analytic continuation is used. This is research until checked. -/
namespace D5Newton
open Finset

lemma finite_geometric_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    (∑ j ∈ range M, q ^ j) ≤ 1 / (1 - q) := by
  apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq _)

theorem norm_shifted_sum_le {E : Type*} [SeminormedAddCommGroup E]
    (f : ℕ → E) (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (R M : ℕ)
    (hf : ∀ j ∈ range M, ‖f (R + j)‖ ≤ q ^ (R + j)) :
    ‖∑ j ∈ range M, f (R + j)‖ ≤ q ^ R / (1 - q) := by
  calc
    _ ≤ ∑ j ∈ range M, ‖f (R + j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range M, q ^ (R + j) := sum_le_sum hf
    _ = q ^ R * (∑ j ∈ range M, q ^ j) := by
      simp_rw [pow_add]
      rw [mul_sum]
    _ ≤ q ^ R * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left (finite_geometric_le q hq hq1 M) (pow_nonneg hq R)
    _ = q ^ R / (1 - q) := by rw [mul_one_div]

end D5Newton


/- Component Block -/

/- Finite product form of the normalized Chu–Vandermonde identity.
The source remains a draft until its exact check passes. -/
noncomputable section
namespace D5Newton
open Finset
variable {K : Type*} [Field K] [CharZero K]

def block (N L : ℕ) (z : K) : K :=
  ∏ k ∈ range L, (1 - z / ((N + 1 + k : ℕ) : K))

theorem block_eq_asc_ratio (N L : ℕ) (z : K) :
    block N L z =
      asc (((N + 1 : ℕ) : K) - z) L / asc ((N + 1 : ℕ) : K) L := by
  induction L with
  | zero => simp [block, asc]
  | succ L ih =>
    have hd := asc_nat_ne_zero (K := K) N L
    have hk : ((N + 1 + L : ℕ) : K) ≠ 0 := by
      exact_mod_cast (show N + 1 + L ≠ 0 by omega)
    rw [block, prod_range_succ]
    change block N L z * (1 - z / ((N + 1 + L : ℕ) : K)) = _
    rw [ih]
    simp only [asc, _root_.ascPochhammer_succ_eval]
    push_cast at hk ⊢
    field_simp [hd, hk] <;> ring

theorem block_eq_newton_sum (N L : ℕ) (z : K) :
    block N L z =
      ∑ j ∈ range (L + 1),
        (-1 : K) ^ j * (L.choose j : K) * asc z j /
          asc ((N + 1 : ℕ) : K) j := by
  rw [block_eq_asc_ratio]
  exact newton_normalized N L z

end D5Newton


/- Component RelativeError -/

/- Finite relative-error propagation for independently rounded block products.
The additive local error contains the current approximate-state norm times
the block truncation error. This source is a draft until checked. -/
namespace D5Newton

theorem relative_step (Z P v T w : ℂ) (E V delta rho : ℝ)
    (hZ : Z ≠ 0) (hprod : 1 ≤ ‖Z * P‖) (hV : 0 ≤ V)
    (he : ‖v / Z - 1‖ ≤ E) (hv : ‖v‖ ≤ V)
    (ht : ‖T - P‖ ≤ delta) (hw : ‖w - v * T‖ ≤ rho) :
    ‖w / (Z * P) - 1‖ ≤ E + V * delta + rho := by
  have hzP : Z * P ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hprod)
  have hP : P ≠ 0 := (mul_ne_zero_iff.mp hzP).2
  have hlocal : ‖w - v * P‖ ≤ rho + V * delta := by
    have hid : w - v * P = (w - v * T) + v * (T - P) := by ring
    rw [hid]
    calc
      _ ≤ ‖w - v * T‖ + ‖v * (T - P)‖ := norm_add_le _ _
      _ ≤ rho + V * delta := by
        rw [norm_mul]
        exact add_le_add hw (mul_le_mul hv ht (norm_nonneg _) hV)
  have hid : w / (Z * P) - 1 =
      (v / Z - 1) + (w - v * P) / (Z * P) := by
    field_simp [hZ, hP, hzP] <;> ring
  rw [hid]
  calc
    _ ≤ ‖v / Z - 1‖ + ‖(w - v * P) / (Z * P)‖ := norm_add_le _ _
    _ ≤ E + ‖w - v * P‖ := by
      rw [norm_div]
      exact add_le_add he (div_le_self (norm_nonneg _) hprod)
    _ ≤ E + (rho + V * delta) := by linarith [hlocal]
    _ = E + V * delta + rho := by ring

theorem approximate_norm_le_four (Z v : ℂ) (E : ℝ)
    (hZ : Z ≠ 0) (hupper : ‖Z‖ ≤ 2)
    (he : ‖v / Z - 1‖ ≤ E) (hE : E ≤ 1) : ‖v‖ ≤ 4 := by
  have hratio : ‖v / Z‖ ≤ 2 := by
    calc
      _ = ‖(v / Z - 1) + 1‖ := by congr 1 <;> ring
      _ ≤ ‖v / Z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ E + 1 := by simpa using add_le_add_right he 1
      _ ≤ 2 := by linarith
  calc
    ‖v‖ = ‖v / Z‖ * ‖Z‖ := by rw [← norm_mul, div_mul_cancel₀ _ hZ]
    _ ≤ 2 * 2 := mul_le_mul hratio hupper (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

theorem absolute_error_of_relative (Z v : ℂ) (E : ℝ)
    (hZ : Z ≠ 0) (hupper : ‖Z‖ ≤ 2) (hE : 0 ≤ E)
    (he : ‖v / Z - 1‖ ≤ E) : ‖v - Z‖ ≤ 2 * E := by
  have hid : v - Z = Z * (v / Z - 1) := by
    field_simp [hZ] <;> ring
  rw [hid, norm_mul]
  exact mul_le_mul hupper he (norm_nonneg _) (by norm_num)

end D5Newton


/- Component GaussianRounding -/

/- Coordinate-wise Euclidean division, suitable for a kernel-evaluated
Gaussian fixed-point recurrence. This is a draft until checked. -/
noncomputable section
namespace D5Newton

def embedPair (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

def pairMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def pairDiv (z : ℤ × ℤ) (d : ℤ) : ℤ × ℤ := (z.1 / d, z.2 / d)

lemma embedPair_mul (z w : ℤ × ℤ) :
    embedPair (pairMul z w) = embedPair z * embedPair w := by
  simp only [embedPair, pairMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  have hi := Complex.I_mul_I
  linear_combination -((z.2 : ℂ) * (w.2 : ℂ)) * hi

lemma real_ediv_error (x d : ℤ) (hd : 0 < d) :
    |((x / d : ℤ) : ℝ) - (x : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlo : ((x / d : ℤ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Int.ediv_mul_le x (ne_of_gt hd)
  have hhi : (x : ℝ) / (d : ℝ) ≤ ((x / d : ℤ) : ℝ) + 1 := by
    apply (div_le_iff₀ hdR).mpr
    exact_mod_cast (Int.lt_ediv_add_one_mul_self x hd).le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem norm_pairDiv_error (z : ℤ × ℤ) (d : ℤ) (hd : 0 < d) :
    ‖embedPair (pairDiv z d) - embedPair z / (d : ℂ)‖ ≤ 2 := by
  let a : ℝ := ((z.1 / d : ℤ) : ℝ) - (z.1 : ℝ) / (d : ℝ)
  let b : ℝ := ((z.2 / d : ℤ) : ℝ) - (z.2 : ℝ) / (d : ℝ)
  have ha : |a| ≤ 1 := real_ediv_error z.1 d hd
  have hb : |b| ≤ 1 := real_ediv_error z.2 d hd
  have hid : embedPair (pairDiv z d) - embedPair z / (d : ℂ) =
      (a : ℂ) + (b : ℂ) * Complex.I := by
    simp only [a, b, embedPair, pairDiv]
    push_cast
    ring
  rw [hid]
  calc
    _ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |a| + |b| := by simp
    _ ≤ 2 := by linarith

theorem norm_scaled_pairDiv_error (z : ℤ × ℤ) (d S : ℤ)
    (hd : 0 < d) (hS : 0 < S) :
    ‖embedPair (pairDiv z d) / (S : ℂ) -
      embedPair z / (d : ℂ) / (S : ℂ)‖ ≤ 2 / (S : ℝ) := by
  rw [← sub_div, norm_div]
  have hSR : 0 < (S : ℝ) := by exact_mod_cast hS
  have hnorm : ‖(S : ℂ)‖ = (S : ℝ) := by
    simpa using (show |(S : ℝ)| = (S : ℝ) from abs_of_pos hSR)
  rw [hnorm]
  exact div_le_div_of_nonneg_right (norm_pairDiv_error z d hd) hSR.le

end D5Newton


/- Component Remainder -/

/- Exact finite block truncation and its geometric error. Research draft
until checked; there is no infinite-series assertion. -/
noncomputable section
namespace D5Newton
open Finset

def newtonSum (N L R : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range R, newtonTerm N L j z

lemma block_eq_full_sum (N L : ℕ) (z : ℂ) :
    block N L z = newtonSum N L (L + 1) z := by
  simpa only [newtonSum, newtonTerm, asc_nat] using block_eq_newton_sum N L z

theorem newton_remainder_bound (N L R : ℕ) (hR : R ≤ L + 1)
    (hL : L < N + 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖block N L z - newtonSum N L R z‖ ≤
      ((L : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ R /
        (1 - (L : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
  let q : ℝ := (L : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    apply (div_lt_one (by positivity : 0 < ((N + 1 : ℕ) : ℝ))).mpr
    exact_mod_cast hL
  have he : L + 1 = R + (L + 1 - R) := by omega
  have hsplit := sum_range_add (fun j => newtonTerm N L j z) R (L + 1 - R)
  rw [← he] at hsplit
  have hdiff : block N L z - newtonSum N L R z =
      ∑ j ∈ range (L + 1 - R), newtonTerm N L (R + j) z := by
    rw [block_eq_full_sum]
    dsimp only [newtonSum]
    rw [hsplit]
    abel
  rw [hdiff]
  exact norm_shifted_sum_le (fun j => newtonTerm N L j z) q hq hq1
    R (L + 1 - R) (fun j _hj => norm_newtonTerm_le N L (R + j) z hz)

theorem block_change_bound (N L : ℕ) (hL : L < N + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖block N L z - 1‖ ≤
      ((L : ℝ) / ((N + 1 : ℕ) : ℝ)) /
        (1 - (L : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
  have h := newton_remainder_bound N L 1 (by omega) hL z hz
  simpa [newtonSum, newtonTerm, asc] using h

end D5Newton


/- Component NormalizedNorm -/

/- Uniform norm bounds for the normalized Gaussian product. The upper bound
uses an elementary finite telescope, rather than an infinite product formula.
This source is a draft until its complete check passes. -/
noncomputable section
namespace D5Newton
open Finset

def normalizedProduct (n : ℕ) : ℂ :=
  ∏ k ∈ range n, (1 - Complex.I / ((k + 1 : ℕ) : ℂ))

lemma normalizedProduct_succ (n : ℕ) :
    normalizedProduct (n + 1) = normalizedProduct n *
      (1 - Complex.I / ((n + 1 : ℕ) : ℂ)) := by
  exact prod_range_succ _ n

lemma factor_normSq (k : ℕ) :
    Complex.normSq (1 - Complex.I / ((k + 1 : ℕ) : ℂ)) =
      1 + (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 := by
  have hid : Complex.I / ((k + 1 : ℕ) : ℂ) =
      ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hg (a : ℝ) : Complex.normSq (1 - (a : ℂ) * Complex.I) = 1 + a ^ 2 := by
    simp [Complex.normSq_apply] <;> ring
  rw [hid]
  exact hg _

lemma normalizedProduct_normSq_lower (n : ℕ) :
    1 ≤ Complex.normSq (normalizedProduct n) := by
  induction n with
  | zero => simp [normalizedProduct]
  | succ n ih =>
    rw [normalizedProduct_succ, Complex.normSq_mul, factor_normSq]
    have hm := mul_nonneg (Complex.normSq_nonneg (normalizedProduct n))
      (sq_nonneg (1 / ((n + 1 : ℕ) : ℝ)))
    nlinarith

lemma telescope_norm_step (x : ℝ) (hx : 0 < x) :
    (4 * (x - 1) / x) * (1 + (1 / x) ^ 2) ≤ 4 * x / (x + 1) := by
  have hid : (4 * (x - 1) / x) * (1 + (1 / x) ^ 2) =
      (4 * (x - 1) * (x ^ 2 + 1)) / x ^ 3 := by
    field_simp [ne_of_gt hx] <;> ring
  rw [hid]
  apply (div_le_div_iff₀ (pow_pos hx 3) (by linarith : 0 < x + 1)).mpr
  have he : 4 * (x - 1) * (x ^ 2 + 1) * (x + 1) = 4 * x * x ^ 3 - 4 := by
    ring
  rw [he]
  linarith

lemma normalizedProduct_normSq_upper (n : ℕ) :
    Complex.normSq (normalizedProduct (n + 1)) ≤
      4 * ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
  induction n with
  | zero => norm_num [normalizedProduct, Complex.normSq_apply]
  | succ n ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega,
      normalizedProduct_succ, Complex.normSq_mul, factor_normSq]
    calc
      _ ≤ (4 * ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
          (1 + (1 / ((n + 1 + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ _ := by
        convert telescope_norm_step ((n : ℝ) + 2) (by positivity) using 1 <;>
          push_cast <;> ring

theorem normalizedProduct_norm_bounds (n : ℕ) :
    1 ≤ ‖normalizedProduct n‖ ∧ ‖normalizedProduct n‖ ≤ 2 := by
  have hn := norm_nonneg (normalizedProduct n)
  have hl := normalizedProduct_normSq_lower n
  rw [Complex.normSq_eq_norm_sq] at hl
  constructor
  · nlinarith
  · cases n with
    | zero => norm_num [normalizedProduct]
    | succ n =>
      have hs := normalizedProduct_normSq_upper n
      have hr : 4 * ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 4 := by
        apply (div_le_iff₀ (by positivity : 0 < ((n + 2 : ℕ) : ℝ))).mpr
        push_cast
        linarith
      have hs4 := hs.trans hr
      rw [Complex.normSq_eq_norm_sq] at hs4
      nlinarith

theorem normalizedProduct_ne_zero (n : ℕ) : normalizedProduct n ≠ 0 := by
  exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (normalizedProduct_norm_bounds n).1)

end D5Newton


/- Component TermRecurrence -/

/- Exact term recurrence and contraction bound for rounded Gaussian terms.
This research source is a draft until its exact check passes. -/
noncomputable section
namespace D5Newton

def stepCoefficient (N L j : ℕ) : ℂ :=
  -((L - j : ℕ) : ℂ) * ((j : ℂ) + Complex.I) /
    (((j + 1) * (N + 1 + j) : ℕ) : ℂ)

lemma choose_step_cast (L j : ℕ) :
    (L.choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) =
      (L.choose j : ℂ) * ((L - j : ℕ) : ℂ) := by
  exact_mod_cast Nat.choose_succ_right_eq L j

theorem newtonTerm_succ (N L j : ℕ) :
    newtonTerm N L (j + 1) Complex.I =
      stepCoefficient N L j * newtonTerm N L j Complex.I := by
  have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show j + 1 ≠ 0 by omega)
  have hk : ((N + 1 + j : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show N + 1 + j ≠ 0 by omega)
  have hd : ((N + 1).ascFactorial j : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.ascFactorial_pos N j))
  have hc : (L.choose (j + 1) : ℂ) =
      (L.choose j : ℂ) * ((L - j : ℕ) : ℂ) / ((j + 1 : ℕ) : ℂ) :=
    (eq_div_iff hj).mpr (choose_step_cast L j)
  simp only [newtonTerm, stepCoefficient, pow_succ, asc_succ,
    Nat.ascFactorial_succ, hc]
  push_cast at hj hk hd ⊢
  field_simp [hj, hk, hd] <;> ring

theorem norm_stepCoefficient_le (N L j : ℕ) :
    ‖stepCoefficient N L j‖ ≤ (L : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
  have hk : 0 < ((N + 1 + j : ℕ) : ℝ) := by positivity
  have hN : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hi : ‖(j : ℂ) + Complex.I‖ ≤ ((j + 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ‖(j : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = _ := by simp
  calc
    ‖stepCoefficient N L j‖ =
        ((L - j : ℕ) : ℝ) * ‖(j : ℂ) + Complex.I‖ /
          (((j + 1 : ℕ) : ℝ) * ((N + 1 + j : ℕ) : ℝ)) := by
      simp only [stepCoefficient, norm_div, norm_mul, norm_neg, Complex.norm_natCast, Nat.cast_mul]
    _ ≤ ((L - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) /
          (((j + 1 : ℕ) : ℝ) * ((N + 1 + j : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
        (mul_nonneg hj.le hk.le)
    _ = ((L - j : ℕ) : ℝ) / ((N + 1 + j : ℕ) : ℝ) := by
      field_simp [ne_of_gt hj, ne_of_gt hk] <;> ring
    _ ≤ (L : ℝ) / ((N + 1 + j : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le L j) hk.le
    _ ≤ (L : ℝ) / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN
        (by exact_mod_cast Nat.le_add_right (N + 1) j)

end D5Newton


/- Component ProductBridge -/

/- Exact connection to the original Gaussian-coordinate divisibility target.
This source is a research draft until its complete check passes. -/
noncomputable section
namespace D5Newton
open Arxiv.«2607.05739» Finset

theorem normalizedProduct_add (N L : ℕ) :
    normalizedProduct (N + L) = normalizedProduct N * block N L Complex.I := by
  simp only [normalizedProduct, block, prod_range_add]
  congr 1
  apply prod_congr rfl
  intro k _hk
  exact congrArg (fun m : ℕ => 1 - Complex.I / (m : ℂ))
    (show N + k + 1 = N + 1 + k by omega)

def canonicalComplex (n : ℕ) : ℂ := (A n : ℂ) + (B n : ℂ) * Complex.I

lemma canonicalComplex_succ (n : ℕ) :
    canonicalComplex (n + 1) = canonicalComplex n * (1 + ((n : ℂ) + 1) * Complex.I) := by
  dsimp only [canonicalComplex]
  rw [(D5ArctanPhase.canonical_recurrences n).1,
    (D5ArctanPhase.canonical_recurrences n).2]
  push_cast
  linear_combination -(((n : ℂ) + 1) * (B n : ℂ)) * Complex.I_mul_I

lemma imaginary_factor (a : ℂ) (ha : a ≠ 0) :
    Complex.I * a * (1 - Complex.I / a) = 1 + a * Complex.I := by
  field_simp [ha]
  linear_combination -Complex.I_mul_I

theorem canonicalComplex_normalized (n : ℕ) :
    canonicalComplex n = Complex.I ^ n * (n.factorial : ℂ) * normalizedProduct n := by
  induction n with
  | zero => simp [canonicalComplex, A, B, gaussProd, normalizedProduct]
  | succ n ih =>
    rw [canonicalComplex_succ, ih, normalizedProduct_succ, pow_succ, Nat.factorial_succ]
    push_cast
    have hk : (n : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show (n : ℤ) + 1 ≠ 0 by omega)
    have hf := imaginary_factor ((n : ℂ) + 1) hk
    rw [← hf]
    ring

lemma imaginary_power_mod_four (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  have hf : Complex.I ^ 4 = 1 := by norm_num
  calc
    _ = Complex.I ^ (n % 4 + 4 * (n / 4)) := congrArg _ (Nat.mod_add_div n 4).symm
    _ = _ := by rw [pow_add, pow_mul, hf]; simp

lemma rotation_real_lower (n : ℕ) (z : ℂ) :
    min |z.re| |z.im| ≤ |(Complex.I ^ n * z).re| := by
  rw [imaginary_power_mod_four]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · simpa [h] using min_le_left |z.re| |z.im|
  · simpa [h, Complex.mul_re] using min_le_right |z.re| |z.im|
  · simpa [h, pow_succ, Complex.mul_re, Complex.mul_im] using min_le_left |z.re| |z.im|
  · simpa [h, pow_succ, Complex.mul_re, Complex.mul_im] using min_le_right |z.re| |z.im|

theorem integerSlope_normalized (n : ℕ) (m : ℤ) (hm : B n = A n * m) :
    (Complex.I ^ n * normalizedProduct n).im =
      (Complex.I ^ n * normalizedProduct n).re * (m : ℝ) := by
  let w := Complex.I ^ n * normalizedProduct n
  have hg : canonicalComplex n = (n.factorial : ℂ) * w := by
    rw [canonicalComplex_normalized]
    dsimp [w]
    ring
  have ha : (A n : ℝ) = (n.factorial : ℝ) * w.re := by
    simpa [canonicalComplex, Complex.mul_re] using congrArg Complex.re hg
  have hb : (B n : ℝ) = (n.factorial : ℝ) * w.im := by
    simpa [canonicalComplex, Complex.mul_im] using congrArg Complex.im hg
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hmR : (B n : ℝ) = (A n : ℝ) * (m : ℝ) := by exact_mod_cast hm
  apply mul_left_cancel₀ hf
  calc
    _ = (B n : ℝ) := hb.symm
    _ = (A n : ℝ) * (m : ℝ) := hmR
    _ = _ := by rw [ha]; ring

theorem noninteger_of_coordinate_bounds (n : ℕ) (Q : ℝ) (hQ : 0 < Q)
    (hquot : ∀ m : ℤ, B n = A n * m → Q ≤ |(m : ℝ)|)
    (hre : 2 / Q < |(normalizedProduct n).re|)
    (him : 2 / Q < |(normalizedProduct n).im|) : ¬IsIntegerValue n := by
  rintro ⟨m, hm⟩
  let w := Complex.I ^ n * normalizedProduct n
  have hr : 2 / Q < |w.re| :=
    (lt_min hre him).trans_le (rotation_real_lower n (normalizedProduct n))
  have hw : ‖w‖ ≤ 2 := by
    simpa [w, norm_mul, norm_pow] using (normalizedProduct_norm_bounds n).2
  have hi : |w.im| ≤ 2 := (Complex.abs_im_le_norm w).trans hw
  have hmi := integerSlope_normalized n m hm
  change w.im = w.re * (m : ℝ) at hmi
  rw [hmi, abs_mul] at hi
  have hbig : 2 < |w.re| * |(m : ℝ)| := by
    calc
      2 = (2 / Q) * Q := by field_simp [ne_of_gt hQ]
      _ < |w.re| * Q := mul_lt_mul_of_pos_right hr hQ
      _ ≤ _ := mul_le_mul_of_nonneg_left (hquot m hm) (abs_nonneg _)
  linarith

end D5Newton


/- Component TermError -/

/- One-step error contraction for the exact integer recurrence in the
certificate. Research draft until its complete check passes. -/
noncomputable section
namespace D5Newton

def termAdvance (N L j : ℕ) (t : ℤ × ℤ) : ℤ × ℤ :=
  let d : ℤ := (((j + 1) * (N + 1 + j) : ℕ) : ℤ)
  let a : ℤ := -((L - j : ℕ) : ℤ)
  ((a * ((j : ℤ) * t.1 - t.2)) / d,
    (a * (t.1 + (j : ℤ) * t.2)) / d)

lemma termAdvance_rounding (N L j : ℕ) (t : ℤ × ℤ) (S : ℤ) (hS : 0 < S) :
    ‖embedPair (termAdvance N L j t) / (S : ℂ) -
      stepCoefficient N L j * (embedPair t / (S : ℂ))‖ ≤ 2 / (S : ℝ) := by
  let d : ℤ := (((j + 1) * (N + 1 + j) : ℕ) : ℤ)
  let a : ℤ := -((L - j : ℕ) : ℤ)
  let u : ℤ × ℤ := (a * ((j : ℤ) * t.1 - t.2), a * (t.1 + (j : ℤ) * t.2))
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Nat.mul_pos (Nat.succ_pos j) (show 0 < N + 1 + j by omega)
  have hp : u = pairMul (a * (j : ℤ), a) t := by
    ext <;> simp only [u, pairMul] <;> ring
  have hu : embedPair u = -((L - j : ℕ) : ℂ) *
      ((j : ℂ) + Complex.I) * embedPair t := by
    rw [hp, embedPair_mul]
    simp only [embedPair, a, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    ring
  have hid : embedPair u / (d : ℂ) / (S : ℂ) =
      stepCoefficient N L j * (embedPair t / (S : ℂ)) := by
    rw [hu]
    simp only [stepCoefficient, d, Int.cast_natCast]
    ring
  have h := norm_scaled_pairDiv_error u d S hd hS
  change ‖embedPair (termAdvance N L j t) / (S : ℂ) -
    embedPair u / (d : ℂ) / (S : ℂ)‖ ≤ 2 / (S : ℝ) at h
  rw [hid] at h
  exact h

theorem termAdvance_error (N L j : ℕ) (t : ℤ × ℤ) (S : ℤ) (hS : 0 < S)
    (hq : (L : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / 4)
    (ht : ‖embedPair t / (S : ℂ) - newtonTerm N L j Complex.I‖ ≤ 3 / (S : ℝ)) :
    ‖embedPair (termAdvance N L j t) / (S : ℂ) -
      newtonTerm N L (j + 1) Complex.I‖ ≤ 3 / (S : ℝ) := by
  have hSR : 0 < (S : ℝ) := by exact_mod_cast hS
  have hc : ‖stepCoefficient N L j‖ ≤ 1 / 4 :=
    (norm_stepCoefficient_le N L j).trans hq
  have hid : embedPair (termAdvance N L j t) / (S : ℂ) -
      stepCoefficient N L j * newtonTerm N L j Complex.I =
    (embedPair (termAdvance N L j t) / (S : ℂ) -
      stepCoefficient N L j * (embedPair t / (S : ℂ))) +
      stepCoefficient N L j * (embedPair t / (S : ℂ) - newtonTerm N L j Complex.I) := by
    ring
  rw [newtonTerm_succ, hid]
  calc
    _ ≤ ‖embedPair (termAdvance N L j t) / (S : ℂ) -
        stepCoefficient N L j * (embedPair t / (S : ℂ))‖ +
        ‖stepCoefficient N L j *
          (embedPair t / (S : ℂ) - newtonTerm N L j Complex.I)‖ := norm_add_le _ _
    _ ≤ 2 / (S : ℝ) + (1 / 4) * (3 / (S : ℝ)) := by
      rw [norm_mul]
      exact add_le_add (termAdvance_rounding N L j t S hS)
        (mul_le_mul hc ht (norm_nonneg _) (by norm_num))
    _ = (11 / 4 : ℝ) / (S : ℝ) := by ring
    _ ≤ 3 / (S : ℝ) := div_le_div_of_nonneg_right (by norm_num) hSR.le

end D5Newton


/- Component TermLoopError -/

/- Finite accumulation of the rounded term errors. This source is a research
draft until its exact complete check passes. -/
noncomputable section
namespace D5Newton

def pairAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)

lemma embedPair_add (z w : ℤ × ℤ) :
    embedPair (pairAdd z w) = embedPair z + embedPair w := by
  simp only [embedPair, pairAdd, Int.cast_add]
  ring

lemma pairAdd_error (x y : ℤ × ℤ) (a b : ℂ) (S : ℤ) :
    ‖embedPair (pairAdd x y) / (S : ℂ) - (a + b)‖ ≤
      ‖embedPair x / (S : ℂ) - a‖ + ‖embedPair y / (S : ℂ) - b‖ := by
  rw [embedPair_add, add_div]
  have hid : (embedPair x / (S : ℂ) + embedPair y / (S : ℂ)) - (a + b) =
      (embedPair x / (S : ℂ) - a) + (embedPair y / (S : ℂ) - b) := by ring
  rw [hid]
  exact norm_add_le _ _

lemma newtonSum_succ (N L r : ℕ) (z : ℂ) :
    newtonSum N L (r + 1) z = newtonSum N L r z + newtonTerm N L r z := by
  exact Finset.sum_range_succ _ r

theorem termLoop_error (N L fuel j : ℕ) (t total : ℤ × ℤ) (S : ℤ) (hS : 0 < S)
    (hq : (L : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / 4)
    (ht : ‖embedPair t / (S : ℂ) - newtonTerm N L j Complex.I‖ ≤ 3 / (S : ℝ))
    (hs : ‖embedPair total / (S : ℂ) - newtonSum N L (j + 1) Complex.I‖ ≤
      3 * ((j + 1 : ℕ) : ℝ) / (S : ℝ)) :
    ‖embedPair (D5NewtonData.termLoop N L fuel j t total) / (S : ℂ) -
      newtonSum N L (j + fuel + 1) Complex.I‖ ≤
        3 * ((j + fuel + 1 : ℕ) : ℝ) / (S : ℝ) := by
  induction fuel generalizing j t total with
  | zero => simpa only [D5NewtonData.termLoop, Nat.add_zero] using hs
  | succ fuel ih =>
    let t' := termAdvance N L j t
    let total' := pairAdd total t'
    have ht' : ‖embedPair t' / (S : ℂ) - newtonTerm N L (j + 1) Complex.I‖ ≤
        3 / (S : ℝ) := termAdvance_error N L j t S hS hq ht
    have hs' : ‖embedPair total' / (S : ℂ) -
        newtonSum N L (j + 1 + 1) Complex.I‖ ≤
          3 * ((j + 1 + 1 : ℕ) : ℝ) / (S : ℝ) := by
      rw [newtonSum_succ]
      calc
        _ ≤ ‖embedPair total / (S : ℂ) - newtonSum N L (j + 1) Complex.I‖ +
            ‖embedPair t' / (S : ℂ) - newtonTerm N L (j + 1) Complex.I‖ :=
          pairAdd_error total t' _ _ S
        _ ≤ 3 * ((j + 1 : ℕ) : ℝ) / (S : ℝ) + 3 / (S : ℝ) := add_le_add hs ht'
        _ = _ := by push_cast; ring
    have hloop : D5NewtonData.termLoop N L (fuel + 1) j t total =
        D5NewtonData.termLoop N L fuel (j + 1) t' total' := rfl
    rw [hloop]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (j + 1) t' total' ht' hs'

theorem termSum_error (N L R : ℕ) (hR : 1 ≤ R)
    (hq : (L : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / 4) :
    ‖embedPair (D5NewtonData.termSum N L R) / (D5NewtonData.scale : ℂ) -
      newtonSum N L R Complex.I‖ ≤
        3 * (R : ℝ) / (D5NewtonData.scale : ℝ) := by
  let S : ℤ := D5NewtonData.scale
  have hS : 0 < S := by norm_num [S, D5NewtonData.scale]
  have hSR : 0 < (S : ℝ) := by exact_mod_cast hS
  have hSC : (S : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hS
  have hembed : embedPair (S, 0) / (S : ℂ) = 1 := by simp [embedPair, hSC]
  have ht0 : ‖embedPair (S, 0) / (S : ℂ) - newtonTerm N L 0 Complex.I‖ ≤
      3 / (S : ℝ) := by
    rw [hembed]
    norm_num [newtonTerm, asc] <;> positivity
  have hs0 : ‖embedPair (S, 0) / (S : ℂ) - newtonSum N L 1 Complex.I‖ ≤
      3 * ((0 + 1 : ℕ) : ℝ) / (S : ℝ) := by
    rw [hembed]
    norm_num [newtonSum, newtonTerm, asc] <;> positivity
  have h := termLoop_error N L (R - 1) 0 (S, 0) (S, 0) S hS hq ht0 hs0
  have he : 0 + (R - 1) + 1 = R := by omega
  rw [he] at h
  have hR0 : R ≠ 0 := by omega
  simpa only [D5NewtonData.termSum, if_neg hR0] using h

end D5Newton


/- Component TailBudget -/

/- Explicit fixed-point block error budget. Research draft until checked.
The only exponent comparison is finite: R*k >=292. -/
noncomputable section
namespace D5Newton

lemma geometric_power_budget (q : ℝ) (hq : 0 ≤ q) (hq4 : q ≤ 1 / 4)
    (R k : ℕ) (hk : q ≤ 1 / (2 : ℝ) ^ k) (hRk : 292 ≤ R * k) :
    q ^ R / (1 - q) ≤ (1 / (2 : ℝ) ^ 292) / (3 / 4) := by
  have hpow : q ^ R ≤ 1 / (2 : ℝ) ^ (k * R) := by
    simpa only [div_pow, one_pow, pow_mul] using pow_le_pow_left₀ hq hk R
  have hexp : (2 : ℝ) ^ 292 ≤ (2 : ℝ) ^ (k * R) :=
    pow_le_pow_right₀ (by norm_num) (by simpa only [Nat.mul_comm] using hRk)
  have hpow' : q ^ R ≤ 1 / (2 : ℝ) ^ 292 :=
    hpow.trans (one_div_le_one_div_of_le (by positivity) hexp)
  have hden : 3 / 4 ≤ 1 - q := by linarith
  calc
    _ ≤ (1 / (2 : ℝ) ^ 292) / (1 - q) :=
      div_le_div_of_nonneg_right hpow' (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden

lemma quotient_le_inverse_power (N L k : ℕ) (hk : 2 ^ k * L ≤ N + 1) :
    (L : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
  have hN : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hP : 0 < (2 : ℝ) ^ k := by positivity
  apply (div_le_div_iff₀ hN hP).mpr
  have hcast : (2 : ℝ) ^ k * (L : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast hk
  simpa only [one_mul, mul_one, mul_comm] using hcast

theorem block_truncation_budget (N L R k : ℕ) (hR : 1 ≤ R) (hR256 : R ≤ 256)
    (hRL : R ≤ L + 1) (hquarter : 4 * L ≤ N + 1)
    (hk : 2 ^ k * L ≤ N + 1) (hRk : 292 ≤ R * k ∨ R = L + 1) :
    ‖embedPair (D5NewtonData.termSum N L R) / (D5NewtonData.scale : ℂ) -
      block N L Complex.I‖ ≤ (2 : ℝ) ^ 29 / (D5NewtonData.scale : ℝ) := by
  let q : ℝ := (L : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq4 : q ≤ 1 / 4 := by
    apply (div_le_div_iff₀ (by positivity : 0 < ((N + 1 : ℕ) : ℝ))
      (by norm_num : (0 : ℝ) < 4)).mpr
    have hcast : (4 : ℝ) * (L : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hquarter
    simpa only [one_mul, mul_one, mul_comm] using hcast
  have hL : L < N + 1 := by
    have h : q < 1 := by linarith
    have := (div_lt_one (by positivity : 0 < ((N + 1 : ℕ) : ℝ))).mp h
    exact_mod_cast this
  have hS : 0 < (D5NewtonData.scale : ℝ) := by norm_num [D5NewtonData.scale]
  have hterm := termSum_error N L R hR hq4
  have hRreal : (R : ℝ) ≤ 256 := by exact_mod_cast hR256
  have hsplit : (D5NewtonData.scale : ℝ) = (2 : ℝ)^292 * (2 : ℝ)^28 := by
    dsimp only [D5NewtonData.scale]
    push_cast
    exact pow_add (2 : ℝ) 292 28
  rcases hRk with hRk | hfull
  · have htail := geometric_power_budget q hq hq4 R k
      (quotient_le_inverse_power N L k hk) hRk
    have hrem := newton_remainder_bound N L R hRL hL Complex.I (by simp)
    have hid : embedPair (D5NewtonData.termSum N L R) / (D5NewtonData.scale : ℂ) -
        block N L Complex.I =
      (embedPair (D5NewtonData.termSum N L R) / (D5NewtonData.scale : ℂ) -
        newtonSum N L R Complex.I) + (newtonSum N L R Complex.I - block N L Complex.I) := by
      ring
    rw [hid]
    calc
      _ ≤ ‖embedPair (D5NewtonData.termSum N L R) / (D5NewtonData.scale : ℂ) -
          newtonSum N L R Complex.I‖ +
          ‖newtonSum N L R Complex.I - block N L Complex.I‖ := norm_add_le _ _
      _ ≤ 3 * (R : ℝ) / (D5NewtonData.scale : ℝ) + q ^ R / (1 - q) := by
        exact add_le_add hterm (by simpa only [norm_sub_rev] using hrem)
      _ ≤ 3 * 256 / (D5NewtonData.scale : ℝ) +
          (1 / (2 : ℝ) ^ 292) / (3 / 4) :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRreal (by norm_num)) hS.le)
          htail
      _ = (3 * 256 + (4 / 3 : ℝ) * (2 : ℝ)^28) / (D5NewtonData.scale : ℝ) := by
        rw [hsplit]
        field_simp [pow_ne_zero 292 (by norm_num : (2 : ℝ) ≠ 0),
          pow_ne_zero 28 (by norm_num : (2 : ℝ) ≠ 0)] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hS.le
  · have hrem : newtonSum N L R Complex.I = block N L Complex.I := by
      rw [hfull]
      exact (block_eq_full_sum N L Complex.I).symm
    rw [← hrem]
    calc
      _ ≤ 3 * (R : ℝ) / (D5NewtonData.scale : ℝ) := hterm
      _ ≤ 3 * 256 / (D5NewtonData.scale : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRreal (by norm_num)) hS.le
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hS.le

end D5Newton


/- Component Invariant -/

/- The state invariant for the finite certificate. Research draft until
checked; no statement about all indices follows from this file alone. -/
noncomputable section
namespace D5Newton
open D5NewtonData

lemma scale_pos : 0 < D5NewtonData.scale := by norm_num [D5NewtonData.scale]
lemma scale_real_pos : 0 < (D5NewtonData.scale : ℝ) := by exact_mod_cast scale_pos
lemma scale_complex_ne_zero : (D5NewtonData.scale : ℂ) ≠ 0 := by
  exact_mod_cast ne_of_gt scale_pos

def stateValue (st : State) : ℂ :=
  embedPair (st.2.1, st.2.2.1) / (D5NewtonData.scale : ℂ)

def stateBudget (st : State) : ℝ :=
  (errorRaw st.2.2.2 : ℝ) / (D5NewtonData.scale : ℝ)

def StateInvariant (st : State) : Prop :=
  ‖stateValue st / normalizedProduct st.1 - 1‖ ≤ stateBudget st

lemma stateBudget_nonneg (st : State) : 0 ≤ stateBudget st := by
  have hS := scale_real_pos
  dsimp [stateBudget, errorRaw]
  push_cast
  positivity

lemma next_rounding (st : State) (p : ℕ × ℕ × ℕ) :
    ‖stateValue (next st p) - stateValue st *
      (embedPair (termSum st.1 p.1 p.2.2) / (D5NewtonData.scale : ℂ))‖ ≤
        2 / (D5NewtonData.scale : ℝ) := by
  let t := termSum st.1 p.1 p.2.2
  let u := pairMul (st.2.1, st.2.2.1) t
  have h := norm_scaled_pairDiv_error u D5NewtonData.scale D5NewtonData.scale scale_pos scale_pos
  have hid : embedPair u / (D5NewtonData.scale : ℂ) / (D5NewtonData.scale : ℂ) =
      stateValue st * (embedPair t / (D5NewtonData.scale : ℂ)) := by
    rw [embedPair_mul]
    dsimp only [stateValue]
    ring
  change ‖stateValue (next st p) -
    embedPair u / (D5NewtonData.scale : ℂ) / (D5NewtonData.scale : ℂ)‖ ≤
      2 / (D5NewtonData.scale : ℝ) at h
  rw [hid] at h
  exact h

lemma next_budget (st : State) (p : ℕ × ℕ × ℕ) :
    stateBudget (next st p) = stateBudget st +
      (2 : ℝ) ^ 32 / (D5NewtonData.scale : ℝ) := by
  dsimp only [stateBudget, errorRaw, next]
  push_cast
  ring

end D5Newton


/- Component InteriorBounds -/

/- Interior points of a certified half-open index block. This is a research
draft until its complete kernel check passes. -/
noncomputable section
namespace D5Newton
open D5NewtonData

lemma scaledPair_re (z : ℤ × ℤ) (S : ℤ) :
    (embedPair z / (S : ℂ)).re = (z.1 : ℝ) / (S : ℝ) := by
  have hS : ((S : ℝ) : ℂ) = (S : ℂ) := by simp
  rw [← hS, Complex.div_ofReal_re]
  simp [embedPair]

lemma scaledPair_im (z : ℤ × ℤ) (S : ℤ) :
    (embedPair z / (S : ℂ)).im = (z.2 : ℝ) / (S : ℝ) := by
  have hS : ((S : ℝ) : ℂ) = (S : ℂ) := by simp
  rw [← hS, Complex.div_ofReal_im]
  simp [embedPair]

def minRaw (st : State) : ℤ := ((min st.2.1.natAbs st.2.2.1.natAbs : ℕ) : ℤ)

lemma minRaw_coordinates (st : State) :
    (minRaw st : ℝ) / (D5NewtonData.scale : ℝ) ≤ |(stateValue st).re| ∧
      (minRaw st : ℝ) / (D5NewtonData.scale : ℝ) ≤ |(stateValue st).im| := by
  have hx : minRaw st ≤ |st.2.1| := by
    calc
      _ ≤ (st.2.1.natAbs : ℤ) := by dsimp [minRaw]; exact_mod_cast Nat.min_le_left st.2.1.natAbs st.2.2.1.natAbs
      _ = _ := Int.natCast_natAbs _
  have hy : minRaw st ≤ |st.2.2.1| := by
    calc
      _ ≤ (st.2.2.1.natAbs : ℤ) := by dsimp [minRaw]; exact_mod_cast Nat.min_le_right st.2.1.natAbs st.2.2.1.natAbs
      _ = _ := Int.natCast_natAbs _
  have hxR : (minRaw st : ℝ) ≤ |(st.2.1 : ℝ)| := by exact_mod_cast hx
  have hyR : (minRaw st : ℝ) ≤ |(st.2.2.1 : ℝ)| := by exact_mod_cast hy
  constructor
  · calc
      _ ≤ |(st.2.1 : ℝ)| / (D5NewtonData.scale : ℝ) :=
        div_le_div_of_nonneg_right hxR scale_real_pos.le
      _ = _ := by rw [stateValue, scaledPair_re, abs_div, abs_of_pos scale_real_pos]
  · calc
      _ ≤ |(st.2.2.1 : ℝ)| / (D5NewtonData.scale : ℝ) :=
        div_le_div_of_nonneg_right hyR scale_real_pos.le
      _ = _ := by rw [stateValue, scaledPair_im, abs_div, abs_of_pos scale_real_pos]

lemma fraction_one_sub_mono (a b : ℝ) (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1 - a) (by linarith : 0 < 1 - b)).mpr
  nlinarith

lemma fraction_one_sub_identity (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) :
    (a / (a + d)) / (1 - a / (a + d)) = a / d := by
  have had : 0 < a + d := by linarith
  field_simp [ne_of_gt hd, ne_of_gt had] <;> ring

lemma normalizedProduct_change (N t : ℕ) (ht : t < N + 1) :
    ‖normalizedProduct (N + t) - normalizedProduct N‖ ≤
      2 * ((t : ℝ) / ((N + 1 : ℕ) : ℝ)) /
        (1 - (t : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
  have hid : normalizedProduct (N + t) - normalizedProduct N =
      normalizedProduct N * (block N t Complex.I - 1) := by
    rw [normalizedProduct_add]
    ring
  rw [hid, norm_mul]
  calc
    _ ≤ 2 * ‖block N t Complex.I - 1‖ :=
      mul_le_mul_of_nonneg_right (normalizedProduct_norm_bounds N).2 (norm_nonneg _)
    _ ≤ 2 * (((t : ℝ) / ((N + 1 : ℕ) : ℝ)) /
        (1 - (t : ℝ) / ((N + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (block_change_bound N t ht Complex.I (by simp)) (by norm_num)
    _ = _ := by ring

lemma coordinate_triangle (v z : ℂ) :
    |v.re| ≤ |z.re| + ‖z - v‖ ∧ |v.im| ≤ |z.im| + ‖z - v‖ := by
  constructor
  · have he : |v.re - z.re| ≤ ‖z - v‖ := by
      simpa only [Complex.sub_re, abs_sub_comm] using Complex.abs_re_le_norm (z - v)
    calc
      _ = |z.re + (v.re - z.re)| := by congr 1; ring
      _ ≤ |z.re| + |v.re - z.re| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl he
  · have he : |v.im - z.im| ≤ ‖z - v‖ := by
      simpa only [Complex.sub_im, abs_sub_comm] using Complex.abs_im_le_norm (z - v)
    calc
      _ = |z.im + (v.im - z.im)| := by congr 1; ring
      _ ≤ |z.im| + |v.im - z.im| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl he

end D5Newton


/- Component InitialPrefix -/

/- Direct normalized rounding for the finite initial anchor. Research draft
until checked. Integer data equality will be checked separately. -/
noncomputable section
namespace D5Newton

def initialPair : ℕ → ℤ × ℤ
  | 0 => (D5NewtonData.scale, 0)
  | n + 1 => pairDiv (pairMul (initialPair n) (((n + 1 : ℕ) : ℤ), -1))
      ((n + 1 : ℕ) : ℤ)

def initialLoop : ℕ → ℕ → (ℤ × ℤ) → (ℤ × ℤ)
  | 0, _, z => z
  | fuel + 1, j, z => initialLoop fuel (j + 1)
      (pairDiv (pairMul z (((j + 1 : ℕ) : ℤ), -1)) ((j + 1 : ℕ) : ℤ))

lemma initialLoop_eq (fuel j : ℕ) :
    initialLoop fuel j (initialPair j) = initialPair (j + fuel) := by
  induction fuel generalizing j with
  | zero => simp [initialLoop]
  | succ fuel ih =>
    rw [initialLoop]
    change initialLoop fuel (j + 1) (initialPair (j + 1)) = initialPair (j + (fuel + 1))
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (j + 1)

lemma initialPair_rounding (n : ℕ) :
    ‖embedPair (initialPair (n + 1)) / (D5NewtonData.scale : ℂ) -
      (embedPair (initialPair n) / (D5NewtonData.scale : ℂ)) *
        (1 - Complex.I / ((n + 1 : ℕ) : ℂ))‖ ≤ 2 / (D5NewtonData.scale : ℝ) := by
  have hS : 0 < D5NewtonData.scale := by norm_num [D5NewtonData.scale]
  have hk : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
  have hkC : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hk
  let u := pairMul (initialPair n) (((n + 1 : ℕ) : ℤ), -1)
  have h := norm_scaled_pairDiv_error u ((n + 1 : ℕ) : ℤ) D5NewtonData.scale hk hS
  have hid : embedPair u / (((n + 1 : ℕ) : ℤ) : ℂ) / (D5NewtonData.scale : ℂ) =
      (embedPair (initialPair n) / (D5NewtonData.scale : ℂ)) *
        (1 - Complex.I / ((n + 1 : ℕ) : ℂ)) := by
    rw [embedPair_mul]
    simp only [embedPair, Int.cast_natCast, Int.cast_neg, Int.cast_one]
    field_simp [hkC] <;> ring
  change ‖embedPair (initialPair (n + 1)) / (D5NewtonData.scale : ℂ) -
    embedPair u / (((n + 1 : ℕ) : ℤ) : ℂ) / (D5NewtonData.scale : ℂ)‖ ≤
      2 / (D5NewtonData.scale : ℝ) at h
  rw [hid] at h
  exact h

theorem initialPair_relative (n : ℕ) :
    ‖(embedPair (initialPair n) / (D5NewtonData.scale : ℂ)) /
      normalizedProduct n - 1‖ ≤ 2 * (n : ℝ) / (D5NewtonData.scale : ℝ) := by
  have hS : 0 < D5NewtonData.scale := by norm_num [D5NewtonData.scale]
  have hSC : (D5NewtonData.scale : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hS
  induction n with
  | zero => simp [initialPair, embedPair, normalizedProduct, hSC]
  | succ n ih =>
    let v := embedPair (initialPair n) / (D5NewtonData.scale : ℂ)
    let w := embedPair (initialPair (n + 1)) / (D5NewtonData.scale : ℂ)
    let P := 1 - Complex.I / ((n + 1 : ℕ) : ℂ)
    have hprod : 1 ≤ ‖normalizedProduct n * P‖ := by
      simpa only [P, normalizedProduct_succ] using (normalizedProduct_norm_bounds (n + 1)).1
    have h := relative_step (normalizedProduct n) P v P w
      (2 * (n : ℝ) / (D5NewtonData.scale : ℝ)) ‖v‖ 0 (2 / (D5NewtonData.scale : ℝ))
      (normalizedProduct_ne_zero n) hprod (norm_nonneg _) ih le_rfl (by simp)
      (initialPair_rounding n)
    have hbudget : 2 * (n : ℝ) / (D5NewtonData.scale : ℝ) + ‖v‖ * 0 +
        2 / (D5NewtonData.scale : ℝ) =
      2 * ((n + 1 : ℕ) : ℝ) / (D5NewtonData.scale : ℝ) := by push_cast; ring
    rw [hbudget] at h
    simpa only [v, w, P, normalizedProduct_succ] using h

end D5Newton


/- Component Seed -/


noncomputable section
namespace D5Newton
open D5NewtonData

def seed : State := (1024, 2379650609805332248160203187104196625090393305423389803832996720788837713485245133281623823135660, (-3330583632868660471433201196598038012345606138239365318392088079361574892290303003393484008320986), 0)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
lemma initialPair1024 : initialPair 1024 = (2379650609805332248160203187104196625090393305423389803832996720788837713485245133281623823135660, (-3330583632868660471433201196598038012345606138239365318392088079361574892290303003393484008320986)) := by
  have hd : initialLoop 1024 0 (D5NewtonData.scale, 0) = (2379650609805332248160203187104196625090393305423389803832996720788837713485245133281623823135660, (-3330583632868660471433201196598038012345606138239365318392088079361574892290303003393484008320986)) := by
    decide +kernel
  calc
    initialPair 1024 = initialLoop 1024 0 (D5NewtonData.scale, 0) :=
      (initialLoop_eq 1024 0).symm
    _ = _ := hd

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem seed_invariant : StateInvariant seed := by
  have h := initialPair_relative 1024
  rw [initialPair1024] at h
  rw [show (2 : ℝ) * ((1024 : ℕ) : ℝ) = 2048 by norm_num] at h
  simpa [StateInvariant, stateValue, stateBudget, seed, errorRaw] using h

end D5Newton


/- Component PhysicalInvariant -/

/- A cap-independent physical induction, with a wider block counter.
Research draft until its whole kernel check. -/
noncomputable section
namespace D5Newton
open D5NewtonData

lemma raw_budget_le_scale_65536 (b : ℕ) (hb : b ≤ 65536) : errorRaw b ≤ scale := by
  have hbI : (b : ℤ) ≤ 65536 := by exact_mod_cast hb
  dsimp only [errorRaw, scale]
  norm_num [show (320 : ℕ) = 256 + 64 by decide, pow_add]
  omega

lemma stateBudget_le_one_65536 (st : State) (hb : st.2.2.2 ≤ 65536) : stateBudget st ≤ 1 := by
  apply (div_le_one scale_real_pos).mpr
  exact_mod_cast raw_budget_le_scale_65536 st.2.2.2 hb

theorem next_invariant_physical (st : State) (p : ℕ × ℕ × ℕ)
    (hb : st.2.2.2 ≤ 65536) (hquarter : 4 * p.1 ≤ st.1 + 1)
    (hk : 2^p.2.1 * p.1 ≤ st.1 + 1) (hR : 1 ≤ p.2.2) (hR256 : p.2.2 ≤ 256)
    (hRL : p.2.2 ≤ p.1 + 1) (hRk : 292 ≤ p.2.2 * p.2.1 ∨ p.2.2 = p.1 + 1)
    (hi : StateInvariant st) : StateInvariant (next st p) := by
  have hE : stateBudget st ≤ 1 := stateBudget_le_one_65536 st hb
  have hv : ‖stateValue st‖ ≤ 4 := approximate_norm_le_four
    (normalizedProduct st.1) (stateValue st) (stateBudget st)
      (normalizedProduct_ne_zero st.1) (normalizedProduct_norm_bounds st.1).2 hi hE
  have ht := block_truncation_budget st.1 p.1 p.2.2 p.2.1 hR hR256 hRL hquarter hk hRk
  have hprod : 1 ≤ ‖normalizedProduct st.1 * block st.1 p.1 Complex.I‖ := by
    rw [← normalizedProduct_add]
    exact (normalizedProduct_norm_bounds (st.1 + p.1)).1
  have hr := relative_step (normalizedProduct st.1) (block st.1 p.1 Complex.I)
    (stateValue st) (embedPair (termSum st.1 p.1 p.2.2) / (D5NewtonData.scale : ℂ))
    (stateValue (next st p)) (stateBudget st) 4
    ((2 : ℝ)^29 / (D5NewtonData.scale : ℝ)) (2 / (D5NewtonData.scale : ℝ))
    (normalizedProduct_ne_zero st.1) hprod (by norm_num) hi hv ht (next_rounding st p)
  unfold StateInvariant
  rw [show (next st p).1 = st.1 + p.1 by rfl, normalizedProduct_add]
  apply hr.trans
  rw [next_budget]
  have hdelta : 4 * ((2 : ℝ)^29 / (D5NewtonData.scale : ℝ)) +
      2 / (D5NewtonData.scale : ℝ) ≤ (2 : ℝ)^32 / (D5NewtonData.scale : ℝ) := by
    calc
      _ = (4 * (2 : ℝ)^29 + 2) / (D5NewtonData.scale : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) scale_real_pos.le
  linarith


end D5Newton


/- Component PhysicalInterior -/

noncomputable section
namespace D5Newton
open D5NewtonData

theorem interior_state_distance_physical (st : State) (p : ℕ × ℕ × ℕ)
    (hL : 1 ≤ p.1) (hquarter : 4 * p.1 ≤ st.1 + 1)
    (hi : StateInvariant st) (t : ℕ) (ht : t < p.1) :
    ‖normalizedProduct (st.1 + t) - stateValue st‖ ≤
      2 * ((p.1 - 1 : ℕ) : ℝ) / ((st.1 + 2 - p.1 : ℕ) : ℝ) + 2 * stateBudget st := by
  have htN : t < st.1 + 1 := by omega
  have ha : p.1 - 1 < st.1 + 1 := by omega
  have hd : 0 < st.1 + 2 - p.1 := by omega
  have he : (p.1 - 1) + (st.1 + 2 - p.1) = st.1 + 1 := by omega
  have heR : ((p.1 - 1 : ℕ) : ℝ) + ((st.1 + 2 - p.1 : ℕ) : ℝ) =
      ((st.1 + 1 : ℕ) : ℝ) := by exact_mod_cast he
  let q : ℝ := ((p.1 - 1 : ℕ) : ℝ) / ((st.1 + 1 : ℕ) : ℝ)
  have hq : q < 1 := by
    apply (div_lt_one (by positivity : 0 < ((st.1 + 1 : ℕ) : ℝ))).mpr
    exact_mod_cast ha
  have hqt : (t : ℝ) / ((st.1 + 1 : ℕ) : ℝ) ≤ q :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show t ≤ p.1 - 1 by omega)) (by positivity)
  have hratio : q / (1 - q) =
      ((p.1 - 1 : ℕ) : ℝ) / ((st.1 + 2 - p.1 : ℕ) : ℝ) := by
    dsimp [q]
    rw [← heR]
    exact fraction_one_sub_identity _ _ (by positivity) (by exact_mod_cast hd)
  have hchange := normalizedProduct_change st.1 t htN
  have hchange' : ‖normalizedProduct (st.1 + t) - normalizedProduct st.1‖ ≤
      2 * ((p.1 - 1 : ℕ) : ℝ) / ((st.1 + 2 - p.1 : ℕ) : ℝ) := by
    calc
      _ ≤ 2 * (((t : ℝ) / ((st.1 + 1 : ℕ) : ℝ)) /
          (1 - (t : ℝ) / ((st.1 + 1 : ℕ) : ℝ))) := by simpa only [mul_div_assoc] using hchange
      _ ≤ 2 * (q / (1 - q)) := mul_le_mul_of_nonneg_left
        (fraction_one_sub_mono _ _ hqt hq) (by norm_num)
      _ = _ := by rw [hratio]; ring
  have herr := absolute_error_of_relative (normalizedProduct st.1) (stateValue st)
    (stateBudget st) (normalizedProduct_ne_zero st.1) (normalizedProduct_norm_bounds st.1).2
      (stateBudget_nonneg st) hi
  have hid : normalizedProduct (st.1 + t) - stateValue st =
      (normalizedProduct (st.1 + t) - normalizedProduct st.1) +
        (normalizedProduct st.1 - stateValue st) := by ring
  rw [hid]
  calc
    _ ≤ ‖normalizedProduct (st.1 + t) - normalizedProduct st.1‖ +
        ‖normalizedProduct st.1 - stateValue st‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hchange' (by simpa only [norm_sub_rev] using herr)

lemma safe_margin_physical (st : State) (p : ℕ × ℕ × ℕ)
    (hL : 1 ≤ p.1) (hquarter : 4 * p.1 ≤ st.1 + 1) (hs : safe st p.1 = true) :
    2 / ((2 : ℤ) ^ quotientBits st.1 : ℝ) +
      2 * ((p.1 - 1 : ℕ) : ℝ) / ((st.1 + 2 - p.1 : ℕ) : ℝ) + 2 * stateBudget st <
        (minRaw st : ℝ) / (D5NewtonData.scale : ℝ) := by
  have hdNat : 0 < st.1 + 2 - p.1 := by omega
  let c : ℝ := (minRaw st : ℝ)
  let e : ℝ := (errorRaw st.2.2.2 : ℝ)
  let a : ℝ := ((p.1 - 1 : ℕ) : ℝ)
  let d : ℝ := ((st.1 + 2 - p.1 : ℕ) : ℝ)
  let Q : ℝ := ((2 : ℤ) ^ quotientBits st.1 : ℝ)
  let S : ℝ := (D5NewtonData.scale : ℝ)
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast hdNat
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hS : 0 < S := scale_real_pos
  have hsafe := of_decide_eq_true hs
  have hsafeR : 2 * S * a * Q + 2 * S * d < (c - 2 * e) * d * Q := by
    dsimp only [c, e, a, d, Q, S, minRaw]
    exact_mod_cast hsafe
  have hid : c / S - 2 * a / d - 2 * e / S - 2 / Q =
      ((c - 2 * e) * d * Q - 2 * S * a * Q - 2 * S * d) / (S * d * Q) := by
    field_simp [ne_of_gt hS, ne_of_gt hd, ne_of_gt hQ] <;> ring
  have hnum : 0 < (c - 2 * e) * d * Q - 2 * S * a * Q - 2 * S * d := by
    nlinarith [hsafeR]
  have hpos : 0 < c / S - 2 * a / d - 2 * e / S - 2 / Q := by
    rw [hid]
    exact div_pos hnum (mul_pos (mul_pos hS hd) hQ)
  change 2 / Q + 2 * a / d + 2 * (e / S) < c / S
  rw [show 2 * (e / S) = 2 * e / S by ring]
  linarith only [hpos]

theorem interior_coordinate_bounds_physical (st : State) (p : ℕ × ℕ × ℕ)
    (hL : 1 ≤ p.1) (hquarter : 4 * p.1 ≤ st.1 + 1) (hs : safe st p.1 = true)
    (hi : StateInvariant st) (t : ℕ) (ht : t < p.1) :
    2 / ((2 : ℤ) ^ quotientBits st.1 : ℝ) < |(normalizedProduct (st.1 + t)).re| ∧
      2 / ((2 : ℤ) ^ quotientBits st.1 : ℝ) < |(normalizedProduct (st.1 + t)).im| := by
  have hm := safe_margin_physical st p hL hquarter hs
  obtain ⟨hx, hy⟩ := minRaw_coordinates st
  have hd := interior_state_distance_physical st p hL hquarter hi t ht
  obtain ⟨hr, him⟩ := coordinate_triangle (stateValue st) (normalizedProduct (st.1 + t))
  constructor <;> linarith


end D5Newton


/- Component Range230Computation -/

/- Same rounded Newton terms and scale, with an extended final index band
and a larger block-counter allowance. Research draft, not a certificate. -/
namespace D5Newton230Data
open D5NewtonData

abbrev State := D5NewtonData.State

def bandUpper (n : Nat) : Nat :=
  if n ≤ 2^18 then 2^18 else
  if n ≤ 2^34 then 2^34 else
  if n ≤ 2^65 then 2^65 else
  if n ≤ 2^128 then 2^128 else
  if n ≤ 2^144 then 2^144 else 2^230

def initialLength (st : State) : Nat :=
  let n := st.1
  let c := min st.2.1.natAbs st.2.2.1.natAbs
  max 1 (min ((n + 1) * c / (4 * 2^320) + 1)
    (min ((n + 1) / 4) (bandUpper n - n + 1)))

def parameters (st : State) : Nat × Nat × Nat :=
  let L := initialLength st
  let k := Nat.log2 ((st.1 + 1) / L)
  let R := min ((292 + k - 1) / k) (L + 1)
  (L, k, R)

def valid (st : State) (p : Nat × Nat × Nat) : Bool :=
  let n := st.1
  let L := p.1
  let k := p.2.1
  let R := p.2.2
  decide (1024 ≤ n ∧ n ≤ 2^230 ∧ st.2.2.2 < 65536 ∧
    1 ≤ L ∧ n + L ≤ bandUpper n + 1 ∧ 4 * L ≤ n + 1 ∧
    2 ≤ k ∧ 2^k * L ≤ n + 1 ∧ 1 ≤ R ∧ R ≤ 256 ∧
    R ≤ L + 1 ∧ (292 ≤ R * k ∨ R = L + 1)) && safe st L

def chunk : Nat → State → State → Bool
  | 0, st, dest => decide (st = dest)
  | fuel + 1, st, dest =>
    let p := parameters st
    if valid st p then chunk fuel (next st p) dest else false

structure CheckedPiece where
  fuel : Nat
  source : State
  dest : State
  verified : chunk fuel source dest = true

def chainCompatible : State → List CheckedPiece → Bool
  | _, [] => true
  | st, c :: cs => decide (c.source = st) && chainCompatible c.dest cs

def lastState : State → List CheckedPiece → State
  | st, [] => st
  | _, c :: cs => lastState c.dest cs

end D5Newton230Data


/- Component Range230Semantics -/


/- Draft extended-band semantics. No new range is proved until its arithmetic
quota and every closed piece have also passed the kernel. -/
noncomputable section
namespace D5Newton230
open D5Newton D5Newton230Data Arxiv.«2607.05739»

lemma valid_bounds (st : State) (p : ℕ × ℕ × ℕ) (hvalid : valid st p = true) :
    1024 ≤ st.1 ∧ st.1 ≤ 2^230 ∧ st.2.2.2 < 65536 ∧
    1 ≤ p.1 ∧ st.1 + p.1 ≤ bandUpper st.1 + 1 ∧ 4 * p.1 ≤ st.1 + 1 ∧
    2 ≤ p.2.1 ∧ 2^p.2.1 * p.1 ≤ st.1 + 1 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 256 ∧
    p.2.2 ≤ p.1 + 1 ∧ (292 ≤ p.2.2 * p.2.1 ∨ p.2.2 = p.1 + 1) := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hvalid).1

lemma valid_safe (st : State) (p : ℕ × ℕ × ℕ) (hvalid : valid st p = true) :
    D5NewtonData.safe st p.1 = true := (Bool.and_eq_true_iff.mp hvalid).2

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem next_invariant (st : State) (p : ℕ × ℕ × ℕ)
    (hvalid : valid st p = true) (hi : StateInvariant st) :
    StateInvariant (D5NewtonData.next st p) := by
  obtain ⟨_, _, hb, _, _, hquarter, _, hk, hR, hR256, hRL, hRk⟩ := valid_bounds st p hvalid
  exact next_invariant_physical st p (by omega) hquarter hk hR hR256 hRL hRk hi

def QuotaProperty : Prop :=
  ∀ (st : State) (p : ℕ × ℕ × ℕ), valid st p = true →
    ∀ n : ℕ, st.1 ≤ n → n < st.1 + p.1 →
      ∀ m : ℤ, B n = A n * m → (2 : ℤ) ^ D5NewtonData.quotientBits st.1 ≤ |m|

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem noninteger_in_block (quota : QuotaProperty) (st : State) (p : ℕ × ℕ × ℕ)
    (hvalid : valid st p = true) (hi : StateInvariant st) (n : ℕ)
    (hnlo : st.1 ≤ n) (hnhi : n < st.1 + p.1) : ¬IsIntegerValue n := by
  obtain ⟨_, _, _, hL, _, hquarter, _, _, _, _, _, _⟩ := valid_bounds st p hvalid
  have ht : n - st.1 < p.1 := by omega
  have he : st.1 + (n - st.1) = n := by omega
  obtain ⟨hre, him⟩ := interior_coordinate_bounds_physical st p hL hquarter
    (valid_safe st p hvalid) hi (n - st.1) ht
  rw [he] at hre him
  apply noninteger_of_coordinate_bounds n
    (((2 : ℤ) ^ D5NewtonData.quotientBits st.1) : ℝ) (by positivity) _ hre him
  intro m hm
  exact_mod_cast quota st p hvalid n hnlo hnhi m hm

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem chunk_sound (quota : QuotaProperty) (fuel : ℕ) (st dest : State)
    (hc : chunk fuel st dest = true) (hi : StateInvariant st) :
    StateInvariant dest ∧
      ∀ n : ℕ, st.1 ≤ n → n < dest.1 → ¬IsIntegerValue n := by
  induction fuel generalizing st dest with
  | zero =>
    have he : st = dest := of_decide_eq_true hc
    subst dest
    refine ⟨hi, ?_⟩
    intro n hnlo hnhi
    omega
  | succ fuel ih =>
    change (if valid st (parameters st) then
      chunk fuel (D5NewtonData.next st (parameters st)) dest else false) = true at hc
    split_ifs at hc with hv
    · have hnInv := next_invariant st (parameters st) hv hi
      obtain ⟨hend, htail⟩ := ih (D5NewtonData.next st (parameters st)) dest hc hnInv
      refine ⟨hend, ?_⟩
      intro n hnlo hnhi
      by_cases hlocal : n < st.1 + (parameters st).1
      · exact noninteger_in_block quota st (parameters st) hv hi n hnlo hlocal
      · apply htail n _ hnhi
        change st.1 + (parameters st).1 ≤ n
        omega

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem chain_sound (quota : QuotaProperty) (pieces : List CheckedPiece)
    (st : State) (hc : chainCompatible st pieces = true) (hi : StateInvariant st) :
    StateInvariant (lastState st pieces) ∧
      ∀ n : ℕ, st.1 ≤ n → n < (lastState st pieces).1 → ¬IsIntegerValue n := by
  induction pieces generalizing st with
  | nil =>
    refine ⟨hi, ?_⟩
    intro n hnlo hnhi
    change n < st.1 at hnhi
    omega
  | cons c cs ih =>
    change (decide (c.source = st) && chainCompatible c.dest cs) = true at hc
    obtain ⟨hsource, hcs⟩ := Bool.and_eq_true_iff.mp hc
    have hs : c.source = st := of_decide_eq_true hsource
    have hsourceInv : StateInvariant c.source := by simpa only [hs] using hi
    obtain ⟨hdest, hpart⟩ := chunk_sound quota c.fuel c.source c.dest c.verified hsourceInv
    obtain ⟨hlast, htail⟩ := ih c.dest hcs hdest
    refine ⟨hlast, ?_⟩
    intro n hnlo hnhi
    by_cases hlocal : n < c.dest.1
    · exact hpart n (by simpa only [hs] using hnlo) hlocal
    · exact htail n (by omega) hnhi

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem finite_from_checked_chain (quota : QuotaProperty) (cap : ℕ)
    (pieces : List CheckedPiece) (hc : chainCompatible seed pieces = true)
    (hfinal : cap < (lastState seed pieces).1) :
    ∀ n : ℕ, 1024 ≤ n → n ≤ cap → ¬IsIntegerValue n := by
  have h := (chain_sound quota pieces seed hc seed_invariant).2
  intro n hn hcap
  exact h n hn (hcap.trans_lt hfinal)

end D5Newton230


/- Component PrimeArithmetic -/



/- Independent finite witnesses. Public Mathlib Lucas criterion is by Bolton Bailey;
modular reduction proof generation is from Mathlib's reduce_mod_char tactic.
No private lemma from any reduction is referenced or copied. -/
namespace D5ArctanPhase

def d5serial_lucas_from_factors : PLift (∀ (p g : ℕ) (fs : List ℕ) (_hprod : fs.prod= p-1)
    (_hprime : ∀ q ∈ fs, q.Prime)
    (_hfull : (g:ZMod p)^(p-1)=1)
    (_htest : ∀ q ∈ fs, (g:ZMod p)^((p-1)/q)≠1),
  p.Prime) := ⟨by
  intro p g fs hprod hprime hfull htest
  apply lucas_primality p (g:ZMod p) hfull
  intro q hq hd
  apply htest q
  exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun t ht => Nat.prime_iff.mp (hprime t ht)) (by simpa only [hprod] using hd)
⟩

structure d5cert_lucas_from_factors : Prop where
  down :
    ∀ (p g : ℕ) (fs : List ℕ) (_hprod : fs.prod= p-1)
        (_hprime : ∀ q ∈ fs, q.Prime)
        (_hfull : (g:ZMod p)^(p-1)=1)
        (_htest : ∀ q ∈ fs, (g:ZMod p)^((p-1)/q)≠1),
      p.Prime

theorem d5checked_lucas_from_factors : d5cert_lucas_from_factors := ⟨d5serial_lucas_from_factors.down⟩

lemma lucas_from_factors (p g : ℕ) (fs : List ℕ) (hprod : fs.prod= p-1)
    (hprime : ∀ q ∈ fs, q.Prime)
    (hfull : (g:ZMod p)^(p-1)=1)
    (htest : ∀ q ∈ fs, (g:ZMod p)^((p-1)/q)≠1) : p.Prime := by
  exact @d5cert_lucas_from_factors.down d5checked_lucas_from_factors p g fs hprod hprime hfull htest

def d5serial_mul_dvd_via_bezout : PLift (∀ (p q u v z : ℤ) (_hb : u*p+v*q=1)
    (_hp : p ∣ z) (_hq : q ∣ z),
  p*q ∣ z) := ⟨by
  intro p q u v z hb hp hq
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb'⟩ := hq
  refine ⟨u*b+v*a,?_⟩
  linear_combination -z*hb+u*p*hb'+v*q*ha
⟩

structure d5cert_mul_dvd_via_bezout : Prop where
  down :
    ∀ (p q u v z : ℤ) (_hb : u*p+v*q=1)
        (_hp : p ∣ z) (_hq : q ∣ z),
      p*q ∣ z

theorem d5checked_mul_dvd_via_bezout : d5cert_mul_dvd_via_bezout := ⟨d5serial_mul_dvd_via_bezout.down⟩

lemma mul_dvd_via_bezout (p q u v z : ℤ) (hb : u*p+v*q=1)
    (hp : p ∣ z) (hq : q ∣ z) : p*q ∣ z := by
  exact @d5cert_mul_dvd_via_bezout.down d5checked_mul_dvd_via_bezout p q u v z hb hp hq

def d5serial_residue_min_abs : PLift (∀ (M R L m : ℤ) (_hL : 0 ≤ L) (_hlo : L ≤ R)
    (_hhi : L ≤ M-R) (_hd : M ∣ m-R),
  L ≤ |m|) := ⟨by
  intro M R L m hL hlo hhi hd
  have hM : 0 ≤ M := by linarith
  obtain ⟨k,hk⟩ := hd
  by_cases h : 0 ≤ k
  · have hm : R ≤ m := by nlinarith only [hk,mul_nonneg hM h]
    exact hlo.trans (hm.trans (le_abs_self m))
  · have hk' : k ≤ -1 := by omega
    have hm : m ≤ R-M := by nlinarith only [hk,mul_nonneg hM (show 0 ≤ -1-k by omega)]
    exact hhi.trans ((by linarith : M-R ≤ -m).trans (neg_le_abs m))
⟩

structure d5cert_residue_min_abs : Prop where
  down :
    ∀ (M R L m : ℤ) (_hL : 0 ≤ L) (_hlo : L ≤ R)
        (_hhi : L ≤ M-R) (_hd : M ∣ m-R),
      L ≤ |m|

theorem d5checked_residue_min_abs : d5cert_residue_min_abs := ⟨d5serial_residue_min_abs.down⟩

lemma residue_min_abs (M R L m : ℤ) (hL : 0 ≤ L) (hlo : L ≤ R)
    (hhi : L ≤ M-R) (hd : M ∣ m-R) : L ≤ |m| := by
  exact @d5cert_residue_min_abs.down d5checked_residue_min_abs M R L m hL hlo hhi hd

def d5serial_crt_min_abs : PLift (∀ (p q a b R L u v m : ℤ) (_hb : u*p+v*q=1)
    (_hR1 : p ∣ R-a) (_hR2 : q ∣ R-b) (_hL : 0 ≤ L)
    (_hlo : L ≤ R) (_hhi : L ≤ p*q-R)
    (_h1 : p ∣ m-a) (_h2 : q ∣ m-b),
  L ≤ |m|) := ⟨by
  intro p q a b R L u v m hb hR1 hR2 hL hlo hhi h1 h2
  have hp : p ∣ m-R := by
    obtain ⟨x,hx⟩ := h1
    obtain ⟨y,hy⟩ := hR1
    exact ⟨x-y,by linear_combination hx-hy⟩
  have hq : q ∣ m-R := by
    obtain ⟨x,hx⟩ := h2
    obtain ⟨y,hy⟩ := hR2
    exact ⟨x-y,by linear_combination hx-hy⟩
  exact residue_min_abs _ _ _ _ hL hlo hhi
    (mul_dvd_via_bezout p q u v (m-R) hb hp hq)
⟩

structure d5cert_crt_min_abs : Prop where
  down :
    ∀ (p q a b R L u v m : ℤ) (_hb : u*p+v*q=1)
        (_hR1 : p ∣ R-a) (_hR2 : q ∣ R-b) (_hL : 0 ≤ L)
        (_hlo : L ≤ R) (_hhi : L ≤ p*q-R)
        (_h1 : p ∣ m-a) (_h2 : q ∣ m-b),
      L ≤ |m|

theorem d5checked_crt_min_abs : d5cert_crt_min_abs := ⟨d5serial_crt_min_abs.down⟩

lemma crt_min_abs (p q a b R L u v m : ℤ) (hb : u*p+v*q=1)
    (hR1 : p ∣ R-a) (hR2 : q ∣ R-b) (hL : 0 ≤ L)
    (hlo : L ≤ R) (hhi : L ≤ p*q-R)
    (h1 : p ∣ m-a) (h2 : q ∣ m-b) : L ≤ |m| := by
  exact @d5cert_crt_min_abs.down d5checked_crt_min_abs p q a b R L u v m hb hR1 hR2 hL hlo hhi h1 h2


set_option maxHeartbeats 4000000 in
def d5serial_prime_0_0 : PLift (Nat.Prime 614657) := ⟨by
  apply lucas_from_factors 614657 3 (List.replicate 8 2 ++ List.replicate 4 7)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_0_0 : Prop where
  down :
    Nat.Prime 614657

theorem d5checked_prime_0_0 : d5cert_prime_0_0 := ⟨d5serial_prime_0_0.down⟩

theorem prime_0_0 : Nat.Prime 614657 := by
  exact @d5cert_prime_0_0.down d5checked_prime_0_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_0_1 : PLift (Nat.Prime 665857) := ⟨by
  apply lucas_from_factors 665857 5 (List.replicate 8 2 ++ List.replicate 2 3 ++ List.replicate 2 17)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_0_1 : Prop where
  down :
    Nat.Prime 665857

theorem d5checked_prime_0_1 : d5cert_prime_0_1 := ⟨d5serial_prime_0_1.down⟩

theorem prime_0_1 : Nat.Prime 665857 := by
  exact @d5cert_prime_0_1.down d5checked_prime_0_1

def d5serial_crt_bound_0 : PLift (∀ (m : ℤ) (_h1 : (614657:ℤ) ∣ m-784)
    (_h2 : (665857:ℤ) ∣ m-816),
  (2:ℤ)^32 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 614657 665857 784 816 49368636367 ((2:ℤ)^32) 23318 (-21525) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_0 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (614657:ℤ) ∣ m-784)
        (_h2 : (665857:ℤ) ∣ m-816),
      (2:ℤ)^32 ≤ |m|

theorem d5checked_crt_bound_0 : d5cert_crt_bound_0 := ⟨d5serial_crt_bound_0.down⟩

theorem crt_bound_0 (m : ℤ) (h1 : (614657:ℤ) ∣ m-784)
    (h2 : (665857:ℤ) ∣ m-816) : (2:ℤ)^32 ≤ |m| := by
  exact @d5cert_crt_bound_0.down d5checked_crt_bound_0 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_1_0 : PLift (Nat.Prime 53794308097) := ⟨by
  apply lucas_from_factors 53794308097 10 (List.replicate 18 2 ++ List.replicate 2 3 ++ List.replicate 2 151)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_1_0 : Prop where
  down :
    Nat.Prime 53794308097

theorem d5checked_prime_1_0 : d5cert_prime_1_0 := ⟨d5serial_prime_1_0.down⟩

theorem prime_1_0 : Nat.Prime 53794308097 := by
  exact @d5cert_prime_1_0.down d5checked_prime_1_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_1_1 : PLift (Nat.Prime 64751927297) := ⟨by
  apply lucas_from_factors 64751927297 5 (List.replicate 18 2 ++ List.replicate 2 7 ++ List.replicate 2 71)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_1_1 : Prop where
  down :
    Nat.Prime 64751927297

theorem d5checked_prime_1_1 : d5cert_prime_1_1 := ⟨d5serial_prime_1_1.down⟩

theorem prime_1_1 : Nat.Prime 64751927297 := by
  exact @d5cert_prime_1_1.down d5checked_prime_1_1

def d5serial_crt_bound_1 : PLift (∀ (m : ℤ) (_h1 : (53794308097:ℤ) ∣ m-231936)
    (_h2 : (64751927297:ℤ) ∣ m-254464),
  (2:ℤ)^64 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 53794308097 64751927297 231936 254464 1598651703805290092462 ((2:ℤ)^64) 60574033812 (-50323416979) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_1 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (53794308097:ℤ) ∣ m-231936)
        (_h2 : (64751927297:ℤ) ∣ m-254464),
      (2:ℤ)^64 ≤ |m|

theorem d5checked_crt_bound_1 : d5cert_crt_bound_1 := ⟨d5serial_crt_bound_1.down⟩

theorem crt_bound_1 (m : ℤ) (h1 : (53794308097:ℤ) ∣ m-231936)
    (h2 : (64751927297:ℤ) ∣ m-254464) : (2:ℤ)^64 ≤ |m| := by
  exact @d5cert_crt_bound_1.down d5checked_crt_bound_1 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_2_0 : PLift (Nat.Prime 254031166481367040001) := ⟨by
  apply lucas_from_factors 254031166481367040001 3 (List.replicate 50 2 ++ List.replicate 4 5 ++ List.replicate 2 19)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_2_0 : Prop where
  down :
    Nat.Prime 254031166481367040001

theorem d5checked_prime_2_0 : d5cert_prime_2_0 := ⟨d5serial_prime_2_0.down⟩

theorem prime_2_0 : Nat.Prime 254031166481367040001 := by
  exact @d5cert_prime_2_0.down d5checked_prime_2_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_2_1 : PLift (Nat.Prime 278107410089289711617) := ⟨by
  apply lucas_from_factors 278107410089289711617 3 (List.replicate 50 2 ++ List.replicate 2 7 ++ List.replicate 2 71)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_2_1 : Prop where
  down :
    Nat.Prime 278107410089289711617

theorem d5checked_prime_2_1 : d5cert_prime_2_1 := ⟨d5serial_prime_2_1.down⟩

theorem prime_2_1 : Nat.Prime 278107410089289711617 := by
  exact @d5cert_prime_2_1.down d5checked_prime_2_1

def d5serial_crt_bound_2 : PLift (∀ (m : ℤ) (_h1 : (254031166481367040001:ℤ) ∣ m-15938355200)
    (_h2 : (278107410089289711617:ℤ) ∣ m-16676552704),
  (2:ℤ)^100 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 254031166481367040001 278107410089289711617 15938355200 16676552704 13664418274711087450310832561928655696597 ((2:ℤ)^100) 225136427986143574544 (-205645974698790910479) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_2 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (254031166481367040001:ℤ) ∣ m-15938355200)
        (_h2 : (278107410089289711617:ℤ) ∣ m-16676552704),
      (2:ℤ)^100 ≤ |m|

theorem d5checked_crt_bound_2 : d5cert_crt_bound_2 := ⟨d5serial_crt_bound_2.down⟩

theorem crt_bound_2 (m : ℤ) (h1 : (254031166481367040001:ℤ) ∣ m-15938355200)
    (h2 : (278107410089289711617:ℤ) ∣ m-16676552704) : (2:ℤ)^100 ≤ |m| := by
  exact @d5cert_crt_bound_2.down d5checked_crt_bound_2 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_3_0 : PLift (Nat.Prime 894243326461160688323664730299931033601) := ⟨by
  apply lucas_from_factors 894243326461160688323664730299931033601 3 (List.replicate 112 2 ++ List.replicate 2 5 ++ List.replicate 2 83)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_3_0 : Prop where
  down :
    Nat.Prime 894243326461160688323664730299931033601

theorem d5checked_prime_3_0 : d5cert_prime_3_0 := ⟨d5serial_prime_3_0.down⟩

theorem prime_3_0 : Nat.Prime 894243326461160688323664730299931033601 := by
  exact @d5cert_prime_3_0.down d5checked_prime_3_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_3_1 : PLift (Nat.Prime 1251764118952434779513760585544709963777) := ⟨by
  apply lucas_from_factors 1251764118952434779513760585544709963777 3 (List.replicate 112 2 ++ List.replicate 2 491)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_3_1 : Prop where
  down :
    Nat.Prime 1251764118952434779513760585544709963777

theorem d5checked_prime_3_1 : d5cert_prime_3_1 := ⟨d5serial_prime_3_1.down⟩

theorem prime_3_1 : Nat.Prime 1251764118952434779513760585544709963777 := by
  exact @d5cert_prime_3_1.down d5checked_prime_3_1

def d5serial_crt_bound_3 : PLift (∀ (m : ℤ) (_h1 : (894243326461160688323664730299931033601:ℤ) ∣ m-29903901525740093440)
    (_h2 : (1251764118952434779513760585544709963777:ℤ) ∣ m-35380278672622616576),
  (2:ℤ)^160 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 894243326461160688323664730299931033601 1251764118952434779513760585544709963777 29903901525740093440 35380278672622616576 894516951220713581253010664887375986862209378880568525299932975312348861121634 ((2:ℤ)^160) 235296604385984712316233926726867390807 (-168092706145968438320163712737771688278) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_3 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (894243326461160688323664730299931033601:ℤ) ∣ m-29903901525740093440)
        (_h2 : (1251764118952434779513760585544709963777:ℤ) ∣ m-35380278672622616576),
      (2:ℤ)^160 ≤ |m|

theorem d5checked_crt_bound_3 : d5cert_crt_bound_3 := ⟨d5serial_crt_bound_3.down⟩

theorem crt_bound_3 (m : ℤ) (h1 : (894243326461160688323664730299931033601:ℤ) ∣ m-29903901525740093440)
    (h2 : (1251764118952434779513760585544709963777:ℤ) ∣ m-35380278672622616576) : (2:ℤ)^160 ≤ |m| := by
  exact @d5cert_crt_bound_3.down d5checked_crt_bound_3 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_4_0 : PLift (Nat.Prime 52614058943912505055332653977786188707613571547137) := ⟨by
  apply lucas_from_factors 52614058943912505055332653977786188707613571547137 5 (List.replicate 162 2 ++ List.replicate 2 3)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_4_0 : Prop where
  down :
    Nat.Prime 52614058943912505055332653977786188707613571547137

theorem d5checked_prime_4_0 : d5cert_prime_4_0 := ⟨d5serial_prime_4_0.down⟩

theorem prime_4_0 : Nat.Prime 52614058943912505055332653977786188707613571547137 := by
  exact @d5cert_prime_4_0.down d5checked_prime_4_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_4_1 : PLift (Nat.Prime 6366301132213413111695251131312128833621242157203457) := ⟨by
  apply lucas_from_factors 6366301132213413111695251131312128833621242157203457 7 (List.replicate 162 2 ++ List.replicate 2 3 ++ List.replicate 2 11)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_4_1 : Prop where
  down :
    Nat.Prime 6366301132213413111695251131312128833621242157203457

theorem d5checked_prime_4_1 : d5cert_prime_4_1 := ⟨d5serial_prime_4_1.down⟩

theorem prime_4_1 : Nat.Prime 6366301132213413111695251131312128833621242157203457 := by
  exact @d5cert_prime_4_1.down d5checked_prime_4_1

def d5serial_crt_bound_4 : PLift (∀ (m : ℤ) (_h1 : (52614058943912505055332653977786188707613571547137:ℤ) ∣ m-7253554917687775048237056)
    (_h2 : (6366301132213413111695251131312128833621242157203457:ℤ) ∣ m-79789104094565525530607616),
  (2:ℤ)^200 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 52614058943912505055332653977786188707613571547137 6366301132213413111695251131312128833621242157203457 7253554917687775048237056 79789104094565525530607616 3848192907087321069832421956618076527472259927395178484355862679255443832832 ((2:ℤ)^200) 2493467943450253468747306693097250459834986511571355 (-20607173086365731146671956141299590577148648855962) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_4 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (52614058943912505055332653977786188707613571547137:ℤ) ∣ m-7253554917687775048237056)
        (_h2 : (6366301132213413111695251131312128833621242157203457:ℤ) ∣ m-79789104094565525530607616),
      (2:ℤ)^200 ≤ |m|

theorem d5checked_crt_bound_4 : d5cert_crt_bound_4 := ⟨d5serial_crt_bound_4.down⟩

theorem crt_bound_4 (m : ℤ) (h1 : (52614058943912505055332653977786188707613571547137:ℤ) ∣ m-7253554917687775048237056)
    (h2 : (6366301132213413111695251131312128833621242157203457:ℤ) ∣ m-79789104094565525530607616) : (2:ℤ)^200 ≤ |m| := by
  exact @d5cert_crt_bound_4.down d5checked_crt_bound_4 m h1 h2

set_option maxHeartbeats 4000000 in
def d5serial_prime_5_0 : PLift (Nat.Prime 3043525229221302695569831000058075494016068257075869315249587250790401) := ⟨by
  apply lucas_from_factors 3043525229221302695569831000058075494016068257075869315249587250790401 3 (List.replicate 218 2 ++ List.replicate 2 5 ++ List.replicate 2 17)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_5_0 : Prop where
  down :
    Nat.Prime 3043525229221302695569831000058075494016068257075869315249587250790401

theorem d5checked_prime_5_0 : d5cert_prime_5_0 := ⟨d5serial_prime_5_0.down⟩

theorem prime_5_0 : Nat.Prime 3043525229221302695569831000058075494016068257075869315249587250790401 := by
  exact @d5cert_prime_5_0.down d5checked_prime_5_0

set_option maxHeartbeats 4000000 in
def d5serial_prime_5_1 : PLift (Nat.Prime 3225188932349563842623739597812406989766162296641816532163273687040001) := ⟨by
  apply lucas_from_factors 3225188932349563842623739597812406989766162296641816532163273687040001 3 (List.replicate 216 2 ++ List.replicate 4 5 ++ List.replicate 2 7)
  · decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  · reduce_mod_char <;> decide +kernel
  · intro q hq
    simp only [List.mem_append,List.mem_replicate,or_assoc] at hq
    norm_num at hq
    rcases hq with rfl | rfl | rfl <;> (reduce_mod_char <;> decide +kernel)
⟩

structure d5cert_prime_5_1 : Prop where
  down :
    Nat.Prime 3225188932349563842623739597812406989766162296641816532163273687040001

theorem d5checked_prime_5_1 : d5cert_prime_5_1 := ⟨d5serial_prime_5_1.down⟩

theorem prime_5_1 : Nat.Prime 3225188932349563842623739597812406989766162296641816532163273687040001 := by
  exact @d5cert_prime_5_1.down d5checked_prime_5_1

def d5serial_crt_bound_5 : PLift (∀ (m : ℤ) (_h1 : (3043525229221302695569831000058075494016068257075869315249587250790401:ℤ) ∣ m-55168154121932543553136523497963520)
    (_h2 : (3225188932349563842623739597812406989766162296641816532163273687040001:ℤ) ∣ m-56790746890224677187052303600844800),
  (2:ℤ)^256 ≤ |m|) := ⟨by
  intro m h1 h2
  apply crt_min_abs 3043525229221302695569831000058075494016068257075869315249587250790401 3225188932349563842623739597812406989766162296641816532163273687040001 55168154121932543553136523497963520 56790746890224677187052303600844800 9673683828312501548555488339826863008169855584781876669797046652345333551123849719582766533465277485207783576515924658815497272161420242292 ((2:ℤ)^256) 607644291602091738465342243066105664738552316758603114755399390311902 (-573417796809810652788518884068912774234911410753424653597748322612701) m
  all_goals first | exact h1 | exact h2 | decide +kernel
⟩

structure d5cert_crt_bound_5 : Prop where
  down :
    ∀ (m : ℤ) (_h1 : (3043525229221302695569831000058075494016068257075869315249587250790401:ℤ) ∣ m-55168154121932543553136523497963520)
        (_h2 : (3225188932349563842623739597812406989766162296641816532163273687040001:ℤ) ∣ m-56790746890224677187052303600844800),
      (2:ℤ)^256 ≤ |m|

theorem d5checked_crt_bound_5 : d5cert_crt_bound_5 := ⟨d5serial_crt_bound_5.down⟩

theorem crt_bound_5 (m : ℤ) (h1 : (3043525229221302695569831000058075494016068257075869315249587250790401:ℤ) ∣ m-55168154121932543553136523497963520)
    (h2 : (3225188932349563842623739597812406989766162296641816532163273687040001:ℤ) ∣ m-56790746890224677187052303600844800) : (2:ℤ)^256 ≤ |m| := by
  exact @d5cert_crt_bound_5.down d5checked_crt_bound_5 m h1 h2

end D5ArctanPhase


namespace D5ArctanPhase
open Arxiv.«2607.05739»
def SignedResidueProperty : Prop := ∀ {n p k : ℕ}, p.Prime → 1 ≤ k → k ≤ n →
  n+k< p → p ∣ 1+k^2 → ∀ {m : ℤ}, B n= A n*m → (m:ZMod p)=(k:ZMod p)
end D5ArctanPhase



/- Component Range230Quota -/

/- Same twelve already proved primes, with their actual size hypotheses
rechecked at the larger final cap. Draft until complete kernel validation. -/
namespace D5Newton230
open D5Newton230Data D5ArctanPhase Arxiv.«2607.05739»

lemma integer_congruence_iff (p : ℕ) (m : ℤ) (a : ℕ) :
    (m : ZMod p) = (a : ZMod p) ↔ (p : ℤ) ∣ m - (a : ℤ) := by
  constructor
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (m - (a : ℤ)) p).mp
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] using h
  · intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - (a : ℤ)) p).mpr h
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] using hz

theorem quotient_lower_0 (residue : SignedResidueProperty) (n : ℕ) (hnlo : 1024 ≤ n) (hnhi : n ≤ 262144)
    (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^32 ≤ |m| := by
  apply crt_bound_0 m
  · apply (integer_congruence_iff 614657 m 784).mp
    exact residue prime_0_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
  · apply (integer_congruence_iff 665857 m 816).mp
    exact residue prime_0_1 (by decide) (by omega) (by omega) (by decide +kernel) hm

theorem quotient_lower_1 (residue : SignedResidueProperty) (n : ℕ) (hnlo : 262144 ≤ n) (hnhi : n ≤ 17179869184)
    (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^64 ≤ |m| := by
  apply crt_bound_1 m
  · apply (integer_congruence_iff 53794308097 m 231936).mp
    exact residue prime_1_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
  · apply (integer_congruence_iff 64751927297 m 254464).mp
    exact residue prime_1_1 (by decide) (by omega) (by omega) (by decide +kernel) hm

theorem quotient_lower_2 (residue : SignedResidueProperty) (n : ℕ) (hnlo : 17179869184 ≤ n) (hnhi : n ≤ 36893488147419103232)
    (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^100 ≤ |m| := by
  apply crt_bound_2 m
  · apply (integer_congruence_iff 254031166481367040001 m 15938355200).mp
    exact residue prime_2_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
  · apply (integer_congruence_iff 278107410089289711617 m 16676552704).mp
    exact residue prime_2_1 (by decide) (by omega) (by omega) (by decide +kernel) hm

theorem quotient_lower_3 (residue : SignedResidueProperty) (n : ℕ) (hnlo : 36893488147419103232 ≤ n) (hnhi : n ≤ 340282366920938463463374607431768211456)
    (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^160 ≤ |m| := by
  apply crt_bound_3 m
  · apply (integer_congruence_iff 894243326461160688323664730299931033601 m 29903901525740093440).mp
    exact residue prime_3_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
  · apply (integer_congruence_iff 1251764118952434779513760585544709963777 m 35380278672622616576).mp
    exact residue prime_3_1 (by decide) (by omega) (by omega) (by decide +kernel) hm

theorem quotient_lower_4 (residue : SignedResidueProperty) (n : ℕ) (hnlo : 340282366920938463463374607431768211456 ≤ n) (hnhi : n ≤ 22300745198530623141535718272648361505980416)
    (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^200 ≤ |m| := by
  apply crt_bound_4 m
  · apply (integer_congruence_iff 52614058943912505055332653977786188707613571547137 m 7253554917687775048237056).mp
    exact residue prime_4_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
  · apply (integer_congruence_iff 6366301132213413111695251131312128833621242157203457 m 79789104094565525530607616).mp
    exact residue prime_4_1 (by decide) (by omega) (by omega) (by decide +kernel) hm

theorem quotient_lower_5 (residue : SignedResidueProperty) (n : ℕ) (hnlo : 22300745198530623141535718272648361505980416 ≤ n) (hnhi : n ≤ 2^230)
    (m : ℤ) (hm : B n= A n*m) : (2:ℤ)^256 ≤ |m| := by
  apply crt_bound_5 m
  · apply (integer_congruence_iff 3043525229221302695569831000058075494016068257075869315249587250790401 m 55168154121932543553136523497963520).mp
    exact residue prime_5_0 (by decide) (by omega) (by omega) (by decide +kernel) hm
  · apply (integer_congruence_iff 3225188932349563842623739597812406989766162296641816532163273687040001 m 56790746890224677187052303600844800).mp
    exact residue prime_5_1 (by decide) (by omega) (by omega) (by decide +kernel) hm

theorem all_quotient_bounds (residue : SignedResidueProperty) (n : ℕ)
    (hn : 1024 ≤ n) (hcap : n ≤ 2^230) (m : ℤ) (hm : B n = A n * m) :
    (2 : ℤ) ^ D5NewtonData.quotientBits n ≤ |m| := by
  unfold D5NewtonData.quotientBits
  split_ifs with h0 h1 h2 h3 h4
  · exact quotient_lower_0 residue n hn h0 m hm
  · exact quotient_lower_1 residue n (by omega) h1 m hm
  · exact quotient_lower_2 residue n (by omega) h2 m hm
  · exact quotient_lower_3 residue n (by omega) h3 m hm
  · exact quotient_lower_4 residue n (by omega) h4 m hm
  · exact quotient_lower_5 residue n (by omega) hcap m hm

lemma bandUpper_le_cap (N : ℕ) : bandUpper N ≤ 2^230 := by
  unfold bandUpper
  split_ifs <;> decide +kernel

lemma band_selector_eq (N n : ℕ) (hlo : N ≤ n) (hhi : n ≤ bandUpper N) :
    D5NewtonData.quotientBits n = D5NewtonData.quotientBits N := by
  unfold bandUpper at hhi
  unfold D5NewtonData.quotientBits
  split_ifs at * <;> omega

theorem quota_from_signed (residue : SignedResidueProperty) : QuotaProperty := by
  intro st p hvalid n hnlo hnhi m hm
  obtain ⟨hN, _hcap, _hb, _hL, hband, _hquarter, _hk2, _hk, _hR, _hR256, _hRL, _hRk⟩ :=
    valid_bounds st p hvalid
  have hnband : n ≤ bandUpper st.1 := by omega
  have hn : 1024 ≤ n := hN.trans hnlo
  have hncap : n ≤ 2^230 := hnband.trans (bandUpper_le_cap st.1)
  rw [← band_selector_eq st.1 n hnlo hnband]
  exact all_quotient_bounds residue n hn hncap m hm


end D5Newton230


/- Component Prefix -/

noncomputable section


/- Independently check the short prefix with exact Gaussian coordinates.
This avoids the rounded-coordinate window theorem for the small prefix only.
Research module: the definitions imported above exactly match the public ones.
-/
namespace D5ArctanExact
open Arxiv.«2607.05739»

def step (k : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1-(k:ℤ)*z.2,(k:ℤ)*z.1+z.2)

def good (z : ℤ × ℤ) : Bool := decide (¬z.1∣z.2)

def scan : ℕ → ℕ → (ℤ × ℤ) → Bool
  | _,0,_ => true
  | a,c+1,z =>
    let next := step (a+1) z
    good next && scan (a+1) c next

def d5serial_scan_sound : PLift (∀ (w : ℕ → ℤ × ℤ) (_ws : ∀ j, w (j+1)= step (j+1) (w j))
    {a c : ℕ} {z : ℤ × ℤ} (_ha : w a= z) (_hc : scan a c z= true),
  ∀ n, a< n → n ≤ a+c → good (w n)= true) := ⟨by
  intro w ws a c z ha hc
  induction c generalizing a z with
  | zero =>
    intro n hn hle
    omega
  | succ c ih =>
    have hh : good (step (a+1) z)= true ∧ scan (a+1) c (step (a+1) z)= true :=
      Bool.and_eq_true_iff.mp hc
    have hnext : w (a+1)= step (a+1) z := by rw [ws,ha]
    have hall := ih hnext hh.2
    intro n hn hle
    by_cases h : n= a+1
    · rw [h,hnext]
      exact hh.1
    · exact hall n (by omega) (by omega)
⟩

structure d5cert_scan_sound : Prop where
  down :
    ∀ (w : ℕ → ℤ × ℤ) (_ws : ∀ j, w (j+1)= step (j+1) (w j))
        {a c : ℕ} {z : ℤ × ℤ} (_ha : w a= z) (_hc : scan a c z= true),
      ∀ n, a< n → n ≤ a+c → good (w n)= true

theorem d5checked_scan_sound : d5cert_scan_sound := ⟨d5serial_scan_sound.down⟩

lemma scan_sound (w : ℕ → ℤ × ℤ) (ws : ∀ j, w (j+1)= step (j+1) (w j))
    {a c : ℕ} {z : ℤ × ℤ} (ha : w a= z) (hc : scan a c z= true) : ∀ n, a< n → n ≤ a+c → good (w n)= true := by
  exact @d5cert_scan_sound.down d5checked_scan_sound w ws a c z ha hc

def coords (n : ℕ) : ℤ × ℤ := (A n,B n)

def d5serial_coords_step : PLift (∀ (n : ℕ),
  coords (n+1)= step (n+1) (coords n)) := ⟨by
  intro n
  have h := D5ArctanPhase.canonical_recurrences n
  apply Prod.ext
  · change A (n+1)= A n-((n+1:ℕ):ℤ)*B n
    simpa only [Nat.cast_succ] using h.1
  · change B (n+1)=((n+1:ℕ):ℤ)*A n+B n
    simpa only [Nat.cast_succ] using h.2
⟩

structure d5cert_coords_step : Prop where
  down :
    ∀ (n : ℕ),
      coords (n+1)= step (n+1) (coords n)

theorem d5checked_coords_step : d5cert_coords_step := ⟨d5serial_coords_step.down⟩

lemma coords_step (n : ℕ) : coords (n+1)= step (n+1) (coords n) := by
  exact @d5cert_coords_step.down d5checked_coords_step n

def d5serial_initial_four : PLift (coords 4=(-10,-40)) := ⟨by
  decide +kernel
⟩

structure d5cert_initial_four : Prop where
  down :
    coords 4=(-10,-40)

theorem d5checked_initial_four : d5cert_initial_four := ⟨d5serial_initial_four.down⟩

lemma initial_four : coords 4=(-10,-40) := by
  exact @d5cert_initial_four.down d5checked_initial_four

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def prefix_certificate : PLift (scan 4 1024 (-10,-40)= true) := ⟨by decide +kernel⟩

def d5serial_initial_interval : PLift (∀ (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 1028),
  ¬IsIntegerValue n) := ⟨by
  intro n hn hN
  have h := scan_sound coords coords_step initial_four prefix_certificate.down n
    (by omega) (by omega)
  change ¬(A n∣B n)
  exact of_decide_eq_true h
⟩

structure d5cert_initial_interval : Prop where
  down :
    ∀ (n : ℕ) (_hn : 5 ≤ n) (_hN : n ≤ 1028),
      ¬IsIntegerValue n

theorem d5checked_initial_interval : d5cert_initial_interval := ⟨d5serial_initial_interval.down⟩

theorem initial_interval (n : ℕ) (hn : 5 ≤ n) (hN : n ≤ 1028) : ¬IsIntegerValue n := by
  exact @d5cert_initial_interval.down d5checked_initial_interval n hn hN

end D5ArctanExact




/- Closed arithmetic witnesses; every piece requires kernel reduction. -/


namespace D5Newton230Witness
open D5Newton230Data

def unpack (n packed b : Nat) : State :=
  (n, Int.ofNat (packed / 2^324) - 2^322,
    Int.ofNat (packed % 2^324) - 2^322, b)

def endpoint0 : State := unpack 0x400 0x51d340b9cfe90ecc34835da824c6548074cfa260db45c347fa6ef7b425e5d88bc1a1945212be4b3ac270d395d7f6e48b3c1ce8192d3437c173d183649a63ce5e62e37c48405d78c5362373336432861026 0x0
def endpoint1 : State := unpack 0x4ae66a 0x2152b2ea0c6ddfb58b0712c33194de1726633d096a05e226b2ee7356dac2ec16757b4cd4843abe89040017748c6be7c52c38f26b350bd52cbf9bf9b4fb3d297aaeb652845006d40f53be3356f62893ac45 0x100
def endpoint2 : State := unpack 0x9b980b34 0x2152e027b5b1a782f4d3c068659c52ed99180a4f04e6696d6eca0be3dfd004e25b59f1a97e4e5dfa83fcb2d15f1f333f18c1118f7b8999cc82de6264593820caece3d56eeced17760b8e91ab1559e85adc 0x200
def endpoint3 : State := unpack 0xe2a4f56c6 0x5ead4d29b19d206203e98c7a77a66533dfdbfecdf8da8b2aaaf9fecaafdd58030da4c5071ace6b54a3ffcd73af795ca5189e3d1800b2206d27ef6e640f1332e1ce42be24072abbdcf93acaacd55116aad2 0x300
def endpoint4 : State := unpack 0x62818a616ec 0x3fff6bbbcbae75730669d44791b540ec481b5bd7a84e8355aee5a615ed585d81287f586d6e84ddce75ead4d51f19f20ab84e24ab1cee2f373516d31fd466fd8b8c49e0d37b39ea95c53cab65c0f17c2b61 0x400
def endpoint5 : State := unpack 0x8e7aa45aca57 0x40000069d410f40566835fc9a3c9ced4b80eef6cd0fc39741d7f1a6da125960b3fb0dd929522f9e132152b2aca81325047144f1263683fe18985f76981bd0fae1014db6439cc3fded9b7b4882bd1a9ce5d 0x500
def endpoint6 : State := unpack 0xcb47bb2a27398 0x3f9516c89588b88401c5d4f533035b9cab1dbec978da633b9a829333b57c10ff3692dc0db5f8c2ced5eac9305797416e94d0fb857e5f103cbdb06ad91c4f595aa156648cc87eb8d01348d8bb3aff75188e 0x600
def endpoint7 : State := unpack 0x3df477f38d523b 0x5ead4d5357e47d1314b487ab5e58078dfa9e6701ddba1ab0ca37fea20b7382c04ece193cd5dae1cea3ffffe842520307481d5fd75673cb2954b6cfedc40dff98fc54eb16b4f9bd68539b6d26250f64e622 0x700
def endpoint8 : State := unpack 0x599adf5032c1608 0x2152b2aca81252ed493f3131aa5a4f75c617cd2bba9280f120b4ef50b1b9dc0d91f939fea190dfb323ffffffffffffff72cd1570c0f7ad1e07598e013d1f1ee3b1a9456ffa696e7f5c4305046cc7b770a5 0x800
def endpoint9 : State := unpack 0x1af35dba944879f2 0x40030e08586eb8b41ea008cba630186f6f212ed32ee31ea0e5cf98871df78c34192657eb7f911cf165ead4d2c67f1615a5525f38a263124baaf9a179e7782b1a42fe87f529908e5727a400dac40b6ab7b3 0x900
def endpoint10 : State := unpack 0x26f6a04eb4a8f79ea 0x400000000000007b6a4ea8c7abedefcad9ba923efeabb29c4565a5de03bf6e28d6f75bab2e8afd3262152b2aca81252ea92658c97613d5b2bea94b4cc8f319c0821663be5a3d42cb749f0faac7ad0a19fe 0xa00
def endpoint11 : State := unpack 0xbb6eb6b6a7bfe8781 0x2152b2aca81252ea8d9f9d82340b9a356e907e1c6f267a181e6e3b4384b0eb2f73590792ae78f78f94000000003a421da39cb12c4bdc84de16b20b53bcae1880e03f643cc444a83b45172764c66a642f7f 0xb00
def endpoint12 : State := unpack 0x4728bacf8428a996f6 0x471789e37b4544518b46841f4f4cfae03049176faf0d3463b628a8c9576a20d7644ba864a8a71b6165dd88f9eb217ba364743dd07e5c7f996b094b853585137fad09e937dcfb7bd84c829a5ef17213cc8b 0xc00
def endpoint13 : State := unpack 0x51809118fb9cdbee6a9 0x4000000000009fd992fff2e55be8d752426d2e6a9d2e9d7140faa4a5333ddd60133a82f473a6f4c022152b2aca81252ea8c1c1cda9a84c1d647c3baab730a1fc76eb34a70bbcb216805b7aacbfa5fde171 0xd00
def endpoint14 : State := unpack 0x1881086cee9341b15fe7 0x2152b2aca81252ea8c19ba3cc072e7b5fcc0769b79b4bd86ec8dcc584753fc13c2c2e7f5adbbfc46b400000000000000000f53d5d2d323c737dc462bef0bcb45f69fff88754daa58de169c230e968e284f 0xe00
def endpoint15 : State := unpack 0x75e0486e5d8a1327b94c 0x40000000000005d411b00c7f0ff65b842444cd0d76d21f43d0413a3fe85a9bfb1c597b1fdf8d7b8e95ead4d5357edad1573e6c4b2325be0df4cb03a962344b2e5064dcae3a9c10cb52a988c6192ad7e525 0xf00
def endpoint16 : State := unpack 0x2370a53957c6fc44c2ee9 0x5ead4d5357edad1573b26d34408061a6948d946d457e6f13de95ca64028450b1f4e40eb034233ebc13ffffffffc746772c1ecce7a5989955d9225c6b56520f43eba14361b536ff0bfcd0ae4f7d4707400e 0x1000
def endpoint17 : State := unpack 0xaa7bc2525d5cd53a3e88b 0x3fffffd609f1a77995a16c14924d02d5c33405fbd2366c38efb96f3afa24d9319fb3a8ee831a64e252152b2aca8126f9d4044c1ebc94dcabe68397438a51de089ec416a77ddf391fde4e0def9a76d4f237 0x1100
def endpoint18 : State := unpack 0x3341eb08bb67b5caba204f 0x2152b2acb941b33eadfc870f78d8dde43ec895cab0507aa8327e56c460bb9334b82dcc9cc4b0a20974000207898b84475c94e7ab66dbf2c0b662d39bd3197aa0c85cf30f9b2e1c32c4aeff3f3792cbdfd3 0x1200
def endpoint19 : State := unpack 0xf6a178f752925788623531 0x4001f73ab315bddf38bcb40669b1ab876f56ac327f0fa6fbb939ff8a1b49e86ef2b3ee3ad583c3db65ead4d433867c7922eb9d2395e751c918341a03507a6ff8545bbe0f8481fcb3ce5ae8e5ec6bc714c3 0x1300
def endpoint20 : State := unpack 0x4a2786b9391d4184836a068 0x5ead4d3c3636710256d3548f9ee4d6587193d96edf23907868ac5b17a9aa8b2f995d7abe1f1ec262a3ffda53d41bc08927b9f8127858c6fff2770a9a6c407f141674f30bf9328551f546384401bdbb6ef5 0x1400
def endpoint21 : State := unpack 0x1649fa203223327cf10c318b 0x3fffb9e1b4d3a2dd8d2f894587478fa2bb3b761962f41685f1387663b19c6114abdef9c265f1571702152b2acf834d17bebe5ff83b157c535284141be5fc05e99d957331a6d0b0e41366ff08b18dac437c 0x1500
def endpoint22 : State := unpack 0x6b378658e93003b31fe07eb6 0x2152b2aca813f559b73da8180bdea0a7c736b168d94a61b69805a824d3ff92351584b7a17692ce60a400000a03a06643ee07bdc36ac9ca396a93f51ccd00fba6da892407a8ac0736c303f31c0edfbf4155 0x1600
def endpoint23 : State := unpack 0x203c3a7f73fd7b0de2b882063 0x400000002378d2ec0666e398f90b3284caaf02077b4ea3fcd6694f09270295b7fbaac953a748f70e85ead4d5357edad155f64ca7092403fb552e55626210e4e1c1943937767f1e56c941f01843ef35594a 0x1700
def endpoint24 : State := unpack 0x9b112897ca61673d3ebec3d56 0x5ead4d5357edad1573e6e600deb419d02facfa001481ae8eeb53ad73ff229ac1d6c269532286cac4e3fffffffffff7bcd169e2cd43d8c968b2eb449f9f6aa2b6a6daa2ca68c3e04caf52b08af5c4fb3a95 0x1800
def endpoint25 : State := unpack 0x2e9f2488b009d69def3ec911fd 0x3fffffffffffffffd33435270f288a147dcf8ead628bdb42702fda2cd50f556eebf6257161ef3f4662152b2aca81252ea8c1919fe0331e0bb8f531325191553a8af567da250de02564adf915e61199e31f 0x1900
def endpoint26 : State := unpack 0xe045bbea97dc39d8ef15cd0c15 0x2152b2aca81252ea8c1919fe02ef2999469295ef25b78b8ea630f56c29554cc5715610086f07a42d44000000000000000000001814a9bbca9c69ac77a62ad2f463a7fcdbc4a61cc575141c241e6c29b7d6 0x1a00
def endpoint27 : State := unpack 0x436db781025b22472744d838f4c 0x3ffffffffffffffffffffffffe2f6dafbdfe686b98a2e7d13ecb12493d5aed6964026aaa550d35de65ead4d5357edad1573e6e601fd1eb4cde5c7cb491eac4ab6becd8318e42e808252f5f044c4c64b6c8 0x1b00
def endpoint28 : State := unpack 0x1445d1929039790acac93210ec66 0x5ead4d5357edad1573e6e601fd21967041cd88b9077463b874af296d3580fdc16c2a428711ca7ca2d400000000000000516b5c9459c50d14535a9500b3ba6e9a5b602cbd9fd0d1a5812ea0cd0b0e1b35ab 0x1c00
def endpoint29 : State := unpack 0x6179b950b8f18d9d2033d8085224 0x4003b4f5aa2b34ebdbda932492f0e57a870eb26f6ff2a5dae961e25eceb2341af4df27d6b3e0b27ba2152b2e5fd9ba1fbcbff62e9600bb58dec396944e4cd33036b53eaf3dd4a0965b0f65ee1fb55cc6b7 0x1d00
def endpoint30 : State := unpack 0x61858182e7e4bc253b00495efd56 0x3ffffff15237fcbdbab91b12630a82d6791a8dded03f24de0a2af38b3d3eabca5aa26fc62850a23012152b2aca812566d973bc8c3c396f6b9ed38e09b896409117d7ac7e1f56becd03dade02ae706df5dc 0x1e00
def endpoint31 : State := unpack 0x1d51fff7ed371ec7680b443e810c9 0x2152b2aca81252ea8c1919fe02ddafd7eec07a11b18f5ad21f86eb301048f99b6947e13c37442357040000000000000013e30557b1262ba543e17ebd5fe19d57f80d9219155d4ab98d83e2e7a16689c275 0x1f00
def endpoint32 : State := unpack 0x8d0b7150210e2d8f80a3e856d234e 0x400000000000000000000000027238c2c51001a928bc6fc964fe1ffdf7172d61aaaea56c0fbab6f065ead4d5357edad1573e6e601fd2256cfd68473ce4ed4d007ae6c18a51b499c28513518e42f5531f3a 0x2000
def endpoint33 : State := unpack 0x2a67e093aa2686acdab290159440cf 0x5ead4d5357edad1573e6e601fd225830ad55468d827300a4944eccf001ab61141e25c891a38ae09744000000000000000000541285f6209dfc8e57059813c0a70037008a70f518b5fdcd4884e069cd6f93 0x2100
def endpoint34 : State := unpack 0xb54bdf1b9ad78b0f58e8a5cce68ce9 0x439c21e840f69005bddd73c6fab753b54255171486d5346345f895c33a73a793d0f83cbcfb5c546df218942c6fb463d8f6281b1352a59aff9655294e32dfb8e6cbf1952f120c6d6bcc15cb9a365b9e7e89 0x2200
def endpoint35 : State := unpack 0xcbfdf3b4c368274115fa5f749fd488 0x3ffffffffffe667a2265b0e6985889615e855ee8c83431fdfd19ab1f08f2266fc4caf785bfb51d2762152b2aca81252ea8c191a08b0559953ffe95f028c88ec26099c8111b10e6f0309d64bff7c9b1634b 0x2300
def endpoint36 : State := unpack 0x3d54c84ce71ff371791973142997c96 0x2152b2aca81252ea8c1919fe02dda776ba30e9d77729ee97d73cb6b6b6bb971015a9725a253d2ec0340000000000000000000000053f562106593f02d9bf7cc3947f3518bc251b587be92380770fa08286 0x2400
def endpoint37 : State := unpack 0x12708423ae9a53069a602801f2da2cf8 0x3ffffffffffffffffffffc4ded24a51fcc867b77be08620bcccfaa9665120b680e45a9f1b3aa845f45ead4d5357edad1573e6e601fd22588c713db278adcdeed776320b8c5201c87afca5f3ae20b01ade7 0x2500
def endpoint38 : State := unpack 0x1401248427d5da6356b590e740006061 0x427f04ae31dcc61cd76863acb0559e06af064686c85b904ef828c31a98c6211777da7f8a423b9afda5e9342b7cea3a6f3cbc9aaffe434e8df31503817eb15264a75c14eb789a076c1eee33772334e974a7 0x2600
def endpoint39 : State := unpack 0x58b3efaeb71333743c2fd621ec0b358c 0x5ead4d5357edad1573e6e601fd2258872c93c34d5fce87366925addee1a030e565ffd3251f3f4b0f03ffffffffffffffecee2a08414aa39b3a2d19fdad60dead9a2d94df2070d4d8e72abe297ee652b898 0x2700
def endpoint40 : State := unpack 0x1aab40384d5b6d39a9d229b4b73fa4700 0x3ffffffffffffffffffffffffffffff6c633353674812d376fc453b23f67cccd406201172b34d8e0c2152b2aca81252ea8c1919fe02dda772c30380948b6060285409dd04cbe49b72a7a409abaad6a293f 0x2800
def endpoint41 : State := unpack 0x804a55f911cc0996f9a9adf382772938a 0x2152b2aca81252ea8c1a75524050d895b9e23f2b40d41bc7daa8c32751710640b4558db61fafde57c3fffffffff6e0542a744d1e6188053b2abbb5178d406cbc4de05388d119f7af27bef96c65da2e9262 0x2900
def endpoint42 : State := unpack 0x804a55f9145bbcf8128b989d4ee664d3b 0x2152b2aca81252ea8c191be5d33345bb05ac41ff6cf7dc821b5ab068b4b16568fb5de2e2937352e2e40000000000ad0036ffcb48b275c36cd0de189cfa6789946353bb84e1639e78c3653c8af423b4e1ea 0x2a00
def endpoint43 : State := unpack 0x26923504bd9a38f77499b0096a90caac59 0x400000000000000000000000000089c4bc709c83cfa4fa05c0d7a7ac01765b0f54e54da6250ccd6a55ead4d5357edad1573e6e601fd22588d45ca7bdf73ea84373b56dee3c646a5cc066aa62c90f1b45db 0x2b00
def endpoint44 : State := unpack 0xb98ba66199cbc8082aaba28f2776afa5bf 0x5ead4d5357edad1573e6e601fd2256cdc252d93a938124eed532d9e8ec98f7c5025ba7dc53ff28e8f400000000000000a5b36de038aebc10e6619af56edcdf6d6cbd7dbb1df0238e75cd4cc994c4cbc1dc 0x2c00
def endpoint45 : State := unpack 0xb98ba6619dd6343838d510901b5fbaa525 0x5ead4d5357edad1573e50945ef698b84a4e7823458d653230294b396df294620157ee1d2c7c6778283fffffffff54f99c476ec63cdd59eaa983ebe102032396f9322994454b40bd3d78eff84c4493372f8 0x2d00
def endpoint46 : State := unpack 0x37c8ffdd7f512e44e888337d9c3a1d63737 0x3ffffffffffffffffffffffffffff2f8a352842072dd45fc2e606e844217fb2f78583185f4926881f2152b2aca81252ea8c1919fe02dda772b9d41ccffc1331ae07d1ccaf6abf2a59264f2742c2f9bbfe0 0x2e00
def endpoint47 : State := unpack 0x10c5a6cc9320aa3375e4ed2901b055334d0c 0x2152b2aca81252ea8c1919fe02ef76c83c76c56a2a2990fd9da5a7463f9f8210a86d6965bbeac53a03ffffffffffffdef1a20f1bdbd062bd1dc2651957b3582de795937b6ee5fa58f6e597a26661e5f562 0x2f00
def endpoint48 : State := unpack 0x10c5a6cc9320bfdb1a04f63e98bd283c4d54 0x2152b2aca81252ea8c1919fe19d6554f557e3d7307cde692a710e7c65e5363bf137e081a1720033be400000000000258ab276d599d57b98098d6e661dd980e8d4746a258e3c4d1c5c66818757bdebb8fd4 0x3000
def endpoint49 : State := unpack 0x50ae838246dde9e3bbe7556c2d47cef4c763 0x400000000000000000000000000000000686d30982d6913b92e8414b26bf8277353bcaf1c697ed6665ead4d5357edad1573e6e601fd22588d463018bd7e799cb8fdaff8af5b0c96f740ac364565d9c5874 0x3100
def endpoint50 : State := unpack 0x1841e101abfcf3f4b23c8933c8098f9158f08 0x5ead4d5357ed9071bba7e2b5f205a8960e083b225964c2634fbcf3e13aac38b2b78d6669ee158bf9840000029eb188c03bd738e9f0fe8d06cbaab795b853697c7876d88220e21254f9226e6513a4dbcfc3 0x3200
def endpoint51 : State := unpack 0x1841e122d170622433d3b3dc15998181e103e 0x5ead4d5357edad1573e6e601fd22588d463030b33449d214e269c0404ad1df310dbe2b043a16160613fffffffffffffffffe214533f075ad8eb13e8e725e34693127ff3447a68e2e525aa4ad1065ca869c 0x3300
def endpoint52 : State := unpack 0x74b07c0cf60d316413f2a7299e140c53c1da7 0x40000000000000000000000000000014fd0e729d861576f6827bbdab8f782fcd54acf72cb83af602a2152b2aca81252ea8c1919fe02dda772b9cfb8b1cbd8ae7f66670bc8b87e852d63b5db6af0f20b387 0x3400
def endpoint53 : State := unpack 0x74b0ad58fd31d9b2b0dbed8defe62f5d4a98b 0x3ffff30a4767b2458a692e23863824407a4974b9e49ce02c0fe2576ce8a064c9b01a887eebdd879282152b2acaacf2119dfde64f555356bfa0ba5d2434a87e4e4750fa9d40e10fe34fa853a6ccc776b6ed 0x3500
def endpoint54 : State := unpack 0x23154e94e4512ecbbd1be12ae8ed884b0ced0d 0x2152b2aca81252ea8c1919fe02dda772b9cfb7075019602619bb4f4a6eae027131e11a3de6a536c4a40000000000000000000000000003d0657d318043552cfb8bdcca786b6b47a5acb8d7787684a647fc 0x3600
def endpoint55 : State := unpack 0xa8c45fbd22fbb8ac009ef04ecd3b151ae17c0c 0x3fffffffffffffd773b24bea946ec93404b09c69ce5d60cc19634d6c6a4910d3068826fc4a3e25b245ead4d5357edad1573e6e601fd223dc10ed1786f04a058f3c7ae559cc24d45d7ecbf4989acb7b586e 0x3700
def endpoint56 : State := unpack 0xa8c45fbd22fbb98bae9b009bb7edf0ca311886 0x40000000000000001c43afb7da87d644663d5c24cdae4a987b6a116c8c7a6e556d074dc3e9543e9365ead4d5357edad1573e6e601fd22588d392af71216e9c1c8e40422ccbd0eaa7e88266d07f4fdb00c8 0x3800
def endpoint57 : State := unpack 0x32bd9a9ee085152408cf1f2807c1522cfc39aa6 0x5ead4d5357edad1573e6e601fd22588d46304963c639a463947dde9d50fa4e21004b113b5d2e70c47400000000000000000000000000000000092668c30c0f13cf344dfacb46a6c2c65fd2c8d9c4d1dbde 0x3900
def endpoint58 : State := unpack 0x32bd9d93ef0fe4b289f717491038ff8ea6638eb 0x5ead4d5357e05695b0cac70d8bb95aa06ba908db4f544f02d5e8618876c1d62eed234310a39f477e93ffffe364bc996bb7331ef36742d4e89515851e77a5435315c5f47bebd3ddf0bf56a5cbd625296376 0x3a00
def endpoint59 : State := unpack 0xf4163237f05b173f9160570840e967712937654 0x3ffffffffffffffffffffffffffffffec0ef18b3337eeb7babc9735e588c174883d553d2ca7bf4f7f2152b2aca81252ea8c1919fe02dda772b9cfb69864fb3c7f38ec779500de6d65d2faf5463837a9498 0x3b00
def endpoint60 : State := unpack 0x4962c6ee8f15e859adc562c5e7dd59ddae5a4701 0x2152b2aca81252ea907e8dee291f31a3faaa69f7fa26a1d399689607cf8a2c4c96c3c0b68976005bb3fffffffef9397aa940654bf6d4debd4a003c9a45134753ecb1f3af582499191baef5c6356b409f42 0x3c00
def endpoint61 : State := unpack 0x4962c6eeb65fbfc782bb476436985465a2b74b1c 0x2152b2aca81252ea8c1919fe02dda772b9cfb69799183b2e2929dc1a965cdcf6debbd851e53a7ccfe40000000000000000000001b65d4f402e134e32da813a7defc2ae8966685e95c23b3d442fb60efac4 0x3d00
def endpoint62 : State := unpack 0x161055dbf92411e654d572382ee0dd2ca40dff482 0x3fffffffffffffffffffffff69b19289d84699c55dc16fa28cce8ad5b40f11483b8f7b66cc3475fbe5ead4d5357edad1573e6e601fd22588d46304968914a1a226d4ee693add40694111dc50a89c32e4e2 0x3e00
def endpoint63 : State := unpack 0x161055dbf924120e94fc23ef34c05b1ae26fcceba 0x4000000000000037f6a14981e0c267dfa61e38d3e13bff876d9e66df107b7ae78457285aa354fe7c55ead4d5357edad1573e6e601fd2225815fd9e8f4a3eee66153cc3d46e850579a0cda5201db5f4e9ff 0x3f00
def endpoint64 : State := unpack 0x6a23308b21f921e9d9b43d1d8907942369ea1042e 0x5ead4d5357edad1573e6e601fd22588d463049689a19a7a4f92a79bd857241654bf2e8654ea5c7e7f400000000000000000000000000000000000012b3c380fbf88426082f6329c26f8d73e53a342eea9c 0x4000
def endpoint65 : State := unpack 0x6a2330a51419fe1592341b211eb60a4c8c465a2ff 0x5ead4d5357edac2acda53ba0c31fb4f924ba66432d97ccbdbb644b0791f24b10bddc85a15009818273ffffff88038f2587d8e7ef0fca51b515ced246b317027f834b32f2c5b6a3b2d15b256520875b1cf1 0x4100
def endpoint66 : State := unpack 0x1fe9264a1e58677af4fb97fdfd966fadc5ae81e382 0x3ffffffffffffffffffffffffffffffffffff05a2b3710cd89fd584f0f54de96d6d3c4a6c2a42f8162152b2aca81252ea8c1919fe02dda772b9cfb69764117637c6d24eef981b6009f85eb0492ecff3a3c 0x4200
def endpoint67 : State := unpack 0x3f8590777e36601d57ca1a36c2e600b6e72fdaa2d5 0x2c8289fe1fa0a9d49e29e9ac61d8932132036c7f8806ef85aeb7a0a5155ba8a65cee431187c94b2e1284f60edac590990ee0eb06292c9c16a218f462477a5efe6fb07bbfd50b7a8fa850a03b908822a942 0x4300
def endpoint68 : State := unpack 0x9981825c4b46cdd79104b7771c0c0308b51085fd96 0x2152b2aca81252ea8c1919fe02dda772b9cfb69763affd927ac401a1e840f205f12937bde827cc00840000000000000000000000000000003fbe2c61928e75b2abb6fdf31e0f935a36877a0eba7add7887 0x4400
def endpoint69 : State := unpack 0x2e26fc77bb76d602dac4cffb90e8c4ab7ba95a57f94 0x3ffffffffda16d28e035668e9323c3b579a25e03e7bd32c9488bb944466aa708f0a1939d78443b60a5ead4d5357edad1573cf7923248424f439eb1872c64ee6c84e4ef71c11628cb1efe85c52e069d0ef3 0x4500
def endpoint70 : State := unpack 0x2e26fc77bf0766fab6254e98e2245f7d81dd71544bb 0x4000000000000000000000000011017a7cb6939ab44eb92f967dcb2c57dc67c218e3c7b9df21b055d5ead4d5357edad1573e6e601fd22588d463049689c644592bf2acc313cd9157fe70cc4f454cb75a0e 0x4600
def endpoint71 : State := unpack 0xde03b95054eb8d31e28e3f19741e4a43902b9591f2c 0x5ead4d5357edad1573e6e601fd22588d450291b94c5ff8834fb0c008571132e60a99fef7eed4bd2ae40000000000000000880ea29e8e735c9fe1555d6b33767e61a5dee75f612f730e2d166653e0e5183a 0x4700
def endpoint72 : State := unpack 0xde03b95054eb8d322018f5eac64d1cab54672e8bf61 0x5ead4d5357edad1573e6e601fd22588d463049689c687b1dd07cb5ba121dc974f84d1b3a0e113f6e03ffffffffffffffffffffff92dc848fc95ab6ba9f97057602dc90b02e50be5cae96d27aad6e28f1ac 0x4800
def endpoint73 : State := unpack 0x42bfef6d3883a13cfdac6102c1d205e589a525da76dd 0x400000000000000000000006246dc6c4bb9d65d96f3ed8275ef519eb681a64b60cf0a8fd8d177376a2152b2aca81252ea8c1919fe02dda772b9cfb6976396a4954e1536472d6f9b380da3e7130a9088538 0x4900
def endpoint74 : State := unpack 0x42bfef6d3883a13cfdacc35c87e38616a71387cf9d49 0x3fffffffffffffffffffd2d2e60fa77d15e6f1887fa65ea9ce9d4cd964cf5cc94fa745b6d89e170402152b2aca81252ea8c1919fe02dda772b9cfb69784da444324496a5987e8b3b018ed7bba6830edefc 0x4a00
def endpoint75 : State := unpack 0x14119204548e3a2ab7c63b4078b73a011a44195e10166 0x2152b2aca81252ea8c1919fe02dda772b9cfb6976396755ee3db060bbef7d850f885461994d2e120f3ffffffffffffffffffffffffffe545addabb37d0e0de90c7cc9cc75e0175fd96fd780fd35900082d 0x4b00
def endpoint76 : State := unpack 0x14119204548e3a2ab7d57b7beb3a4b50e183f0609c423 0x2152b2aca81252ea8c1919fe02dda772b9cfbf730ca7668157584948b51a7831c6f4eb50d6f5d7ae1400000000000000000175004ba072587e3fbc2fe192a2fbeeba9059fbe861ac96ac56c478e5a98c7a 0x4c00
def endpoint77 : State := unpack 0x608a2a857b0b3a73568bf6ebe9e7a1700ccbb154a272f 0x3fffffffffffffffffffffffffffffe1555a0c453f9c817a3b6b023d96e70ef7d680bded5469a6e515ead4d5357edad1573e6e601fd22588d463049689c699450e784f06b03e235aeb1cbd31b1eb5a015d 0x4d00
def endpoint78 : State := unpack 0x608a2a857b0b3a735a392de384a79a2c2b7c05678c617 0x4000000000000000012b15d55cfe737a39507a50449588621961c63e57bbee68c3393969a2bf68c6e5ead4d5357edad1573e6e601fd22588d462a9770ff4216a4c9761e5235a17b6b9eb7cd55de930dac0 0x4e00
def endpoint79 : State := unpack 0x1d066efdfe11966c1a2eaaafc44222fac5883039e96fd4 0x5ead4d5357edad1573e6e601fd22588d463049689c699654672a3faa6bb974b68ca284387019a50a140000000000000000000000000000000745f5d9be4c0629bb622f21fe589407977c7cebad28d1dd67 0x4f00
def endpoint80 : State := unpack 0x1d066efdfe11966c1b4864665cb1b1b3e42d74d36104a2 0x5ead4d5357edad1573e6e601fd22588d462aa459104f665951eab0d4939b9cff229e5054f9320649c3ffffffffffffffffed63dd0cc3460c741f592ac9880827f09653a00ffc246204f40bf7c96de88a0e 0x5000
def endpoint81 : State := unpack 0x8b9feebdf722d687644b9c24496a86a96b958cf9aff2f6 0x40000000000000000000000000000000753f3ce843955e34dbb5473a855ff35e7f2cb397e64ddec3d2152b2aca81252ea8c1919fe02dda772b9cfb697639669406f74e8d1150df52f1f254a7efddf8d22b 0x5100
def endpoint82 : State := unpack 0x8b9feebdf722d68764b44f67f2f504abc1c564dafea722 0x3fffffffffffffffffe8ff0d865b703c95cce45ae3a8b0d2163a06b0533546e08f1eacd0989b0a57c2152b2aca81252ea8c1919fe02dda772b9cfbf375bb69fc61f15f248f29c0bc6fc66e223ae61afc8a 0x5200
def endpoint83 : State := unpack 0x29fa961141015a119fb5ae9e563842987ff171cc2838e3d 0x2152b2aca81252ea8c1919fe02dda772b9cfb6976396692a289e1c6917846162dda459c8411b298b63fffffffffffffffffffffffffffffe095887180c067747177ab4ad348e0c01f4b06fb3357a8581f5 0x5300
def endpoint84 : State := unpack 0x29fa961141015a119fb5e998f086daf694c8e45720a73eb 0x2152b2aca81252ea8c1919fe02dda772b9cfb69781dd5b9d1e63304dfea63974a269aaaf6c6b0b4b6400000000000000000002b19a20bd2980b1e0b0783f608bf81d1c6e7af769bdaab3a47569d6de457b 0x5400
def endpoint85 : State := unpack 0xc9f035b82acb00efb640249f14700d34e3fc55e9d7edc6a 0x3ffffffffffffffffffffffffffe32178c3c6c30675d67740a411ced43387894d873686a92455312e5ead4d5357edad1573e6e601fd22588d463049689c6996da78e2da6a1a696498d86443b53d976a5b5 0x5500
def endpoint86 : State := unpack 0xc9f035b82acb00efb64024c98a41507434983c88b026de6 0x400000000000000000000006734121eaef54ad7a59a625152839c168f1a263db70128d1099491822e5ead4d5357edad1573e6e601fd22588d463049689c69962cdfb2d223386f02ed9724a9962d2705bb5 0x5600
def endpoint87 : State := unpack 0x3cb6b72b83d6f39123592ac07f98d1dec65a0c1ca7a7d126 0x5ead4d5357edad1573e6e601fd22588d463049689c69961e5ac0ebf8b2c1206048c7149a145b845f3400000000000000000000006bb505634d1dcece4a5aea0d02a1c17574e12a885549c512d6c38b22bf 0x5700
def endpoint88 : State := unpack 0x3cb6b72b83d6f39123592acdd269ecd565499d50a606a541 0x5ead4d5357edad1573e6e601fd22588d463049689c6996db6f53fc6595d2e270b6389d221c0b7810d3fffffffffffffffffffffffffec432207c9608d9541fec76ec352f4d34a35dcde17a3a65b1dc097d 0x5800
def endpoint89 : State := unpack 0x1240fe1a2b157ec06d22c867c7aac53c7fc361d1ce2c2c824 0x40000000000000000663d0a66fd2b9891fa92d568eadbf4ac0eba3d8f3b0995c8721860665b9d1eb52152b2aca81252ea8c1919fe02dda772ba7a149b0c8861ee0b7ba84f3611e1588ed744849cf3271d6 0x5900
def endpoint90 : State := unpack 0x1240fe1a2b157ec070f02691af8ac1b57848d62cac34e1933 0x3ffffffffffffffffffffffffffffffa70e5a985429b4303b376cb2c517969b862236d75a901d36532152b2aca81252ea8c1919fe02dda772b9cfb697639669245d710abea11c627bdaa70678a4b499247 0x5a00
def endpoint91 : State := unpack 0x57cf533c5f8aab29fbb4297f5af1bba4c1cb03f86c4e41f75 0x2152b2aca81252ea8c20c6286f0a8e726fc1c6c4f4cf3c0fcd25f58c29a51792c36f7d6c64e32e4613ffffffffea4db05324ad7749e0941997a38a6d5e11ec9893c751af81fa0476aff98001fd2b55414d 0x5b00
def endpoint92 : State := unpack 0x57cf533c636c561bdb51e7d8b02fa2a8b0e696f966312c761 0x2152b2aca81252ea8c1919fe02dda772b9cfb6976396692452cab658280913ee4e462bb042526e3e740000000000000000000000000000000000020039900d28a3f4c965430d4a987d79f1c14fe33c9a4f 0x5c00
def endpoint93 : State := unpack 0x106a4c8fae3f1d15b9ceb5f2a473e05ff63ce96b991b4eb6dd 0x31f72ed949d5d387505885f5f94c9a87d0c5ea5c9ff036d2cdfd770ac42ffac9520cbf61a482cb3d15b47445f98306ff8df6cd71f97a3f72966b4c2b5fa1165a0ed7577f259c2d30c888da8baae3ae3d71 0x5d00
def endpoint94 : State := unpack 0x1a66848fe09c373a86d12f9a21fb54f76828093fab6efe66c1 0x4000000000000000000000000000000000000000000c3d66f3f0689354f8a262889648371089bd8015ead4d5357edad1573e6e601fd22588d463049689c6996dbaf6c0935dab4899620743e3017007b0f7 0x5e00
def endpoint95 : State := unpack 0x1a6684a01f63d6dc1345aa37f8751c6f4954470d04ed8000a6 0x40000012e07172a101a2e774ac18d4c66fad758948cd7650fe671cbba0c6a9fdb0d752c8fa8367bbb5ead4d5357eda746a84715326a3d575c84b53cf2c98e00426c4701764ed82c75080346978fd91504c 0x5f00
def endpoint96 : State := unpack 0x7effb2756607582f8946d5f6230951e3946d77c1d49cc3f065 0x5ead4d5357edad1573e6e601fd22588d463049689c6996dbafe1d9f324bce6c80e783b0bb3d1acd7f400000000000000000000000000000000000000000000000000478119db347d6026d019a663f493dc 0x6000
def endpoint97 : State := unpack 0x7effb27566075a0ce1e0fa59f6d7d963a051c4295e40f1aeab 0x5ead4d5357edad1573e6e601fd217fdb3e811aca8e8063972a6d0a74a0361eddd9cee82684e34db7e3fffffffffffff8cb2100758f17388a407da8fd725178bacccdeec41c7c11e55ebb93796b09dbffd3 0x6100
def endpoint98 : State := unpack 0x262ecc895be7e35375cf7f314fe92467211ad0d04bf06c2123e 0x4000000000000000000000000000000000000059a03f333df2304c71a7769e0ac0034acc9372e3cd92152b2aca81252ea8c1919fe02dda772b9cfb697639669245005a83f9d02323e6c13a9c275ce0d170 0x6200
def endpoint99 : State := unpack 0x262ecc895be7e35375cf7faa828f64eae351bd6b067f5c073e1 0x3fffffffffffffffffffff9ea076e119ad3492f34503fbbf2b1ef5675d8fe65239c6d60dd79576f972152b2aca81252ea8c1919fe02dda772b9cfb697639703ae2501b36341bd5932f842a177ff53edc5e 0x6300
def endpoint100 : State := unpack 0xb7ad7308cee5a1886adf782b6751accceb3214c5165b3664251 0x2152b2aca81252ea8c1919fe02dda772b9cfb6976396692455a7ac09c9057732a510def1c3c17a9873fffffffffffffffffffffffed607e3b500d14f70626624f6a32c6d9e7d9a1bfc5445e7f0592a41de 0x6400
def endpoint101 : State := unpack 0xb7ad7308cee5a1886adf782bd6d300f2fbc36edf2ef136047bc 0x2152b2aca81252ea8c1919fe02dda772b9cfb69763966924500090e27fc06322449e7497f161253c0400000000000000000000000000000057d264bfd8e5c4eb856cc792afbdd1a087c7d5291484d39f6c 0x6500
def endpoint102 : State := unpack 0x373939e580f1a4f2e5613c4df42b591d8a34f6e309f723feafdd 0x3ffffffffe9e1083271334e8583c901e4f85ddce2975b6accd480998f86404931bf7917a2a6dce24d5ead4d5357edad1573deec3df4cd29169bc5673652fcc18f5b24797034803f5816fac58bdcd97fe64 0x6600
def endpoint103 : State := unpack 0x373939e5836ec9391aba323d6c89e803181f5e2651d5fe42b329 0x4000000000000000000000000000000000000000076a386915eb95d9cc67e30deaf8dfd8cc82fedc55ead4d5357edad1573e6e601fd22588d463049689c6996dbb0007e0ed5016dfc55139f5f4d77220d6 0x6700
def endpoint104 : State := unpack 0x37394e7b8176415c6d99aa311d6c8e57c9bbea3b20fe4bd3dcd8 0x40000b6f7fe489d8dea99efddea7d9d500b33d20b5bf448b939a0d9d12624e40ed616364046a39fd35ead4d5355cc07936e15a73f26ec29b98f1a8905b267d07b38e137bb5e4f905c4f1a73cfcd990290d 0x6800
def endpoint105 : State := unpack 0x109a6ce818d82bd9217f334c0261466c381a3aa12639e2efcfd5d 0x5ead4d5357edad1573e6e601fd22588d463049689c6996dbb000b661a2dc45d07514d6cbb6a8c72313fffffffffffffffffffffffffffffffffffffffffffffffffff7c4892de452072766a2c3c7a6d9d9 0x6900
def endpoint106 : State := unpack 0x109a6ce818d82bd9ae35a693e649bc33718165dcb347240107b34 0x5ead4d5357edad1573e6e601fd225888f87ca2ecbbb0c8126fe7f3cce4906e07052eb96ac9886fefa3ffffffffffffffefc0316f92693611f9dcb8107e546d110b7fa2d146ce5a2ffd13b1da653d215ba0 0x6a00
def endpoint107 : State := unpack 0x4fde93488ab006caae739e2a6b26b5a1767cfb7aad46fe95f0bda 0x4000000000000000000000000000000000039fa50b97e2585dc5e64bf46dc0eece5c5e427e9341a6b2152b2aca81252ea8c1919fe02dda772b9cfb697639669244fff3de8fd2acd1c3fcbb215b76175e4f 0x6b00
def endpoint108 : State := unpack 0x4fde93488ab006caae739e2a6b2aa000216705e9ff1d9e3726e63 0x3ffffffffffffffffffffffffffe7f003c0aa9e61f6b48dd6306baec08112a4abdb5ef0d131d1a2022152b2aca81252ea8c1919fe02dda772b9cfb697639669244fff3df26d0e8127749ddb47ed190b29e 0x6c00
def endpoint109 : State := unpack 0x18035c9c2610dbd6bbe6e0b283cc3c61ebabd2a866c3c7947aeee0 0x2152b2aca81252ea8c1919fe02dda7819195ed564ef3bb0521aa2eaab6a36c894b6a65114057c58d43ffffffffffffffe1d29dd30e578660b82bcb9a7600de498ec7fcac5da9e5bd3d7e5597d1ed512c05 0x6d00
def endpoint110 : State := unpack 0x18035c9c2610dbd835da90808216b7c66a59197417c373fac52a2b 0x2152b2aca81252ea8c1919fe02dda772b9cfb697639669244fff3b79e55a76be89a2eea2c66dce51640000000000000000000000000000000000000003523974c6cdd529ecf5915210ae14f93c531377f4 0x6e00
def endpoint111 : State := unpack 0x18039cc2ed5ce30ef7526846d74808f85fe9183066cd89bf4ac00f 0x2152b2ad1589b12622c7b29897f0a67321ff98814abad4be6e782e8db319f95c301d67249cd4c991b400051f3cc6f6162b916416dddccea2eadd24827e0d4397600c6ef83113c6bed9a217f8d40df14a3f 0x6f00
def endpoint112 : State := unpack 0x7383bea3db0b0be0e3f237a6a87939dc4cfd6fbf509770fe788e1a 0x40000000000000000000000000000000000000000000000000000074a856169968166d40c17e71da85ead4d5357edad1573e6e601fd22588d463049689c6996dbb000c507a1e5187e7e046107f730fd449 0x7000
def endpoint113 : State := unpack 0x7383bea3db0b0be0e806d832f3e0c0f81c26d4bfac4b74316cc67f 0x400000000000000001156b56b54143c9900468c76187efa8ca70fd86ce45dc9248b0173dfd80dda095ead4d5357edad1573e6e601fd22588d462b6305f3c83525218a08ad78ea02d615cdca3be2e2b511e 0x7100
def endpoint114 : State := unpack 0x22bae357cd538d122bdcf4cec7470f6cdc88804d69ac3b1e83fef89 0x5ead4d5357edad1573e6e601fd22588d463049689c6996dbb000c5228f067feade503c03e535277c740000000000000000000000000000000832404bffffce6b108c0e3bb7ada264a1c5786a3b9d44ff64 0x7200
def endpoint115 : State := unpack 0x22bae357cd538d122bdcf4cec7470f6dd6712fb7b7a54435773a2ad 0x5ead4d5357edad1573e6e601fd22588d463049689c6996dbb000c5228f067feb73c289b9652e184633fffffffffffffffffffffffffffffffa6658d47f06749744285976ee8a5e9bb5c330d259a9db1cfb 0x7300
def endpoint116 : State := unpack 0xa7116a75ad7ccca3972c244da378c46ebb73a9c3de99415e87609b2 0x4000000087900916ca081af280ea224b06d0a5970684c4ad4dce14867a924c40f4a1bbddd4a47fd872152b2aca81252ebb7a05125e2fe73c7de7333a8d5909ff893c85b9cf8e19bec5281c596020db8b60 0x7400
def endpoint117 : State := unpack 0xa7116a788fc472a4745ef0a426228db120292748ada20f696ba8449 0x3ffffffffffffffffffffffffffffffffffffffffffffffe29633121effe8e19a03458d930b572f952152b2aca81252ea8c1919fe02dda772b9cfb697639669244fff3ad7d80897c397c6c03ce71998e41 0x7500
def endpoint118 : State := unpack 0xa7116a788fd3e35a9b99cd1bbf3e5f8ff5662bc0a9c6f73e00187d8 0x3ffffffffffd2a346c775929cad418fde5ab9293e2615badf425e56bd79b7506297d69cbda8c9de7a2152b2aca81252ea8c191a1f8cc44dd5cfbc932f9f08259912abbef44f768e88708a5e185e9216895 0x7600
def endpoint119 : State := unpack 0x323ad4ecb9ae5ca110b7a3ff60516e6ce0110b6c7725fffa29b11b47 0x2152b2aca81252ea8c1919fe02dda772b9cfb697639669244fff3ad6ae2785ff879ecf9cd243ee9e83fffffffffffffffffffffffffffffffffffffffffe5b68b95966f0e08fcf02c9085be2f69758da99 0x7700
def endpoint120 : State := unpack 0x323ad4ecb9ae5ca110b7a3ff6053d47496d44e1d42e1cc6f871dfe90 0x2152b2aca81252ea8c1919fe02dda772b9cfb697639669244fff3adfa247f2ac6aec2cfd7110cc20b4000000000000000000000000001770208dceae28ff7fd9ae4f018a64ed327b45a56b3057eb64116b 0x7800
def endpoint121 : State := unpack 0xf1a11e850408dc6504da6fd4e4f7e5eaaf0bd74adf8b6d6c0964d71c 0x3ffffffffffffffe09d1ddf9ef8a5a9d2b714b68583444532c6cdfc02f5a146ca4a755fa720a1e87a5ead4d5357edad1573e6e601fd22587d37db6ba8d7c72264a296f77c11ad016ba55eac9bbe15f1bc8 0x7900
def endpoint122 : State := unpack 0xf1a11e850408dc7478502827ec73492f06cf618e648ec1b77cc9d864 0x400000000000000000000000000000000000000000000c4ecd46c2e3976378a58af486bec0c98d4fb5ead4d5357edad1573e6e601fd22588d463049689c6996dbb000c5298fc4c38baa3d197e9f9a01835 0x7a00
def endpoint123 : State := unpack 0xf1a11e85998b52cd6bd1eae2c08ea003e388902125fae5f3a56f6764 0x4000000012fb47103ea1c0c97c4fb02863dd597c20efda255d62bebbbc68d1a732430485f722ba8455ead4d5357edad156e078b811b792949213b90cdc38a0671e5487ccadf645d47458c42fa9d6d60fd4 0x7b00
def endpoint124 : State := unpack 0x48a5a45d9394cef472db869bb2728e9936e723a67e482b350d4171b4f 0x5ead4d5357edad1573e6e601fd22588d463049689c6996dbb000c5299ca4216fe90a6ac66bdeff1f940000000000000000000000000000000000000000000000707974830cb52914d5b0568ce0e704d6b1 0x7c00
def endpoint125 : State := unpack 0x48a5a45d9394cef472db869bb28b03fe6bbd42e3b2f7083901a632c98 0x5ead4d5357edad1573e6e601fd22588d463049689c6996dbb000c36c855a08bb61470975cb8bc2e2b3ffffffffffffffffffffffffff5abf99f7caf845263944dc792f4267f97f43b0ce1c8a46652202e9 0x7d00
def endpoint126 : State := unpack 0x15d778953c70492805290defd72da7cbc0643830b2236ef15a02677f1b 0x4000000000000000135a44e131b33974125520bf6ade882d768bc00175fe6ecf3857cc14802c25fa42152b2aca81252ea8c1919fe02dda772bfea6af5bc02281add3bc377c0dc3098b02243fbe544aa6b2 0x7e00
def endpoint127 : State := unpack 0x15d778953c70492812f0718ab1c3ceef624bae77efded4033e6353701b 0x3fffffffffffffffffffffffffffffffffffffffffffff39a1b8a24461fff2d6997366e7ad7381f432152b2aca81252ea8c1919fe02dda772b9cfb697639669244fff3ad660aed476e7233dcddf972d5e2 0x7f00
def endpoint128 : State := unpack 0x15d778953d4a1aee1bf51ad64175e0b605859a0844596a2068ad2886ee 0x3ffffffffece11c801b8bb7be1c83c1fbc80afa466c2539acedc9e005d62869fe94f3029de6fdc36b2152b2aca81252ea8c1f0f76088c37924ad4694eb6b08d18ce91523c13bfe5ec2cfd55f738072b19a 0x8000
def endpoint129 : State := unpack 0x4000000000000000000000000000000000000000000000000000000001 0x250413fdf46bae89253f598862ebbcef601de12fe0647008a0824bbdbe7f6a1010248c55296e188c231685d777c0e01c9e157b2bd13ec24a6de00cfd021fe1bfcb5e3f0f96c4445e20f158d74ce898a9bb 0x8043

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece0 : CheckedPiece where
  fuel := 256
  source := endpoint0
  dest := endpoint1
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece1 : CheckedPiece where
  fuel := 256
  source := endpoint1
  dest := endpoint2
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece2 : CheckedPiece where
  fuel := 256
  source := endpoint2
  dest := endpoint3
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece3 : CheckedPiece where
  fuel := 256
  source := endpoint3
  dest := endpoint4
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece4 : CheckedPiece where
  fuel := 256
  source := endpoint4
  dest := endpoint5
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece5 : CheckedPiece where
  fuel := 256
  source := endpoint5
  dest := endpoint6
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece6 : CheckedPiece where
  fuel := 256
  source := endpoint6
  dest := endpoint7
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece7 : CheckedPiece where
  fuel := 256
  source := endpoint7
  dest := endpoint8
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece8 : CheckedPiece where
  fuel := 256
  source := endpoint8
  dest := endpoint9
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece9 : CheckedPiece where
  fuel := 256
  source := endpoint9
  dest := endpoint10
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece10 : CheckedPiece where
  fuel := 256
  source := endpoint10
  dest := endpoint11
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece11 : CheckedPiece where
  fuel := 256
  source := endpoint11
  dest := endpoint12
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece12 : CheckedPiece where
  fuel := 256
  source := endpoint12
  dest := endpoint13
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece13 : CheckedPiece where
  fuel := 256
  source := endpoint13
  dest := endpoint14
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece14 : CheckedPiece where
  fuel := 256
  source := endpoint14
  dest := endpoint15
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece15 : CheckedPiece where
  fuel := 256
  source := endpoint15
  dest := endpoint16
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece16 : CheckedPiece where
  fuel := 256
  source := endpoint16
  dest := endpoint17
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece17 : CheckedPiece where
  fuel := 256
  source := endpoint17
  dest := endpoint18
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece18 : CheckedPiece where
  fuel := 256
  source := endpoint18
  dest := endpoint19
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece19 : CheckedPiece where
  fuel := 256
  source := endpoint19
  dest := endpoint20
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece20 : CheckedPiece where
  fuel := 256
  source := endpoint20
  dest := endpoint21
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece21 : CheckedPiece where
  fuel := 256
  source := endpoint21
  dest := endpoint22
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece22 : CheckedPiece where
  fuel := 256
  source := endpoint22
  dest := endpoint23
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece23 : CheckedPiece where
  fuel := 256
  source := endpoint23
  dest := endpoint24
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece24 : CheckedPiece where
  fuel := 256
  source := endpoint24
  dest := endpoint25
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece25 : CheckedPiece where
  fuel := 256
  source := endpoint25
  dest := endpoint26
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece26 : CheckedPiece where
  fuel := 256
  source := endpoint26
  dest := endpoint27
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece27 : CheckedPiece where
  fuel := 256
  source := endpoint27
  dest := endpoint28
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece28 : CheckedPiece where
  fuel := 256
  source := endpoint28
  dest := endpoint29
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece29 : CheckedPiece where
  fuel := 256
  source := endpoint29
  dest := endpoint30
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece30 : CheckedPiece where
  fuel := 256
  source := endpoint30
  dest := endpoint31
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece31 : CheckedPiece where
  fuel := 256
  source := endpoint31
  dest := endpoint32
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece32 : CheckedPiece where
  fuel := 256
  source := endpoint32
  dest := endpoint33
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece33 : CheckedPiece where
  fuel := 256
  source := endpoint33
  dest := endpoint34
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece34 : CheckedPiece where
  fuel := 256
  source := endpoint34
  dest := endpoint35
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece35 : CheckedPiece where
  fuel := 256
  source := endpoint35
  dest := endpoint36
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece36 : CheckedPiece where
  fuel := 256
  source := endpoint36
  dest := endpoint37
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece37 : CheckedPiece where
  fuel := 256
  source := endpoint37
  dest := endpoint38
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece38 : CheckedPiece where
  fuel := 256
  source := endpoint38
  dest := endpoint39
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece39 : CheckedPiece where
  fuel := 256
  source := endpoint39
  dest := endpoint40
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece40 : CheckedPiece where
  fuel := 256
  source := endpoint40
  dest := endpoint41
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece41 : CheckedPiece where
  fuel := 256
  source := endpoint41
  dest := endpoint42
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece42 : CheckedPiece where
  fuel := 256
  source := endpoint42
  dest := endpoint43
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece43 : CheckedPiece where
  fuel := 256
  source := endpoint43
  dest := endpoint44
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece44 : CheckedPiece where
  fuel := 256
  source := endpoint44
  dest := endpoint45
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece45 : CheckedPiece where
  fuel := 256
  source := endpoint45
  dest := endpoint46
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece46 : CheckedPiece where
  fuel := 256
  source := endpoint46
  dest := endpoint47
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece47 : CheckedPiece where
  fuel := 256
  source := endpoint47
  dest := endpoint48
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece48 : CheckedPiece where
  fuel := 256
  source := endpoint48
  dest := endpoint49
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece49 : CheckedPiece where
  fuel := 256
  source := endpoint49
  dest := endpoint50
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece50 : CheckedPiece where
  fuel := 256
  source := endpoint50
  dest := endpoint51
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece51 : CheckedPiece where
  fuel := 256
  source := endpoint51
  dest := endpoint52
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece52 : CheckedPiece where
  fuel := 256
  source := endpoint52
  dest := endpoint53
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece53 : CheckedPiece where
  fuel := 256
  source := endpoint53
  dest := endpoint54
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece54 : CheckedPiece where
  fuel := 256
  source := endpoint54
  dest := endpoint55
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece55 : CheckedPiece where
  fuel := 256
  source := endpoint55
  dest := endpoint56
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece56 : CheckedPiece where
  fuel := 256
  source := endpoint56
  dest := endpoint57
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece57 : CheckedPiece where
  fuel := 256
  source := endpoint57
  dest := endpoint58
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece58 : CheckedPiece where
  fuel := 256
  source := endpoint58
  dest := endpoint59
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece59 : CheckedPiece where
  fuel := 256
  source := endpoint59
  dest := endpoint60
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece60 : CheckedPiece where
  fuel := 256
  source := endpoint60
  dest := endpoint61
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece61 : CheckedPiece where
  fuel := 256
  source := endpoint61
  dest := endpoint62
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece62 : CheckedPiece where
  fuel := 256
  source := endpoint62
  dest := endpoint63
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece63 : CheckedPiece where
  fuel := 256
  source := endpoint63
  dest := endpoint64
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece64 : CheckedPiece where
  fuel := 256
  source := endpoint64
  dest := endpoint65
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece65 : CheckedPiece where
  fuel := 256
  source := endpoint65
  dest := endpoint66
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece66 : CheckedPiece where
  fuel := 256
  source := endpoint66
  dest := endpoint67
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece67 : CheckedPiece where
  fuel := 256
  source := endpoint67
  dest := endpoint68
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece68 : CheckedPiece where
  fuel := 256
  source := endpoint68
  dest := endpoint69
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece69 : CheckedPiece where
  fuel := 256
  source := endpoint69
  dest := endpoint70
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece70 : CheckedPiece where
  fuel := 256
  source := endpoint70
  dest := endpoint71
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece71 : CheckedPiece where
  fuel := 256
  source := endpoint71
  dest := endpoint72
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece72 : CheckedPiece where
  fuel := 256
  source := endpoint72
  dest := endpoint73
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece73 : CheckedPiece where
  fuel := 256
  source := endpoint73
  dest := endpoint74
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece74 : CheckedPiece where
  fuel := 256
  source := endpoint74
  dest := endpoint75
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece75 : CheckedPiece where
  fuel := 256
  source := endpoint75
  dest := endpoint76
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece76 : CheckedPiece where
  fuel := 256
  source := endpoint76
  dest := endpoint77
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece77 : CheckedPiece where
  fuel := 256
  source := endpoint77
  dest := endpoint78
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece78 : CheckedPiece where
  fuel := 256
  source := endpoint78
  dest := endpoint79
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece79 : CheckedPiece where
  fuel := 256
  source := endpoint79
  dest := endpoint80
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece80 : CheckedPiece where
  fuel := 256
  source := endpoint80
  dest := endpoint81
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece81 : CheckedPiece where
  fuel := 256
  source := endpoint81
  dest := endpoint82
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece82 : CheckedPiece where
  fuel := 256
  source := endpoint82
  dest := endpoint83
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece83 : CheckedPiece where
  fuel := 256
  source := endpoint83
  dest := endpoint84
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece84 : CheckedPiece where
  fuel := 256
  source := endpoint84
  dest := endpoint85
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece85 : CheckedPiece where
  fuel := 256
  source := endpoint85
  dest := endpoint86
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece86 : CheckedPiece where
  fuel := 256
  source := endpoint86
  dest := endpoint87
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece87 : CheckedPiece where
  fuel := 256
  source := endpoint87
  dest := endpoint88
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece88 : CheckedPiece where
  fuel := 256
  source := endpoint88
  dest := endpoint89
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece89 : CheckedPiece where
  fuel := 256
  source := endpoint89
  dest := endpoint90
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece90 : CheckedPiece where
  fuel := 256
  source := endpoint90
  dest := endpoint91
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece91 : CheckedPiece where
  fuel := 256
  source := endpoint91
  dest := endpoint92
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece92 : CheckedPiece where
  fuel := 256
  source := endpoint92
  dest := endpoint93
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece93 : CheckedPiece where
  fuel := 256
  source := endpoint93
  dest := endpoint94
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece94 : CheckedPiece where
  fuel := 256
  source := endpoint94
  dest := endpoint95
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece95 : CheckedPiece where
  fuel := 256
  source := endpoint95
  dest := endpoint96
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece96 : CheckedPiece where
  fuel := 256
  source := endpoint96
  dest := endpoint97
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece97 : CheckedPiece where
  fuel := 256
  source := endpoint97
  dest := endpoint98
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece98 : CheckedPiece where
  fuel := 256
  source := endpoint98
  dest := endpoint99
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece99 : CheckedPiece where
  fuel := 256
  source := endpoint99
  dest := endpoint100
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece100 : CheckedPiece where
  fuel := 256
  source := endpoint100
  dest := endpoint101
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece101 : CheckedPiece where
  fuel := 256
  source := endpoint101
  dest := endpoint102
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece102 : CheckedPiece where
  fuel := 256
  source := endpoint102
  dest := endpoint103
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece103 : CheckedPiece where
  fuel := 256
  source := endpoint103
  dest := endpoint104
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece104 : CheckedPiece where
  fuel := 256
  source := endpoint104
  dest := endpoint105
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece105 : CheckedPiece where
  fuel := 256
  source := endpoint105
  dest := endpoint106
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece106 : CheckedPiece where
  fuel := 256
  source := endpoint106
  dest := endpoint107
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece107 : CheckedPiece where
  fuel := 256
  source := endpoint107
  dest := endpoint108
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece108 : CheckedPiece where
  fuel := 256
  source := endpoint108
  dest := endpoint109
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece109 : CheckedPiece where
  fuel := 256
  source := endpoint109
  dest := endpoint110
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece110 : CheckedPiece where
  fuel := 256
  source := endpoint110
  dest := endpoint111
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece111 : CheckedPiece where
  fuel := 256
  source := endpoint111
  dest := endpoint112
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece112 : CheckedPiece where
  fuel := 256
  source := endpoint112
  dest := endpoint113
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece113 : CheckedPiece where
  fuel := 256
  source := endpoint113
  dest := endpoint114
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece114 : CheckedPiece where
  fuel := 256
  source := endpoint114
  dest := endpoint115
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece115 : CheckedPiece where
  fuel := 256
  source := endpoint115
  dest := endpoint116
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece116 : CheckedPiece where
  fuel := 256
  source := endpoint116
  dest := endpoint117
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece117 : CheckedPiece where
  fuel := 256
  source := endpoint117
  dest := endpoint118
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece118 : CheckedPiece where
  fuel := 256
  source := endpoint118
  dest := endpoint119
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece119 : CheckedPiece where
  fuel := 256
  source := endpoint119
  dest := endpoint120
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece120 : CheckedPiece where
  fuel := 256
  source := endpoint120
  dest := endpoint121
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece121 : CheckedPiece where
  fuel := 256
  source := endpoint121
  dest := endpoint122
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece122 : CheckedPiece where
  fuel := 256
  source := endpoint122
  dest := endpoint123
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece123 : CheckedPiece where
  fuel := 256
  source := endpoint123
  dest := endpoint124
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece124 : CheckedPiece where
  fuel := 256
  source := endpoint124
  dest := endpoint125
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece125 : CheckedPiece where
  fuel := 256
  source := endpoint125
  dest := endpoint126
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece126 : CheckedPiece where
  fuel := 256
  source := endpoint126
  dest := endpoint127
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece127 : CheckedPiece where
  fuel := 256
  source := endpoint127
  dest := endpoint128
  verified := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def piece128 : CheckedPiece where
  fuel := 67
  source := endpoint128
  dest := endpoint129
  verified := by decide +kernel

def allPieces : List CheckedPiece := [piece0, piece1, piece2, piece3, piece4, piece5, piece6, piece7, piece8, piece9, piece10, piece11, piece12, piece13, piece14, piece15, piece16, piece17, piece18, piece19, piece20, piece21, piece22, piece23, piece24, piece25, piece26, piece27, piece28, piece29, piece30, piece31, piece32, piece33, piece34, piece35, piece36, piece37, piece38, piece39, piece40, piece41, piece42, piece43, piece44, piece45, piece46, piece47, piece48, piece49, piece50, piece51, piece52, piece53, piece54, piece55, piece56, piece57, piece58, piece59, piece60, piece61, piece62, piece63, piece64, piece65, piece66, piece67, piece68, piece69, piece70, piece71, piece72, piece73, piece74, piece75, piece76, piece77, piece78, piece79, piece80, piece81, piece82, piece83, piece84, piece85, piece86, piece87, piece88, piece89, piece90, piece91, piece92, piece93, piece94, piece95, piece96, piece97, piece98, piece99, piece100, piece101, piece102, piece103, piece104, piece105, piece106, piece107, piece108, piece109, piece110, piece111, piece112, piece113, piece114, piece115, piece116, piece117, piece118, piece119, piece120, piece121, piece122, piece123, piece124, piece125, piece126, piece127, piece128]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def compatibility : PLift (chainCompatible endpoint0 allPieces = true) := ⟨by
  decide +kernel⟩

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
def final_index : PLift ((lastState endpoint0 allPieces).1 = 2^230 + 1) := ⟨by
  decide +kernel⟩

end D5Newton230Witness



noncomputable section
namespace D5Newton230
open D5Newton D5Newton230Data D5Newton230Witness Arxiv.«2607.05739»

lemma arithmetic_quota : QuotaProperty := quota_from_signed @ArctanCert.signed_residue

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem finite_u230 (n : ℕ) (hn : 5 ≤ n) (hcap : n ≤ 2^230) : ¬IsIntegerValue n := by
  by_cases hp : n < 1024
  · exact D5ArctanExact.initial_interval n hn (by omega)
  · have he : seed = endpoint0 := by decide +kernel
    have hc : chainCompatible seed allPieces = true := by
      rw [he]
      exact compatibility.down
    have hf : 2^230 < (lastState seed allPieces).1 := by
      rw [he, final_index.down]
      omega
    exact finite_from_checked_chain arithmetic_quota (2^230) allPieces hc hf n (by omega) hcap

end D5Newton230


set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1.H1 := by
  intro n hn hN
  exact D5Newton230.finite_u230 n hn (hN.trans (by decide +kernel))
