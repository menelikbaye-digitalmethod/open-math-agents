import OMAStatements.S_oeis_a228289
import Mathlib

/-!
# Hankel congruences for Domb and Catalan–Larcombe–French numbers

Source: Zhi-Wei Sun, OEIS A228289. The registered Lean model was merged in upstream PR #47974.
Credit: @sturdy4days

The Catalan–Larcombe–French congruence holds for every odd prime.
For Domb numbers, Zhi-Hong Sun's finite binomial identity (Lemma 3.1 of
"Congruences for Domb and Almkvist–Zudilin numbers", arXiv:1302.1715)
suffices at the primes congruent to 2 modulo 3. At the primes congruent
to 1 modulo 3 the scalar evaluation follows from Mao and Liu, Theorem 1.1
of "Proof of some conjectural congruences involving Domb numbers",
arXiv:2112.00511. The last hypothesis asks for the remaining lift from the
determinant to that scalar modulo the prime square.
-/

namespace OMA.R_oeis_a228289_R1

open OMA.S_oeis_a228289

def H1 : Prop :=
  ∀ k : ℕ, domb k = ∑ j ∈ Finset.range (k/2+1),
    (4:ℤ)^(k-2*j) * (((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ) *
      ((k+j).choose (3*j):ℤ)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ x y : ℤ, (p : ℤ) = x^2 + 3*y^2 →
    (∑ k ∈ Finset.range p, (domb k : ZMod (p^2)) * ((4 : ZMod (p^2))⁻¹)^k) =
      ((4*x^2 - 2*p : ℤ) : ZMod (p^2))

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 →
    (a p : ZMod (p^2)) = (-1)^((p-1)/2) *
      ∑ k ∈ Finset.range p, (domb k : ZMod (p^2)) * ((4 : ZMod (p^2))⁻¹)^k

end OMA.R_oeis_a228289_R1

namespace PascalHankel
open Finset Polynomial Matrix

/-- Binomial translation preserves the Hankel determinant over any commutative ring. -/
theorem raw_det_transform {R : Type*} [CommRing R] (s : R) (f : ℕ → R) (n : ℕ) :
    (Matrix.of (fun i j : Fin n => ∑ k ∈ range (i.val+j.val+1),
      ((i.val+j.val).choose k : R)*s^(i.val+j.val-k)*f k)).det =
    (Matrix.of (fun i j : Fin n => f (i.val+j.val))).det := by
  nontriviality R
  let P : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => (i.val.choose j.val : R)*s^(i.val-j.val)
  have unitdet : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [P]
    · intro i j hij
      simp [P,Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
  let L : R[X] →ₗ[R] R :=
    Polynomial.lsum (fun k => (LinearMap.id : R →ₗ[R] R).smulRight (f k))
  have mono (i : ℕ) (a : R) : L (monomial i a) = a*f i := by
    change (monomial i a).sum (fun k x => x*f k) = _
    exact sum_monomial_index _ _ (zero_mul _)
  have hdeg (m : ℕ) : ((X+C s)^m).natDegree ≤ m := by simp
  have value (m : ℕ) : L ((X+C s)^m) =
      ∑ k ∈ range (m+1), (m.choose k:R)*s^(m-k)*f k := by
    change ((X+C s)^m).sum (fun k x => x*f k) = _
    rw [sum_over_range' _ (f:=fun k x => x*f k) (fun _ => zero_mul _)
      (m+1) ((hdeg m).trans_lt (by omega))]
    simp [coeff_X_add_C_pow,mul_comm]
  have expansion (i : Fin n) : (X+C s)^i.val = ∑ a : Fin n, monomial a.val (P i a) := by
    rw [as_sum_range' _ n ((hdeg i.val).trans_lt i.isLt)]
    simp only [P,Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun a => monomial a ((i.val.choose a:R)*s^(i.val-a))) n]
    simp [coeff_X_add_C_pow,mul_comm]
  have matrix_eq : Matrix.of (fun i j : Fin n => ∑ k ∈ range (i.val+j.val+1),
      ((i.val+j.val).choose k : R)*s^(i.val+j.val-k)*f k) =
      P*(Matrix.of (fun i j : Fin n => f (i.val+j.val))*Pᵀ) := by
    ext i j
    rw [Matrix.of_apply, ← value, pow_add, expansion i, expansion j]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum, map_sum, monomial_mul_monomial, mono]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  rw [matrix_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, unitdet]
  simp

end PascalHankel

namespace CLFTransform

open Finset OMA.S_oeis_a228289

theorem value (n : ℕ) :
    (∑ j ∈ range (n+1), (-8 : ℤ)^(n-j) * n.choose j * clf j) =
      if Even n then 4^(n/2) * (Nat.centralBinom (n/2) : ℤ)^2 else 0 := by

  let mon (x y : ℤ) : (AddMonoidAlgebra ℤ (ℤ × ℤ)) := AddMonoidAlgebra.single (x,y) 1

  have mon_mul (x y u v : ℤ) : mon x y * mon u v = mon (x+u) (y+v) := by
    simp [mon, AddMonoidAlgebra.single_mul_single]

  have mon_pow (x y : ℤ) (n : ℕ) : mon x y ^ n = mon (n*x) (n*y) := by
    simp [mon, AddMonoidAlgebra.single_pow]

  let line (x y : ℤ) : (AddMonoidAlgebra ℤ (ℤ × ℤ)) := mon x y + mon (-x) (-y)

  let ct : (AddMonoidAlgebra ℤ (ℤ × ℤ)) →+ ℤ := {
    toFun z := z.coeff (0,0)
    map_zero' := rfl
    map_add' _ _ := rfl }

  have ct_cmul (c : ℤ) (f : (AddMonoidAlgebra ℤ (ℤ × ℤ))) : ct ((c : (AddMonoidAlgebra ℤ (ℤ × ℤ))) * f) = c * ct f := by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul,Int.cast_id]

  have ct_mon (x y : ℤ) : ct (mon x y) = if x=0 ∧ y=0 then 1 else 0 := by
    change (AddMonoidAlgebra.single (x,y) (1:ℤ)).coeff (0,0) = _
    simp [Finsupp.single_apply, Prod.ext_iff]

  have line_pow (x y : ℤ) (n : ℕ) :
      line x y ^ n = ∑ i ∈ range (n+1), (n.choose i : (AddMonoidAlgebra ℤ (ℤ × ℤ))) *
        mon ((2 * (i:ℤ) - n) * x) ((2 * (i:ℤ) - n) * y) := by
    change (mon x y + mon (-x) (-y)) ^ n = _
    rw [add_pow]
    apply sum_congr rfl
    intro i hi
    have h : i ≤ n := by simpa using hi
    rw [mon_pow,mon_pow,mon_mul,mul_comm _ (n.choose i : (AddMonoidAlgebra ℤ (ℤ × ℤ))),Nat.cast_sub h]
    congr 2 <;> ring

  let center (n : ℕ) : ℤ :=
    if n % 2 = 0 then (n.choose (n/2) : ℤ) else 0

  have center_sum (n : ℕ) :
      (∑ i ∈ range (n+1), if 2*(i:ℤ)=n then (n.choose i : ℤ) else 0) = center n := by
    by_cases h : n%2=0
    · simp only [center,if_pos h]
      have eq (i : ℕ) : 2*(i:ℤ)=n ↔ i=n/2 := by omega
      simp_rw [eq]
      rw [sum_ite_eq',if_pos (by simp; omega)]
    · simp only [center,if_neg h]
      apply sum_eq_zero
      intro i _
      rw [if_neg (by omega)]

  have center_pair (x y u v : ℤ)
      (indep : ∀ a b : ℤ, (a*x+b*u=0 ∧ a*y+b*v=0) ↔ a=0 ∧ b=0) (n m : ℕ) :
      ct (line x y ^ n * line u v ^ m) = center n * center m := by
    rw [line_pow,line_pow,←center_sum,←center_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    rw [show (n.choose i : (AddMonoidAlgebra ℤ (ℤ × ℤ))) * _ * ((m.choose j : (AddMonoidAlgebra ℤ (ℤ × ℤ))) * _) =
      (((n.choose i * m.choose j : ℕ) : ℤ) : (AddMonoidAlgebra ℤ (ℤ × ℤ))) *
        (mon ((2 * (i:ℤ) - n)*x) ((2 * (i:ℤ) - n)*y) *
         mon ((2 * (j:ℤ) - m)*u) ((2 * (j:ℤ) - m)*v)) by push_cast; ring,
      ct_cmul,mon_mul,ct_mon]
    simp only [indep,sub_eq_zero,Nat.cast_mul]
    by_cases hi : 2*(i:ℤ)=n <;> by_cases hj : 2*(j:ℤ)=m <;> simp [hi,hj]

  let A : (AddMonoidAlgebra ℤ (ℤ × ℤ)) := 2 * (line 1 0 ^ 2 + line 0 1 ^ 2)

  have ct_A (n : ℕ) : ct (A ^ n) = clf n := by
    have ind (a b : ℤ) : (a*1+b*0=0 ∧ a*0+b*1=0) ↔ a=0 ∧ b=0 := by simp
    change ct ((2 * (line 1 0 ^ 2 + line 0 1 ^ 2)) ^ n) = _
    rw [mul_pow, show (2:(AddMonoidAlgebra ℤ (ℤ × ℤ)))^n = ((2^n : ℤ) : (AddMonoidAlgebra ℤ (ℤ × ℤ))) by norm_cast,ct_cmul, add_pow,map_sum,clf]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hd : j ≤ n := by simpa using hj
    rw [←pow_mul,←pow_mul,mul_comm _ (n.choose j : (AddMonoidAlgebra ℤ (ℤ × ℤ)))]
    rw [show (n.choose j : (AddMonoidAlgebra ℤ (ℤ × ℤ))) = ((n.choose j : ℤ) : (AddMonoidAlgebra ℤ (ℤ × ℤ))) by simp,ct_cmul,center_pair _ _ _ _ ind]
    simp [center,mul_comm,mul_assoc]

  have A_shift : A - 8 = 2 * (line 1 1 * line 1 (-1)) := by
    have mzero : mon 0 0 = 1 := by rfl
    simp only [A, line, pow_two, add_mul, mul_add, mon_mul]
    norm_num
    rw [mzero]
    ring

  have ind (a b : ℤ) : (a*1+b*1=0 ∧ a*1+b*(-1)=0) ↔ a=0 ∧ b=0 := by
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> omega
  calc
    _ = ct ((A + (-8)) ^ n) := by
      rw [add_pow,map_sum]
      apply sum_congr rfl
      intro j _
      rw [show A^j * (-8:(AddMonoidAlgebra ℤ (ℤ × ℤ)))^(n-j) * (n.choose j : (AddMonoidAlgebra ℤ (ℤ × ℤ))) =
          ((((-8:ℤ)^(n-j) * n.choose j : ℤ) : (AddMonoidAlgebra ℤ (ℤ × ℤ)))) * A^j by push_cast; ring,
        ct_cmul,ct_A]
    _ = 2^n * (center n * center n) := by
      rw [←sub_eq_add_neg,A_shift,mul_pow, show (2:(AddMonoidAlgebra ℤ (ℤ × ℤ)))^n = ((2^n : ℤ) : (AddMonoidAlgebra ℤ (ℤ × ℤ))) by norm_cast,
        ct_cmul,mul_pow,center_pair _ _ _ _ ind]
    _ = _ := by
      by_cases he : Even n
      · obtain ⟨h,rfl⟩ := he
        simp [center, Nat.centralBinom_eq_two_mul_choose, ←two_mul, pow_mul]
        ring
      · simp [center,he,Nat.even_iff.mpr.mt he]

theorem value_even (h : ℕ) :
    (∑ j ∈ range (2*h+1), (-8 : ℤ)^(2*h-j) * (2*h).choose j * clf j) =
      4^h * (Nat.centralBinom h : ℤ)^2 := by
  simpa using value (2*h)

theorem value_odd (h : ℕ) :
    (∑ j ∈ range (2*h+1+1), (-8 : ℤ)^(2*h+1-j) * (2*h+1).choose j * clf j) = 0 := by
  simpa using value (2*h+1)

end CLFTransform

/-! The column reversal on `Fin n` contributes one negative sign per pair
of opposed columns. This works for even and odd sizes and over any
commutative coefficient ring. -/
namespace A228289
open Finset Equiv.Perm

theorem sign_revPerm (n : ℕ) :
    sign (Fin.revPerm (n := n)) = (-1 : ℤˣ)^(n/2) := by
  rw [sign_eq_prod_prod_Iio]
  have row (j : Fin n) :
      (∏ i ∈ Iio j, if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) =
        (-1 : ℤˣ)^j.val := by
    calc
      _ = ∏ _i ∈ Iio j, (-1 : ℤˣ) := by
        apply prod_congr rfl
        intro i hi
        exact if_neg (by simpa only [Fin.revPerm_apply, Fin.rev_lt_rev] using
          (not_lt_of_ge (mem_Iio.mp hi).le))
      _ = _ := by simp
  simp_rw [row]
  clear row
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, ← pow_add]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [neg_one_pow_eq_pow_mod_two (n/2+n), neg_one_pow_eq_pow_mod_two ((n+1)/2)]
    congr 1
    rw [Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [he, add_zero, Nat.mod_mod, show (n+1)/2=n/2 by omega]
    · rw [ho, show (n+1)/2=n/2+1 by omega, Nat.add_mod (n/2) 1 2]

theorem det_reverse_columns {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    (M.submatrix id Fin.rev).det = (-1 : R)^(n/2) * M.det := by
  rw [show M.submatrix id Fin.rev = M.submatrix id (Fin.revPerm (n := n)) from rfl,
    Matrix.det_permute', sign_revPerm]
  simp

end A228289

/-! A Hankel determinant whose last n−1 parameters vanish is the signed
n-th power of its middle parameter. The formula remains valid over rings
with zero divisors, in particular modulo a prime square. -/

namespace A228289

theorem det_hankel_of_zero_tail {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ)
    (tail : ∀ k, n ≤ k → k ≤ 2*n-2 → f k = 0) :
    (Matrix.of (fun i j : Fin n => f (i.val+j.val))).det =
      (-1 : R)^(n/2) * f (n-1)^n := by
  let M := Matrix.of fun i j : Fin n => f (i.val+j.val)
  let U := M.submatrix id Fin.rev
  have upper : U.IsUpperTriangular := by
    intro i j h
    have hji : j.val < i.val := h
    change f (i.val+(n-(j.val+1))) = 0
    exact tail _ (by omega) (by omega)
  have middle (i : Fin n) : U i i = f (n-1) := by
    change f (i.val+(n-(i.val+1))) = f (n-1)
    congr 1
    omega
  have unreverse : U.submatrix id Fin.rev = M := by
    ext i j
    simp [U, Matrix.submatrix_apply]
  calc
    M.det = (-1:R)^(n/2) * U.det := unreverse ▸ det_reverse_columns U
    _ = _ := by rw [Matrix.det_of_isUpperTriangular upper]; simp [middle]

/-- Integer Hankel determinants with a divisible tail can be computed in
the ring of residues even when the modulus is composite. -/
theorem int_hankel_eq_mod_of_zero_tail (f : ℕ → ℤ) (n modulus : ℕ)
    (tail : ∀ k, n ≤ k → k ≤ 2*n-2 → (f k : ZMod modulus) = 0) :
    ((Matrix.of (fun i j : Fin n => f (i.val+j.val))).det : ZMod modulus) =
      (-1 : ZMod modulus)^(n/2) * (f (n-1) : ZMod modulus)^n := by
  let M := Matrix.of (fun i j : Fin n => f (i.val+j.val))
  change (Int.castRingHom (ZMod modulus)) M.det = _
  rw [RingHom.map_det]
  exact det_hankel_of_zero_tail (fun k => (f k : ZMod modulus)) n tail

end A228289

namespace CLFArithmetic

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem pred_choose {k : ℕ} (hk : k < p) :
    (((p-1).choose k : ℕ) : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (ZMod.natCast_eq_zero_iff _ _).2 ((Fact.out : p.Prime).dvd_choose_self (by omega) hk)
    have pp : p-1+1=p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
    have pascal :=  Nat.choose_succ_succ (p-1) k
    simp only [Nat.succ_eq_add_one, pp] at pascal
    rw [pascal,Nat.cast_add,ih (by omega)] at h
    rw [pow_succ]
    linear_combination h

theorem central_vanish {h : ℕ} (large : p ≤ 2*h) (small : h < p) :
    (p:ℤ)^2 ∣ (4:ℤ)^h * (((2*h).choose h : ℕ) : ℤ)^2 := by
  have congr := (ZMod.natCast_eq_natCast_iff _ _ p).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*h) (k:=h))
  have lo : (2*h) % p < h := by
    rw [Nat.mod_eq_sub_mod large,Nat.mod_eq_of_lt (by omega)]; omega
  rw [Nat.mod_eq_of_lt small,Nat.choose_eq_zero_of_lt lo,zero_mul,Nat.cast_zero] at congr
  have hnat := (ZMod.natCast_eq_zero_iff _ _).1 congr
  have hz : (p:ℤ) ∣ (((2*h).choose h : ℕ):ℤ) := by exact_mod_cast hnat
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz 2) _

theorem pow_lift {m : ℕ} {w : ℤ} (h : (m:ℤ) ∣ w-1) : w^m ≡ 1 [ZMOD (m:ℤ)^2] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.2
  have t := mul_dvd_mul (dvd_geom_sum₂_self (n:=m) (x:=w) (y:=1) h) h
  rw [geom_sum₂_mul] at t
  simpa only [←sq,one_pow] using t

theorem top_power {h : ℕ} (ho : 2 < p) (half : 2*h = p-1) :
    ((4:ℤ)^h * (((2*h).choose h : ℕ):ℤ)^2)^p ≡ 1 [ZMOD (p:ℤ)^2] := by
  have two_nz : (2 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) ho ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  have four : (4:ZMod p)^h=1 := by
    rw [show (4:ZMod p) = (2:ZMod p)^2 by norm_num,←pow_mul,half,
      ZMod.pow_card_sub_one_eq_one two_nz]
  apply pow_lift
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast
  rw [four,one_mul,half,pred_choose (by omega)]
  rw [← pow_mul, mul_comm h 2, pow_mul]
  norm_num

end CLFArithmetic

namespace CLFArithmetic

theorem det_of_parity_values (w : ℕ → ℤ)
    (we : ∀ h, w (2*h) = 4^h*(Nat.centralBinom h:ℤ)^2)
    (wo : ∀ h, w (2*h+1) = 0)
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    OMA.S_oeis_a228289.hankelDet w p ≡ (-1)^((p-1)/2) [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two ho
  obtain ⟨s,hs⟩ := odd
  have p2 : 2<p := by have := hp.two_le; omega
  have hdiv : p/2=(p-1)/2 := by omega
  have tail (k : ℕ) (lo:p≤k) (hi:k≤2*p-2) : (w k : ZMod (p^2))=0 := by
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
    · rw [show k=2*j by omega,we]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      have hz := central_vanish (p:=p) (h:=j) (by omega) (by omega)
      simpa [Nat.centralBinom] using hz
    · rw [show k=2*j+1 by omega,wo,Int.cast_zero]
  have det := A228289.int_hankel_eq_mod_of_zero_tail w p (p^2) tail
  rw [hdiv] at det
  have top := top_power (p:=p) (h:=s) p2 (by omega)
  have ztop : (w (p-1) : ZMod (p^2))^p=1 := by
    rw [show p-1=2*s by omega,we,←Int.cast_pow,←Int.cast_one]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).2
    simpa [Nat.centralBinom] using top
  rw [ztop,mul_one] at det
  have final := (ZMod.intCast_eq_intCast_iff
    (OMA.S_oeis_a228289.hankelDet w p) ((-1:ℤ)^((p-1)/2)) (p^2)).1 (by
      simpa only [OMA.S_oeis_a228289.hankelDet, Int.cast_pow,Int.cast_neg,Int.cast_one] using det)
  simpa using final

end CLFArithmetic

namespace HankelCLF

open Finset OMA.S_oeis_a228289

/-- Sun's square-modulus Hankel congruence for the Catalan–Larcombe–French numbers. -/
theorem all_odd (p : ℕ) (hp:p.Prime) (ho:p ≠ 2) :
    hankelDet clf p ≡ (-1)^((p-1)/2) [ZMOD (p:ℤ)^2] := by
  let w := fun n : ℕ => ∑ j ∈ range (n+1), (n.choose j:ℤ)*(-8:ℤ)^(n-j)*clf j
  have forms (n : ℕ) : w n =
      ∑ j ∈ range (n+1), (-8:ℤ)^(n-j)*n.choose j*clf j := by
    unfold w
    apply sum_congr rfl
    intro j _
    ring
  have deteq : hankelDet w p = hankelDet clf p := PascalHankel.raw_det_transform (-8:ℤ) clf p
  rw [← deteq]
  apply CLFArithmetic.det_of_parity_values w _ _ hp ho
  · intro h
    rw [forms,CLFTransform.value_even]
  · intro h
    rw [forms,CLFTransform.value_odd]

end HankelCLF

open Finset Matrix

namespace A228289

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A determinant gains two factors when its distinguished row and column
are divisible by one factor and their intersection is divisible by two. -/
theorem square_dvd_det_of_corner (B : Matrix ι ι ℤ) (i : ι) (p : ℤ)
    (hr : ∀ j, p ∣ B i j) (hc : ∀ j, p ∣ B j i) (hb : p ^ 2 ∣ B i i) :
    p ^ 2 ∣ B.det := by
  classical
  rw [Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  by_cases hi : σ i = i
  · have h := Finset.dvd_prod_of_mem (fun j => B (σ j) j) (Finset.mem_univ i)
    rw [hi] at h
    exact hb.trans h
  · have hij : i ≠ σ.symm i := by
      intro he
      exact hi (by simpa using congrArg σ he)
    have h := Finset.prod_dvd_prod_of_subset {i, σ.symm i} Finset.univ
      (fun k => B (σ k) k) (Finset.subset_univ _)
    simp [hij] at h
    rw [pow_two]
    exact (mul_dvd_mul (hc (σ i)) (hr (σ.symm i))).trans h

/-- A normalized integral null vector modulo p lifts determinant divisibility
to p² if its quadratic value is zero modulo p². -/
theorem square_dvd_det_of_bilinear (A : Matrix ι ι ℤ) (hA : A.IsSymm)
    (i : ι) (v : ι → ℤ) (hv : v i = 1) (p : ℤ)
    (hker : ∀ j, p ∣ (A *ᵥ v) j) (hquad : p ^ 2 ∣ dotProduct v (A *ᵥ v)) :
    p ^ 2 ∣ A.det := by
  classical
  let T := (1 : Matrix ι ι ℤ).updateCol i v
  let B := Tᵀ * (A * T)
  have ht : T.det = 1 := by
    change ((1 : Matrix ι ι ℤ).updateCol i v).det = 1
    rw [← Matrix.cramer_apply, Matrix.cramer_one]
    exact hv
  have hsym : B.IsSymm := by
    change (Tᵀ * (A * T))ᵀ = Tᵀ * (A * T)
    simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
  have hi (k : ι) : (A * T) k i = (A *ᵥ v) k := by
    simp [Matrix.mul_apply, T, Matrix.mulVec, dotProduct]
  have hcol (j : ι) : B j i = ∑ k, T k j * (A *ᵥ v) k := by
    change (Tᵀ * (A * T)) j i = _
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hi]
  have hc (j : ι) : p ∣ B j i := by
    rw [hcol]
    exact Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_right (hker k) _)
  have hr (j : ι) : p ∣ B i j := by rw [hsym.apply j i]; exact hc j
  have hb : p ^ 2 ∣ B i i := by simpa [hcol, T, dotProduct] using hquad
  have h := square_dvd_det_of_corner B i p hr hc hb
  simpa [B, Matrix.det_mul, Matrix.det_transpose, ht] using h

end A228289

open Finset Matrix
namespace A228289

/-- For a Hankel determinant at an odd size, weighted row divisibility and a
second power in the total weighted sum give a second power in the determinant.
The sums use natural-number ranges, as do both finite-difference identities. -/
theorem square_dvd_hankel_of_windows (p : ℕ) (hp : Odd p) (f : ℕ → ℤ)
    (hrow : ∀ i < p, (p : ℤ) ∣ ∑ j ∈ range p,
      4 ^ (p - 1 - i) * f (i + j) * 4 ^ (p - 1 - j))
    (htotal : (p : ℤ) ^ 2 ∣ ∑ i ∈ range p, ∑ j ∈ range p,
      4 ^ (p - 1 - i) * f (i + j) * 4 ^ (p - 1 - j)) :
    (p : ℤ) ^ 2 ∣ (Matrix.of fun i j : Fin p => f (i.val + j.val)).det := by
  classical
  have hpos : 0 < p := by obtain ⟨t, ht⟩ := hp; omega
  let d (i : Fin p) : ℤ := 4 ^ (p - 1 - i.val)
  let D := diagonal d
  let A := Matrix.of fun i j : Fin p => f (i.val + j.val)
  let B := D * A * D
  have hb (i j : Fin p) : B i j = d i * f (i.val + j.val) * d j := by
    simp [B, D, A, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsym : B.IsSymm := by
    ext i j
    simp only [transpose_apply, hb, add_comm (j : ℕ) (i : ℕ)]
    ring
  have hrow' (i : Fin p) : (p : ℤ) ∣ (B *ᵥ fun _ => (1 : ℤ)) i := by
    simpa [mulVec, dotProduct, hb, d, ← Fin.sum_univ_eq_sum_range] using hrow i i.isLt
  have ht' : (p : ℤ) ^ 2 ∣ dotProduct (fun _ => 1) (B *ᵥ fun _ => 1) := by
    simpa [mulVec, dotProduct, hb, d, ← Fin.sum_univ_eq_sum_range] using htotal
  have h := square_dvd_det_of_bilinear B hsym ⟨0, hpos⟩ (fun _ => 1) rfl _ hrow' ht'
  have hp2 : IsCoprime (p : ℤ) 2 := by
    obtain ⟨k, hk⟩ := hp
    use 1, -(k : ℤ)
    rw [hk]
    push_cast
    ring
  have hfour : IsCoprime (p : ℤ) 4 := by convert hp2.pow_right (n := 2) using 1; norm_num
  have hD : IsCoprime ((p : ℤ) ^ 2) D.det := by
    rw [show D = diagonal d from rfl, det_diagonal]
    exact IsCoprime.prod_right (fun i _ => hfour.pow)
  rw [show B = D * A * D from rfl, det_mul, det_mul] at h
  exact hD.dvd_of_dvd_mul_left (hD.dvd_of_dvd_mul_right h)

end A228289

/-! Sums of binomial windows over one index or a pair of indices.
All statements are exact in the natural numbers. -/
namespace DombInert
open Finset Finset.Nat

private theorem hockey (n k : ℕ) : ∑ i ∈ range n, i.choose k = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ',Nat.add_comm]

theorem single_window (p j k : ℕ) :
    ∑ a ∈ range p, (j+a).choose k =
      ∑ i ∈ antidiagonal k, j.choose i.1 * p.choose (i.2+1) := by
  simp_rw [Nat.add_choose_eq j]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => by rw [←mul_sum,hockey])

theorem double_window (p j k : ℕ) :
    ∑ a ∈ range p, ∑ b ∈ range p, (j+a+b).choose k =
      ∑ i ∈ antidiagonal k, ∑ t ∈ antidiagonal i.1,
        (j.choose t.1 * p.choose (t.2+1)) * p.choose (i.2+1) := by
  simp_rw [single_window p (j+_) k]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => by rw [←sum_mul,single_window,sum_mul])

theorem single_window_dvd {p : ℕ} (hp : p.Prime) (j k : ℕ) (low : k+1<p) :
    p ∣ ∑ a ∈ range p, (j+a).choose k := by
  rw [single_window]
  apply Finset.dvd_sum
  intro i hi
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  exact dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)) _

theorem double_window_dvd_sq {p : ℕ} (hp : p.Prime) (j k : ℕ) (low : k+2≤p) :
    p^2 ∣ ∑ a ∈ range p, ∑ b ∈ range p, (j+a+b).choose k := by
  rw [double_window,pow_two]
  apply Finset.dvd_sum
  intro i hi
  apply Finset.dvd_sum
  intro t ht
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  have g := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  apply Nat.mul_dvd_mul (dvd_mul_of_dvd_right _ _) _
  · exact hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)
  · exact hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)

theorem double_window_dvd {p : ℕ} (hp : p.Prime) (j k : ℕ) (mid : k+2<2*p) :
    p ∣ ∑ a ∈ range p, ∑ b ∈ range p, (j+a+b).choose k := by
  rw [double_window]
  apply Finset.dvd_sum
  intro i hi
  apply Finset.dvd_sum
  intro t ht
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  have g := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  by_cases lo : i.2+1<p
  · exact dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) lo) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)) _) _

end DombInert

namespace HankelInert


/-- The central binomial coefficient carries a factor of `p` in each copy. -/
theorem sq_dvd_transformWeight {p j : ℕ} (hp : p.Prime) (hj : j < p) (h : p ≤ 2 * j) :
    p ^ 2 ∣ ((2*j).choose j ^ 2 * (3*j).choose j : ℕ) := by
  have dvd : p ∣ (2 * j).choose j := hp.dvd_choose hj (by omega) h
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dvd 2) _

/-- In the middle interval there is a carry in the third binomial factor. -/
theorem dvd_transformWeight {p j : ℕ} (hp : p.Prime) (lo : 2 * j < p) (hi : p ≤ 3 * j) :
    p ∣ ((2*j).choose j ^ 2 * (3*j).choose j : ℕ) := by
  have dvd : p ∣ (3 * j).choose j := hp.dvd_choose (by omega) (by omega) hi
  exact dvd_mul_of_dvd_right dvd _

end HankelInert

/-! The first moment used here is the sum along the Hankel anti-diagonals,
with triangular multiplicities. Divisibility is proved term by term after
Sun's binomial transformation, using Vandermonde and hockey-stick identities. -/
namespace DombInert
open Finset HankelInert

theorem inert_row {p : ℕ} (hp : p.Prime) (inert : p%3=2) (w : ℕ → ℤ) (a : ℕ) :
    (p : ℤ) ∣ ∑ b ∈ range p, ∑ j ∈ range p,
      (w j * (((2*j).choose j ^ 2 * (3*j).choose j : ℕ) : ℤ)) * ((j+(a+b)).choose (3*j) : ℤ) := by
  rw [sum_comm]
  apply Finset.dvd_sum
  intro j hj
  have jlt := mem_range.mp hj
  simp_rw [←Nat.add_assoc, ←mul_sum]
  by_cases high : p≤2*j
  · have d := dvd_trans (dvd_pow_self p (by decide : 2≠0)) (sq_dvd_transformWeight hp jlt high)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
  by_cases mid : p≤3*j
  · have d := dvd_transformWeight hp (by omega) mid
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
  have wdiv := single_window_dvd hp (j+a) (3*j) (by omega)
  apply dvd_mul_of_dvd_right _ _
  exact_mod_cast wdiv

theorem inert_total {p : ℕ} (hp : p.Prime) (inert : p%3=2) (w : ℕ → ℤ) :
    (p : ℤ)^2 ∣ ∑ a ∈ range p, ∑ b ∈ range p, ∑ j ∈ range p,
      (w j * (((2*j).choose j ^ 2 * (3*j).choose j : ℕ) : ℤ)) * ((j+(a+b)).choose (3*j) : ℤ) := by
  conv_rhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  apply Finset.dvd_sum
  intro j hj
  have jlt := mem_range.mp hj
  simp_rw [←Nat.add_assoc, ←mul_sum]
  by_cases high : p≤2*j
  · have d := sq_dvd_transformWeight hp jlt high
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
  by_cases mid : p≤3*j
  · have d := dvd_transformWeight hp (by omega) mid
    have wdiv := double_window_dvd hp j (3*j) (by omega)
    rw [pow_two]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (by exact_mod_cast d) _) (by exact_mod_cast wdiv)
  have wdiv := double_window_dvd_sq hp j (3*j) (by omega)
  exact dvd_mul_of_dvd_right (by exact_mod_cast wdiv) _
end DombInert

namespace DombInert

open Finset OMA.S_oeis_a228289 HankelInert

/-- Scale Sun's expansion to the length of the Hankel window and extend it by zero. -/
theorem scaled_expand (sun : (∀ k : ℕ, OMA.S_oeis_a228289.domb k = ∑ j ∈ Finset.range (k/2+1),
      (4:ℤ)^(k-2*j)*(((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ)*((k+j).choose (3*j):ℤ))) {p k : ℕ} (hp : 0 < p) (hk : k ≤ 2 * (p - 1)) :
    (4 : ℤ) ^ (2 * (p - 1) - k) * domb k = ∑ j ∈ range p,
      ((4 : ℤ) ^ (2 * (p - 1) - 2 * j) * (((2*j).choose j ^ 2 * (3*j).choose j : ℕ) : ℤ)) *
        ((j + k).choose (3 * j) : ℤ) := by
  rw [sun k, mul_sum]
  let f (j : ℕ) : ℤ := (4 : ℤ) ^ (2 * (p - 1) - 2 * j) *
    (((2*j).choose j ^ 2 * (3*j).choose j : ℕ) : ℤ) * ((j + k).choose (3 * j) : ℤ)
  trans ∑ j ∈ range (k / 2 + 1), f j
  · apply sum_congr rfl
    intro j hj
    have bound := mem_range.mp hj
    have exponents : 2 * (p - 1) - k + (k - 2 * j) = 2 * (p - 1) - 2 * j := by omega
    simp only [f, ← mul_assoc, ← pow_add, exponents, Nat.add_comm k j]
  · apply sum_subset (range_subset_range.mpr (by omega))
    intro j _ hj
    have bound : k / 2 + 1 ≤ j := by simpa using hj
    have vanish : (j + k).choose (3 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [f, vanish]

end DombInert

namespace DombInert
open Finset OMA.S_oeis_a228289 HankelInert

private theorem weighted_entry (sun : (∀ k : ℕ, OMA.S_oeis_a228289.domb k = ∑ j ∈ Finset.range (k/2+1),
      (4:ℤ)^(k-2*j)*(((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ)*((k+j).choose (3*j):ℤ))) {p a b : ℕ} (ha : a<p) (hb : b<p) :
    4^(p-1-a)*domb (a+b)*4^(p-1-b) =
      ∑ j ∈ range p, ((4:ℤ)^(2*(p-1)-2*j)*(((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ))*
        ((j+(a+b)).choose (3*j):ℤ) := by
  rw [←scaled_expand sun (by omega) (by omega)]
  rw [show 2*(p-1)-(a+b)=(p-1-a)+(p-1-b) by omega,pow_add]
  ring

theorem weighted_row (sun : (∀ k : ℕ, OMA.S_oeis_a228289.domb k = ∑ j ∈ Finset.range (k/2+1),
      (4:ℤ)^(k-2*j)*(((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ)*((k+j).choose (3*j):ℤ))) {p : ℕ} (hp : p.Prime) (inert : p%3=2)
    (i : ℕ) (hi : i<p) :
    (p:ℤ) ∣ ∑ j ∈ range p, 4^(p-1-i)*domb (i+j)*4^(p-1-j) := by
  convert inert_row hp inert (fun j => (4:ℤ)^(2*(p-1)-2*j)) i using 1
  exact sum_congr rfl fun j hj => weighted_entry sun hi (mem_range.mp hj)

theorem weighted_total (sun : (∀ k : ℕ, OMA.S_oeis_a228289.domb k = ∑ j ∈ Finset.range (k/2+1),
      (4:ℤ)^(k-2*j)*(((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ)*((k+j).choose (3*j):ℤ))) {p : ℕ} (hp : p.Prime) (inert : p%3=2) :
    (p:ℤ)^2 ∣ ∑ i ∈ range p, ∑ j ∈ range p, 4^(p-1-i)*domb (i+j)*4^(p-1-j) := by
  convert inert_total hp inert (fun j => (4:ℤ)^(2*(p-1)-2*j)) using 1
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  exact weighted_entry sun (mem_range.mp hi) (mem_range.mp hj)

end DombInert

namespace DombInert
open OMA.S_oeis_a228289

/-- Inert primes in A228289, reduced to Zhi-Hong Sun's published
finite Domb coefficient identity (2015, Lemma 3.1). -/
theorem inert_branch_of_sun (sun : (∀ k : ℕ, OMA.S_oeis_a228289.domb k = ∑ j ∈ Finset.range (k/2+1),
      (4:ℤ)^(k-2*j)*(((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ)*((k+j).choose (3*j):ℤ))) (p : ℕ) (hp : p.Prime) (inert : p%3=2) :
    a p ≡ 0 [ZMOD (p:ℤ)^2] := by
  apply Int.modEq_zero_iff_dvd.mpr
  rcases hp.eq_two_or_odd with rfl | odd
  · change (2:ℤ)^2 ∣ (Matrix.of fun i j : Fin 2 => domb (i.val+j.val)).det
    rw [Matrix.det_fin_two]
    decide
  · exact A228289.square_dvd_hankel_of_windows p (Nat.odd_iff.mpr odd) domb (weighted_row sun hp inert)
      (weighted_total sun hp inert)

end DombInert

namespace OMA.R_oeis_a228289_R1

open OMA.S_oeis_a228289

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a228289.main := by
  intro sun scalar lift
  refine ⟨?_, DombInert.inert_branch_of_sun sun, HankelCLF.all_odd⟩
  intro p hp split x y representation
  have eq := lift p hp split
  rw [scalar p hp split x y representation] at eq
  have h := (ZMod.intCast_eq_intCast_iff (a p)
    ((-1:ℤ)^((p-1)/2)*(4*x^2-2*p)) (p^2)).1 (by push_cast; push_cast at eq; exact eq)
  simpa using h

end OMA.R_oeis_a228289_R1
