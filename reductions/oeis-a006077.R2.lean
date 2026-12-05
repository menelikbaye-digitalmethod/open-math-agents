import OMAStatements.S_oeis_a006077
import Mathlib

/-!
# Hankel determinants of the recurrence A006077

Credit: @sturdy4days
Source: Zhi-Wei Sun, Conjecture 3.16 in arXiv:1308.2900, and upstream PR #15089.

The translated moments vanish away from multiples of three. The first hypothesis
is their integer determinant normalization, established on the binomial model in
the public TrureTuring proof of Sun's first two assertions. The second is the
Evans–Yeung cubic binomial congruence, as recorded in Cosgrave and Dilcher,
Theorem 5 (DOI 10.4064/aa142-2-1). The third is the finite prime-field
Fermat-quotient identity from desk note #533432. The square-zero determinant
expansion below explains how that identity enters the original conjecture.
-/

namespace OMA.R_oeis_a006077_R2

def H1 : Prop :=
  let s (n : ℕ) : ℤ := if n%3=0 then (-1:ℤ)^(n/3)*
    ((2*(n/3)).choose (n/3):ℤ)*((3*(n/3)).choose (n/3):ℤ) else 0
  ∀ n : ℕ, (n%3=0 ∨ n%3=2) → ∃ k : ℕ,
    (Matrix.of (fun i j : Fin (n+1) => s (i.val+j.val))).det *
      (-1:ℤ)^((n+1)/3) = (2*(k:ℤ)+1)*6^n

def H2 : Prop :=
  ∀ p u : ℕ, ∀ x y : ℤ, p.Prime → p=3*u+1 →
    4*(p:ℤ)=x^2+27*y^2 → x%3=1 →
    x*((2*u).choose u:ℤ) ≡ (p:ℤ)-x^2 [ZMOD (p:ℤ)^2]

def H3 : Prop :=
  let c (j : ℕ) : ℤ := ((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
  ∀ p u : ℕ, p.Prime → p=3*u+1 → ∀ b : ℕ → ZMod p,
    (∀ k ≤ u, ∑ r ∈ Finset.range (k+1), (c (u-r):ZMod p)*b (k-r) =
      if k=0 then 1 else 0) →
    (∑ d ∈ Finset.range (u+1), (3:ZMod p)*d*b d*((c (u+d)/(p:ℤ):ℤ):ZMod p)) =
      (((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p)

end OMA.R_oeis_a006077_R2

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

namespace SunApery
open Polynomial Finset OMA.S_oeis_a006077

/-- The differential operator for the registered recurrence in the translated basis. -/
theorem translated_recurrence (n : ℕ) : ((n:ℚ)+3)^2 * (∑ j ∈ range (n+3+1), ((n+3).choose j : ℚ)*(-3:ℚ)^((n+3)-j)*a j) =
    -27*((n:ℚ)+2)*((n:ℚ)+1)*(∑ j ∈ range (n+1), ((n).choose j : ℚ)*(-3:ℚ)^((n)-j)*a j) := by
  let transform := fun (s : ℚ) (f : ℕ → ℚ) (m : ℕ) => ∑ j ∈ range (m+1), (m.choose j : ℚ)*s^(m-j)*f j
  change ((n:ℚ)+3)^2 * transform (-3) a (n+3) =
    -27*((n:ℚ)+2)*((n:ℚ)+1)*transform (-3) a n
  let value : ℚ[X] →ₗ[ℚ] ℚ :=
    Polynomial.lsum (fun k => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (a k))

  have value_pow (k : ℕ) : value (X^k) = a k := by
    rw [← monomial_one_right_eq_X_pow]
    change (monomial k (1:ℚ)).sum (fun i x => x*a i) = _
    simpa only [one_mul] using
      (sum_monomial_index (n:=k) (f:=fun i x => x*a i) (1:ℚ) (by simp))

  have value_shift_aux (s : ℚ) (k : ℕ) :
      value ((X+C s)^k) = transform s a k := by
    change ((X+C s)^k).sum (fun i x => x*a i) = _
    rw [sum_over_range' _ (f:=fun i x => x*a i) (fun _ => zero_mul _) (k+1) (by simp)]
    simp [transform, coeff_X_add_C_pow, mul_comm]

  have value_shift (k : ℕ) : value ((X-3)^k) = transform (-3:ℚ) a k := by
    simpa only [map_neg, C_ofNat, sub_eq_add_neg] using value_shift_aux (-3) k

  let operator : ℚ[X] →ₗ[ℚ] ℚ[X] :=
    ((LinearMap.mul ℚ ℚ[X]) ((X-3)^3+27)).comp (derivative.comp derivative) +
    ((LinearMap.mul ℚ ℚ[X]) (3*(X-3)^2)).comp derivative +
    (LinearMap.mul ℚ ℚ[X]) (X-3)

  have operator_apply (P : ℚ[X]) : operator P =
      ((X-3)^3+27)*derivative (derivative P) + 3*(X-3)^2*derivative P + (X-3)*P := rfl

  have der (P : ℚ[X]) (h : derivative P=1) (n : ℕ) :
      derivative (P^(n+1)) = C ((n:ℚ)+1)*P^n := by
    simp [derivative_pow, h]

  have der2 (P : ℚ[X]) (h : derivative P=1) (n : ℕ) :
      derivative (derivative (P^(n+2))) = C ((n:ℚ)+2)*C ((n:ℚ)+1)*P^n := by
    rw [show n+2=n+1+1 by omega, der P h, derivative_C_mul, der P h]
    push_cast
    ring

  have ordinary_image (n : ℕ) : operator (X^(n+2)) =
      (((n:ℚ)+3)^2) • X^(n+3) -
      (9*((n:ℚ)+2)^2+9*((n:ℚ)+2)+3) • X^(n+2) +
      (27*((n:ℚ)+2)^2) • X^(n+1) := by
    rw [operator_apply, der2 X derivative_X, show n+2=n+1+1 by omega, der X derivative_X]
    simp [Polynomial.smul_eq_C_mul, C_ofNat, pow_succ]
    ring

  have ordinary_eq (n : ℕ) : ((n:ℚ)+2)^2 * a (n+2) =
      (9*((n:ℚ)+1)^2+9*((n:ℚ)+1)+3)*a (n+1) - 27*((n:ℚ)+1)^2*a n := by
    conv_lhs => rw [a]
    field_simp [show (n:ℚ)+2≠0 by positivity]

  have annihilate_pow (k : ℕ) : value (operator (X^k)) = 0 := by
    obtain _|_|n := k
    · have h : operator (X^0) = X^1 - (3:ℚ) • X^0 := by
        simp [operator_apply, Polynomial.smul_eq_C_mul, C_ofNat]
      rw [h, map_sub, map_smul, value_pow, value_pow]
      norm_num [a]
    · have h : operator (X^1) = (4:ℚ) • X^2 - (21:ℚ) • X^1 + (27:ℚ) • X^0 := by
        simp [operator_apply, Polynomial.smul_eq_C_mul, C_ofNat]
        ring
      rw [h, map_add, map_sub, map_smul, map_smul, map_smul, value_pow, value_pow, value_pow]
      norm_num [a]
    · rw [ordinary_image, map_add, map_sub, map_smul, map_smul, map_smul,
        value_pow, value_pow, value_pow]
      simp only [smul_eq_mul]
      have h := ordinary_eq (n+1)
      push_cast at h
      linear_combination h

  have annihilate (P : ℚ[X]) : value (operator P) = 0 := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
          annihilate_pow, smul_zero]

  have shifted_image (n : ℕ) : operator ((X-3)^(n+2)) =
      (((n:ℚ)+3)^2) • (X-3)^(n+3) +
      (27*((n:ℚ)+2)*((n:ℚ)+1)) • (X-3)^n := by
    let Z : ℚ[X] := X-3
    have dz : derivative Z = 1 := by simp [Z]
    change operator (Z^(n+2)) = _ • Z^(n+3) + _ • Z^n
    rw [operator_apply, der2 Z dz, show n+2=n+1+1 by omega, der Z dz]
    change (Z^3+27)*(C _ * C _ * Z^n) + 3*Z^2*(C _*Z^(n+1)) + Z*Z^(n+1+1) = _
    simp [Polynomial.smul_eq_C_mul, C_ofNat, pow_succ]
    ring
  have h := annihilate ((X-3)^(n+2))
  rw [shifted_image, map_add, map_smul, map_smul, value_shift, value_shift] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

/-- Iterating the three-step recurrence leaves only signed central multinomial moments. -/
theorem sparse_iteration (b : ℕ → ℚ) (b0 : b 0=1) (b1 : b 1=0) (b2 : b 2=0)
    (rec : ∀ n : ℕ, ((n:ℚ)+3)^2*b (n+3) = -27*((n:ℚ)+2)*((n:ℚ)+1)*b n) (n : ℕ) :
    b n = if n%3=0 then (-1:ℚ)^(n/3)*((2*(n/3)).choose (n/3):ℚ)*
      ((3*(n/3)).choose (n/3):ℚ) else 0 := by
  let fac (k : ℕ) : ℚ := (k.factorial : ℚ)

  have fac_ne (k : ℕ) : fac k ≠ 0 := by
    unfold fac
    exact_mod_cast Nat.factorial_ne_zero k

  have fac_succ (k : ℕ) : fac (k+1) = ((k:ℚ)+1)*fac k := by
    simp [fac, Nat.factorial_succ]

  have choose_fac (k t : ℕ) : ((k+t).choose k : ℚ) = fac (k+t)/(fac k*fac t) := by
    have eq := Nat.choose_mul_factorial_mul_factorial (show k ≤ k+t by omega)
    rw [show k+t-k=t by omega] at eq
    apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
    simpa [fac, mul_assoc] using congrArg (fun m : ℕ => (m : ℚ)) eq

  let c (k : ℕ) : ℚ := ((2*k).choose k : ℚ)*((3*k).choose k : ℚ)

  have c_fac (k : ℕ) : c k = fac (3*k) / fac k ^ 3 := by
    unfold c
    rw [show (2*k).choose k=(k+k).choose k by congr 1; omega,
        show (3*k).choose k=(k+2*k).choose k by congr 1; omega, choose_fac k k,
        choose_fac k (2*k), show k+k=2*k by omega, show k+2*k=3*k by omega]
    field_simp [fac_ne]

  have c_succ (k : ℕ) : (3*(k:ℚ)+3)^2*c (k+1) =
      27*(3*(k:ℚ)+2)*(3*(k:ℚ)+1)*c k := by
    rw [c_fac, c_fac, show 3*(k+1)=3*k+1+1+1 by omega, fac_succ (3*k+1+1),
      fac_succ (3*k+1), fac_succ (3*k), fac_succ k]
    push_cast
    field_simp [fac_ne, show (k:ℚ)+1≠0 by positivity]
    ring
  rw [mul_assoc]
  change b n = if n%3=0 then (-1:ℚ)^(n/3)*c (n/3) else 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<3
    · interval_cases n <;> norm_num [b0, b1, b2, c]
    obtain ⟨t, rfl⟩ : ∃ t, n=t+3 := ⟨n-3, by omega⟩
    have prev := ih t (by omega)
    have hrec := rec t
    rw [prev] at hrec
    by_cases ht : t%3=0
    · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ht
      have a : (3*k+3)%3=0 := by omega
      have d : (3*k+3)/3=k+1 := by omega
      have e : 3*k/3=k := by omega
      rw [if_pos ht, e] at hrec
      rw [if_pos a, d, pow_succ]
      push_cast at hrec
      have nz : (3*(k:ℚ)+3)^2≠0 := by positivity
      apply mul_left_cancel₀ nz
      rw [hrec]
      linear_combination (-1:ℚ)^k * c_succ k
    · have a : (t+3)%3≠0 := by omega
      rw [if_neg ht, mul_zero] at hrec
      rw [if_neg a]
      exact (mul_eq_zero.mp hrec).resolve_left (by positivity)

/-- The translated moments vanish away from multiples of three. -/
theorem transform_moment (n : ℕ) : (∑ j ∈ range (n+1), ((n).choose j : ℚ)*(-3:ℚ)^((n)-j)*a j) =
    if n%3=0 then (-1:ℚ)^(n/3)*((2*(n/3)).choose (n/3):ℚ)*((3*(n/3)).choose (n/3):ℚ)
    else 0 := by
  apply sparse_iteration (fun n => (∑ j ∈ range (n+1), ((n).choose j : ℚ)*(-3:ℚ)^((n)-j)*a j)) _ _ _ translated_recurrence n <;>
    norm_num [Finset.sum_range_succ, Nat.choose, a]

/-- If d does not divide n(n+1), every permutation uses at least one
position (i,j) whose coordinate sum is not divisible by d. -/
theorem permutation_off_residue (d n : ℕ) (miss : ¬ d ∣ (n+1)*n)
    (e : Equiv.Perm (Fin (n+1))) : ∃ i, ¬d ∣ (e i).val+i.val := by
  by_contra! all
  have hsum : d ∣ ∑ i : Fin (n+1), ((e i).val + i.val) :=
    Finset.dvd_sum fun i _ => all i
  rw [sum_add_distrib, Equiv.sum_comp e (fun i : Fin (n+1) => i.val), ← mul_two,
    Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two] at hsum
  exact miss (by simpa using hsum)

/-- A Hankel moment sequence supported on multiples of d has zero determinant
whenever d does not divide the total coordinate sum in the determinant. -/
theorem sparse_hankel_zero {R : Type*} [CommRing R] (f : ℕ → R) (d n : ℕ)
    (sparse : ∀ k, ¬d ∣ k → f k=0) (miss : ¬d∣(n+1)*n) :
    (Matrix.of fun i j : Fin (n+1) => f (i.val+j.val)).det=0 := by
  classical
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro e _
  obtain ⟨i, hi⟩ := permutation_off_residue d n miss e
  have z : (∏ j : Fin (n+1), f ((e j).val+j.val))=0 :=
    prod_eq_zero (mem_univ i) (sparse _ hi)
  simp only [Matrix.of_apply, z, smul_zero]

/-- Every determinant term has an entry outside the support, as in the
zero case credited to C. Krattenthaler in Sun, arXiv:1308.2900v6, Conjecture 3.16. -/
theorem registered_zero (n : ℕ) (residue : n%3=1) : W n=0 := by
  change (Matrix.of fun i j : Fin (n+1) => a (i.val+j.val)).det=0
  rw [← PascalHankel.raw_det_transform (-3:ℚ) a (n+1)]
  apply sparse_hankel_zero (fun n => (∑ j ∈ range (n+1), ((n).choose j : ℚ)*(-3:ℚ)^((n)-j)*a j)) 3 n
  · intro k hk
    rw [transform_moment, if_neg (fun h => hk (Nat.dvd_of_mod_eq_zero h))]
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [Nat.mul_mod, residue, show (n+1)%3=2 by omega] at hz
    contradiction

end SunApery

namespace A006077Prime

open Finset OMA.S_oeis_a006077

/-- Integer determinant equal to the registered rational determinant at every index. -/
theorem integral_det (n : ℕ) :
    let s : ℕ → ℤ := fun k : ℕ => if k%3=0 then (-1:ℤ)^(k/3)*((2*(k/3)).choose (k/3):ℤ)*((3*(k/3)).choose (k/3):ℤ) else 0
    W n = ((Matrix.of fun i j : Fin (n+1) => s (i.val+j.val)).det : ℚ) := by
  let s : ℕ → ℤ := fun k : ℕ => if k%3=0 then (-1:ℤ)^(k/3)*((2*(k/3)).choose (k/3):ℤ)*((3*(k/3)).choose (k/3):ℤ) else 0
  change (Matrix.of fun i j : Fin (n+1) => a (i.val+j.val)).det =
    ((Matrix.of fun i j : Fin (n+1) => s (i.val+j.val)).det : ℚ)
  rw [← PascalHankel.raw_det_transform (-3:ℚ) a (n+1)]
  have moments (k : ℕ) : (∑ j ∈ range (k+1), ((k).choose j : ℚ)*(-3:ℚ)^((k)-j)*a j) = (s k : ℚ) := by
    rw [SunApery.transform_moment]
    by_cases h : k%3=0 <;> simp [s,h]
  simp_rw [moments]
  exact (Int.cast_det _).symm

end A006077Prime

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

namespace SplitDomb
open Matrix Finset

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem square_zero_product (ε : R) (sq : ε*ε=0) (f : ι → R) (s : Finset ι) :
    ∏ i ∈ s, (1+ε*f i) = 1+ε*∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,ih]
    linear_combination (f i * ∑ j ∈ s, f j) * sq

/-- Exact first-order determinant identity over any commutative ring with a
square-zero element, including p in ℤ/p²ℤ. -/
theorem det_one_add_square_zero (ε : R) (sq : ε*ε=0) (M : Matrix ι ι R) :
    (1 + ε • M).det = 1+ε*M.trace := by
  classical
  let A := (1 + ε • M : Matrix ι ι R)
  have off (i j : ι) (hne : i≠j) : A i j = ε*M i j := by simp [A,one_apply,hne]
  have vanish (σ : Equiv.Perm ι) (hn : σ≠1) : (∏ i, A (σ i) i)=0 := by
    obtain ⟨i,hi⟩ : ∃ i, σ i≠i := by
      by_contra! hf
      exact hn (Equiv.ext fun j => hf j)
    have hij : i ≠ σ.symm i := by
      intro he
      exact hi (by simpa using congrArg σ he)
    have divis := Finset.prod_dvd_prod_of_subset {i,σ.symm i} Finset.univ
      (fun k => A (σ k) k) (Finset.subset_univ _)
    have zero : (∏ k ∈ ({i, σ.symm i} : Finset ι), A (σ k) k) = 0 := by
      simp only [Finset.prod_pair hij,Equiv.apply_symm_apply,off _ _ hi,off _ _ hij]
      linear_combination (M (σ i) i * M i (σ.symm i)) * sq
    rw [zero] at divis
    exact zero_dvd_iff.mp divis
  change A.det = _
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simpa [A, Matrix.trace] using square_zero_product ε sq (fun i => M i i) Finset.univ
  · intro σ _ hn
    simp [vanish σ hn]
  · simp

/-- First-order expansion at an invertible matrix over a square-zero ideal. -/
theorem det_add_square_zero (ε : R) (sq : ε*ε=0) (U G L : Matrix ι ι R) (inverse : U*G=1) :
    (U+ε•L).det = U.det * (1+ε*(G*L).trace) := by
  have hmat : U*(1+ε•(G*L)) = U+ε•L := by rw [mul_add,mul_one,Matrix.mul_smul,
    ← Matrix.mul_assoc,inverse, one_mul]
  rw [← hmat, Matrix.det_mul, det_one_add_square_zero ε sq]

end SplitDomb

namespace SplitDomb
open Matrix Finset
variable {R : Type*} [CommRing R]

private theorem bounded_sum (n : ℕ) (i j : ℕ) (hj : j ≤ n) (f : ℕ → R) :
    ∑ k ∈ range n, (if i ≤ k ∧ k < j then f k else 0) =
      ∑ k ∈ range (j-i), f (i+k) := by
  rw [← sum_filter]
  have eq : (range n).filter (fun k => i ≤ k ∧ k < j) = Finset.Ico i j := by
    ext k
    simp
    omega
  rw [eq, sum_Ico_eq_sum_range]

/-- Finite, scalar convolution suffices to construct the triangular inverse. -/
theorem upper_inverse {n : ℕ} (h g : ℕ → R)
    (inv : ∀ k < n, ∑ r ∈ range (k+1), h r*g (k-r) = if k=0 then 1 else 0) :
    (Matrix.of (fun i j : Fin n => if i.val ≤ j.val then h (j.val-i.val) else 0)) * (Matrix.of (fun i j : Fin n => if i.val ≤ j.val then g (j.val-i.val) else 0)) = 1 := by
  ext i j
  rw [mul_apply,Matrix.one_apply]
  by_cases hij : i.val ≤ j.val
  · let d := j.val-i.val
    have hd : d<n := by dsimp [d]; omega
    let F (k : ℕ) := h (k-i.val)*g (j.val-k)
    trans ∑ k ∈ range n, if i.val ≤ k ∧ k < j.val+1 then F k else 0
    · rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro k _
      simp only [Matrix.of_apply,F]
      split_ifs <;> first | rfl | (exfalso; omega) | simp
    rw [bounded_sum _ _ _ (by omega)]
    have len : j.val+1-i.val=d+1 := by dsimp [d]; omega
    rw [len]
    have same : (∑ k ∈ range (d+1), F (i.val+k)) = ∑ k ∈ range (d+1), h k*g (d-k) := by
      apply sum_congr rfl
      intro k _
      simp [F,d,Nat.sub_sub]
    rw [same,inv _ hd]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | dsimp [d] at *; omega
  · have ne : i ≠ j := fun he => hij (he ▸ le_refl _)
    rw [if_neg ne]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | simp

private theorem row_tail {n : ℕ} (g e : ℕ → R) (i : Fin n) :
    ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then g (j.val-i.val) else 0)) * ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then e (j.val-i.val) else 0)))ᵀ) i i = ∑ k ∈ range (n-i.val), g k*e k := by
  rw [mul_apply]
  trans ∑ k ∈ range n, if i.val ≤ k ∧ k < n then g (k-i.val)*e (k-i.val) else 0
  · rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    simp only [Matrix.of_apply,Matrix.transpose_apply]
    by_cases le : i.val ≤ k.val
    · rw [if_pos le,if_pos le,if_pos ⟨le,k.isLt⟩]
    · rw [if_neg le,if_neg le,if_neg (fun h => le h.1),zero_mul]
  rw [bounded_sum _ _ _ le_rfl]
  simp

private theorem staircase (q : ℕ → R) (n : ℕ) :
    ∑ i ∈ range n, ∑ k ∈ range (n-i), q k = ∑ k ∈ range n, (n-k:ℕ)*q k := by
  have pad (i : ℕ) :
      ∑ k ∈ range (n-i), q k = ∑ k ∈ range n, if k < n-i then q k else 0 := by
    rw [←sum_filter]
    congr 1
    ext k
    simp
    omega
  simp_rw [pad]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have cond (i : ℕ) : k < n-i ↔ i < n-k := by omega
  simp_rw [cond]
  rw [←sum_filter]
  have eq : (range n).filter (fun i => i<n-k) = range (n-k) := by ext i; simp; omega
  simp [eq]

theorem upper_lower_trace (g e : ℕ → R) (n : ℕ) :
    ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then g (j.val-i.val) else 0)) * ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then e (j.val-i.val) else 0)))ᵀ).trace = ∑ k ∈ range n, (n-k:ℕ)*(g k*e k) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, row_tail]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range (n-i), g k*e k) n]
  exact staircase _ _

/-- Exact scalar first-order determinant of an upper Toeplitz matrix plus
a lower Toeplitz perturbation in a square-zero ideal. -/
theorem toeplitz_lift {n : ℕ} (ε : R) (square : ε*ε=0) (h g e : ℕ → R)
    (inv : ∀ k < n, ∑ r ∈ range (k+1), h r*g (k-r) = if k=0 then 1 else 0) :
    ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then h (j.val-i.val) else 0)) + ε • ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then e (j.val-i.val) else 0)))ᵀ).det =
    (h 0)^n * (1+ε*(∑ k ∈ range n, (n-k:ℕ)*(g k*e k))) := by
  rw [det_add_square_zero ε square _ ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then g (j.val-i.val) else 0))) _ (upper_inverse h g inv),
    upper_lower_trace, Matrix.det_of_isUpperTriangular]
  · simp
  · intro i j hij
    exact if_neg (show ¬i.val ≤ j.val from Nat.not_le.mpr hij)

end SplitDomb

namespace SplitDomb
open Matrix Finset

/-- The first-order formula directly for a Hankel matrix whose carried
anti-diagonals belong to the square-zero ideal generated by ε. -/
theorem hankel_lift {R : Type*} [CommRing R] {n : ℕ} (ε : R) (square : ε*ε=0)
    (v g e : ℕ → R) (e0 : e 0=0)
    (tail : ∀ k, 0 < k → k < n → v (n-1+k) = ε * e k)
    (inv : ∀ k < n, ∑ r ∈ range (k+1), v (n-1-r)*g (k-r) = if k=0 then 1 else 0) :
    (Matrix.of (fun i j : Fin n => v (i.val+j.val))).det =
      (-1:R)^(n/2) * (v (n-1))^n * (1+ε*(∑ k ∈ range n, (n-k:ℕ)*(g k*e k))) := by
  let h (k : ℕ) := v (n-1-k)
  let T := (Matrix.of (fun i j : Fin n => if i.val ≤ j.val then h (j.val-i.val) else 0)) + ε • ((Matrix.of (fun i j : Fin n => if i.val ≤ j.val then e (j.val-i.val) else 0)))ᵀ
  have he : Matrix.of (fun i j : Fin n => v (i.val+j.val)) = T.submatrix id Fin.rev := by
    ext i j
    simp only [Matrix.of_apply,T,Matrix.submatrix_apply,id_eq,Matrix.add_apply,Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    split_ifs <;> rename_i h1 h2
    · have hz : i.val - (n - (j.val+1))=0 := by omega
      have ne : n-1-(n-(j.val+1)-i.val) = i.val+j.val := by omega
      simp [h,e0,hz,ne]
    · have ne : n-1-(n-(j.val+1)-i.val) = i.val+j.val := by omega
      simp [h,ne]
    · have hk : 0 < i.val-(n-(j.val+1)) := by omega
      have lt : i.val-(n-(j.val+1))<n := by omega
      have he' : n-1+(i.val-(n-(j.val+1)))=i.val+j.val := by omega
      simpa [he'] using tail _ hk lt
    · omega
  rw [he,A228289.det_reverse_columns]
  dsimp only [T]
  rw [toeplitz_lift ε square h g e inv]
  simp [h,mul_assoc]

end SplitDomb

namespace A006077Prime
open Finset Matrix

/-- After translating the Hankel moments by -3, the split-prime determinant
depends on u+1 reciprocal coefficients and u nonzero upper diagonals. -/
theorem sparse_prime_square_compressed {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    let sparse (n : ℕ) : ℤ :=
      if n%3=0 then (-1:ℤ)^(n/3)*((2*(n/3)).choose (n/3):ℤ)*((3*(n/3)).choose (n/3):ℤ) else 0
    let cubicCoeff (j : ℕ) : ℤ := ((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
    ∃ b : ℕ → ZMod (p^2),
    (∀ k ≤ u, ∑ r ∈ range (k+1), (cubicCoeff (u-r):ZMod (p^2))*b (k-r) =
      if k=0 then 1 else 0) ∧
    (((Matrix.of fun i j : Fin p => sparse (i.val+j.val)).det : ℤ) : ZMod (p^2)) =
      (-1)^(p/2)*(cubicCoeff u:ZMod (p^2))^p *
      (1+(p:ZMod (p^2))*∑ d ∈ range (u+1), ((p-3*d:ℕ):ZMod (p^2))*(b d*
        (if d=0 then 0 else ((cubicCoeff (u+d)/(p:ℤ):ℤ):ZMod (p^2))))) := by
  intro sparse cubicCoeff
  have tail_dvd {p u n : ℕ} (hp : p.Prime) (split : p = 3*u+1)
      (lo : p ≤ n) (hi : n ≤ 2*p-2) : (p:ℤ) ∣ sparse n := by
    by_cases hn : n%3=0
    · let j := n/3
      have he : 3*j=n := by dsimp [j]; omega
      have small : j<p := by omega
      simp only [sparse, hn, if_true, ← show j = n/3 from rfl]
      by_cases mid : p≤2*j
      · have h := hp.dvd_choose (a:=j) (b:=2*j) small (by omega) mid
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast h) _) _
      · have h := hp.dvd_choose (a:=j) (b:=3*j) small (by omega) (by omega)
        exact dvd_mul_of_dvd_right (by exact_mod_cast h) _
    · simp [sparse,hn]

  have head_unit {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
      IsUnit (sparse (p-1) : ZMod (p^2)) := by
    have chose {n : ℕ} (hn : n<p) (hu : u≤n) : IsUnit (n.choose u : ZMod (p^2)) := by
      apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).2
      intro hd
      apply (not_le.mpr hn : ¬p≤n)
      apply hp.dvd_factorial.mp
      rw [←Nat.choose_mul_factorial_mul_factorial hu]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    simp only [sparse,show (p-1)%3=0 by omega, if_true,show (p-1)/3=u by omega,
      Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    exact ((isUnit_one.neg.pow _).mul (chose (by omega) (by omega))).mul (chose (by omega) (by omega))

  have inverse_series {R : Type} [CommRing R] (h : ℕ → R) (hu : IsUnit (h 0)) :
      ∃ g : ℕ → R, ∀ k, ∑ r ∈ range (k+1), h r*g (k-r) = if k=0 then 1 else 0 := by
    let F := PowerSeries.mk h
    have unitF : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [F] using hu)
    obtain ⟨u, he⟩ := unitF
    let G : PowerSeries R := ↑u⁻¹
    have inv : F*G=1 := by rw [←he]; exact u.mul_inv
    refine ⟨fun k => PowerSeries.coeff k G, fun k => ?_⟩
    have eq := congrArg (PowerSeries.coeff k) inv
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,PowerSeries.coeff_one] at eq
    simpa [F] using eq


  have sparse_prime_square {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
      ∃ g : ℕ → ZMod (p^2),
        (∀ k, ∑ r ∈ range (k+1), (sparse (p-1-r):ZMod (p^2))*g (k-r) = if k=0 then 1 else 0) ∧
        (((Matrix.of fun i j : Fin p => sparse (i.val+j.val)).det : ℤ) : ZMod (p^2)) =
        (-1)^(p/2)*(sparse (p-1):ZMod (p^2))^p *
        (1+(p:ZMod (p^2))*∑ k ∈ range p, ((p-k:ℕ):ZMod (p^2))*(g k*
          (if k=0 then 0 else ((sparse (p-1+k)/(p:ℤ):ℤ):ZMod (p^2))))) := by
    obtain ⟨g, hg⟩ := inverse_series (fun r => (sparse (p-1-r):ZMod (p^2)))
      (by simpa using head_unit hp split)
    refine ⟨g,hg,?_⟩
    rw [Int.cast_det]
    apply SplitDomb.hankel_lift (n:=p) (p:ZMod (p^2)) (v:=fun k => (sparse k:ZMod (p^2))) (g:=g)
      (e:=fun k => if k=0 then 0 else ((sparse (p-1+k)/(p:ℤ):ℤ):ZMod (p^2)))
    · rw [←Nat.cast_mul,←pow_two,ZMod.natCast_self]
    · simp
    · intro k hk hl
      rw [if_neg hk.ne']
      have hd := tail_dvd hp split (n:=p-1+k) (by have := hp.pos; omega) (by omega)
      exact_mod_cast congrArg (Int.castRingHom (ZMod (p^2))) (Int.mul_ediv_cancel' hd).symm
    · exact fun k _ => hg k

  have sparse_three (j : ℕ) : sparse (3*j)=(-1:ℤ)^j*cubicCoeff j := by
    simp [sparse,cubicCoeff,mul_assoc]

  have sum_thirds {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ)
      (zero : ∀ k < 3*n+1, k%3≠0 → f k=0) :
      ∑ k ∈ range (3*n+1), f k = ∑ d ∈ range (n+1), f (3*d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 3*(n+1)+1=3*n+1+1+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
        ih (fun k hk => zero k (by omega))]
      rw [zero (3*n+1) (by omega) (by omega),zero (3*n+1+1) (by omega) (by omega)]
      conv_rhs => rw [sum_range_succ]
      simp [Nat.mul_succ]

  have tail_coeff_dvd {p u d : ℕ} (hp : p.Prime) (split : p=3*u+1)
      (hd : 0<d) (hdu : d≤u) : (p:ℤ) ∣ cubicCoeff (u+d) := by
    let j := u+d
    have small : j<p := by dsimp [j]; omega
    unfold cubicCoeff
    by_cases mid : p ≤ 2*j
    · have h := hp.dvd_choose (a:=j) (b:=2*j) small (by omega) mid
      exact dvd_mul_of_dvd_left (by exact_mod_cast h) _
    · have h := hp.dvd_choose (a:=j) (b:=3*j) small (by omega) (by dsimp [j]; omega)
      exact dvd_mul_of_dvd_right (by exact_mod_cast h) _

  have compressed_inverse {p u : ℕ} (split : p=3*u+1) (even : Even u)
      (g : ℕ → ZMod (p^2))
      (inv : ∀ k, ∑ r ∈ range (k+1), (sparse (p-1-r):ZMod (p^2))*g (k-r) = if k=0 then 1 else 0)
      {k : ℕ} (hk : k≤u) :
      ∑ r ∈ range (k+1), (cubicCoeff (u-r):ZMod (p^2))*((-1)^(k-r)*g (3*(k-r))) =
        if k=0 then 1 else 0 := by
    let R := ZMod (p^2)
    let F (l : ℕ) : R := (sparse (p-1-l):R)*g (3*k-l)
    have cut : (∑ l ∈ range (3*k+1), F l) = ∑ r ∈ range (k+1), F (3*r) := by
      apply sum_thirds
      intro l hl hn
      have h : (p-1-l)%3≠0 := by omega
      simp [F,sparse,h]
    have hrec : (∑ r ∈ range (k+1), F (3*r)) = if 3*k=0 then 1 else 0 :=
      cut.symm.trans (inv (3*k))
    calc
      _ = ∑ r ∈ range (k+1), (-1:R)^k * F (3*r) := by
        apply sum_congr rfl
        intro r hr
        have hru : r≤u := by have := mem_range.mp hr; omega
        have hrk : r≤k := by have := mem_range.mp hr; omega
        have signs : (-1:R)^k * (-1:R)^(u-r) = (-1:R)^(k-r) := by
          rw [← pow_add]
          apply neg_one_pow_congr
          simp only [Nat.even_iff] at even ⊢
          omega
        rw [show F (3*r)=(sparse (3*(u-r)):R)*g (3*(k-r)) by
          dsimp [F]; rw [show p-1-3*r=3*(u-r) by omega,show 3*k-3*r=3*(k-r) by omega],
          sparse_three]
        dsimp only [R] at *
        push_cast
        rw [← signs]
        ring
      _ = (-1:R)^k * (if 3*k=0 then 1 else 0) := by rw [←mul_sum,hrec]
      _ = _ := by by_cases he : k=0 <;> simp [he]
  have even : Even u := by
    obtain ⟨a,e⟩ := hp.odd_of_ne_two (by omega)
    rw [Nat.even_iff]
    omega
  let R := ZMod (p^2)
  obtain ⟨g, hg, det⟩ := sparse_prime_square hp split
  let b (d : ℕ) : R := (-1:R)^d*g (3*d)
  refine ⟨b,fun k hk => compressed_inverse split even g hg hk,?_⟩
  have head : sparse (p-1)=cubicCoeff u := by
    rw [show p-1=3*u by omega,sparse_three,even.neg_one_pow,one_mul]
  rw [det,head]
  congr 3
  let F (k : ℕ) : R := ((p-k:ℕ):R)*(g k*
    (if k=0 then 0 else ((sparse (p-1+k)/(p:ℤ):ℤ):R)))
  change (∑ k ∈ range p, F k) = _
  have trim : (∑ k ∈ range p, F k) = ∑ d ∈ range (u+1), F (3*d) := by
    conv_lhs => arg 1; rw [split]
    apply sum_thirds
    intro k hk hz
    have h : (p-1+k)%3≠0 := by omega
    simp [F, sparse, h]
  rw [trim]
  apply sum_congr rfl
  intro d hd
  have hdu : d≤u := by have := mem_range.mp hd; omega
  change F (3*d) = ((p-3*d:ℕ):R)*(b d*(if d=0 then 0 else ((cubicCoeff (u+d)/(p:ℤ):ℤ):R)))
  by_cases hz : d=0
  · simp [hz,F]
  have hdvd := tail_coeff_dvd hp split (by omega : 0<d) hdu
  simp only [F,show 3*d≠0 by omega,hz,if_false,show p-1+3*d=3*(u+d) by omega,sparse_three,
      Int.mul_ediv_assoc _ hdvd, pow_add,even.neg_one_pow,one_mul,b]
  dsimp only [R] at *
  push_cast
  ring

end A006077Prime

namespace A006077Scalar
open Finset Matrix

theorem pred_choose {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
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

theorem pow_lift {m : ℕ} {w : ℤ} (h : (m:ℤ) ∣ w-1) : w^m ≡ 1 [ZMOD (m:ℤ)^2] := by
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.2
  have t := mul_dvd_mul (dvd_geom_sum₂_self (n:=m) (x:=w) (y:=1) h) h
  rw [geom_sum₂_mul] at t
  simpa only [←sq,one_pow] using t

theorem head_power {p u : ℕ} (hp : p.Prime) (split : p=3*u+1) :
    let sparse (n : ℕ) : ℤ := if n%3=0 then (-1:ℤ)^(n/3)*((2*(n/3)).choose (n/3):ℤ)*((3*(n/3)).choose (n/3):ℤ) else 0
    (sparse (p-1): ZMod (p^2))^p = ((2*u).choose u : ZMod (p^2))^p := by
  intro sparse
  let : Fact p.Prime := ⟨hp⟩
  let c : ℤ := (-1:ℤ)^u*((3*u).choose u : ℤ)
  have cc : (c : ZMod p)=1 := by
    simp only [c,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    have t := pred_choose (p:=p) (k:=u) (by omega)
    rw [show p-1=3*u by omega] at t
    rw [t,←mul_pow]
    simp
  have dv : (p:ℤ) ∣ c-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using sub_eq_zero.mpr cc)
  have liftP : (c : ZMod (p^2))^p=1 := by
    have := pow_lift dv
    have hh := (ZMod.intCast_eq_intCast_iff (c^p) 1 (p^2)).2 (by simpa using this)
    simpa using hh
  have ce : sparse (p-1) = c*((2*u).choose u : ℤ) := by
    simp only [sparse,show (p-1)%3=0 by omega,if_true,show (p-1)/3=u by omega,c]
    ring
  rw [ce,Int.cast_mul,Int.cast_natCast,mul_pow,liftP,one_mul]

theorem cancels_iff_fermat {p : ℕ} (hp : p.Prime) {b : ℕ} (unit : ¬p∣b) (s : ℤ) :
    (b:ZMod (p^2))^p*(1-(p:ZMod (p^2))*(s:ZMod (p^2))) = (b:ZMod (p^2)) ↔
    (s : ZMod p) = ((((b:ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let q : ℤ := ((b:ℤ)^(p-1)-1)/(p:ℤ)
  have hq : (b:ℤ)^(p-1)-1 = (p:ℤ)*q := by
    apply (Int.mul_ediv_cancel' _).symm
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    have nz : (b:ZMod p) ≠ 0 := fun h => unit ((ZMod.natCast_eq_zero_iff b p).1 h)
    simpa using sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one nz)
  have hqr : (b:ZMod (p^2))^(p-1)=1+(p:ZMod (p^2))*(q:ZMod (p^2)) := by
    have eq := congrArg (Int.castRingHom (ZMod (p^2))) (show (b:ℤ)^(p-1)=1+(p:ℤ)*q by linarith)
    simpa using eq
  have nil : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have rewrite_left : (b:ZMod (p^2))^p*(1-(p:ZMod (p^2))*(s:ZMod (p^2))) =
      (b:ZMod (p^2))*(1+(p:ZMod (p^2))*((q:ZMod (p^2))-(s:ZMod (p^2)))) := by
    have exp : (b:ZMod (p^2))^p = (b:ZMod (p^2))^(p-1)*b := by
      rw [←pow_succ,Nat.sub_add_cancel hp.one_le]
    rw [exp,hqr]
    linear_combination -((b:ZMod (p^2))*(q:ZMod (p^2))*(s:ZMod (p^2)))*nil
  have hunit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).2 unit
  rw [rewrite_left]
  constructor
  · intro h
    have cc : (p:ZMod (p^2))*((q:ZMod (p^2))-(s:ZMod (p^2)))=0 := by
      have hh := hunit.mul_right_inj.mp (h.trans (mul_one (b:ZMod (p^2))).symm)
      linear_combination hh
    have div : (p:ℤ)^2 ∣ (p:ℤ)*(q-s) := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((p:ℤ)*(q-s)) (p^2)).1 (by simpa using cc)
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
    rw [sq] at div
    exact (mul_dvd_mul_iff_left (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero)).mp div
  · intro h
    have dh : (p:ℤ) ∣ q-s := (ZMod.intCast_eq_intCast_iff_dvd_sub s q p).1 h
    have div : (p:ℤ)^2 ∣ (p:ℤ)*(q-s) := by rw [sq]; exact mul_dvd_mul_left _ dh
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p:ℤ)*(q-s)) (p^2)).2 (by exact_mod_cast div)
    simp at z
    simp [z]

end A006077Scalar

namespace A006077Scalar
open Finset Matrix OMA.S_oeis_a006077

theorem registered_fermat_criterion (p u : ℕ) (hp : p.Prime) (split : p=3*u+1) :
    let cubicCoeff (j : ℕ) : ℤ := ((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
    ∃ (m : ℤ) (b : ℕ → ZMod (p^2)), W (p-1)=(m:ℚ) ∧
      (∀ k ≤ u, ∑ r ∈ range (k+1), (cubicCoeff (u-r):ZMod (p^2))*b (k-r) =
        if k=0 then 1 else 0) ∧
      ((m : ZMod (p^2)) = (-1)^(p/2)*((2*u).choose u : ZMod (p^2)) ↔
        (∑ d ∈ range (u+1), (3:ZMod p)*d*((b d).val:ZMod p)*((cubicCoeff (u+d)/(p:ℤ):ℤ):ZMod p)) =
        (((((2*u).choose u : ℤ)^(p-1)-1)/(p:ℤ):ℤ):ZMod p)) := by
  intro cubicCoeff
  let sparse (n : ℕ) : ℤ := if n%3=0 then (-1:ℤ)^(n/3)*((2*(n/3)).choose (n/3):ℤ)*((3*(n/3)).choose (n/3):ℤ) else 0
  have : NeZero p := ⟨hp.ne_zero⟩
  let m : ℤ := (Matrix.of fun i j : Fin p => sparse (i.val+j.val)).det
  obtain ⟨b,rec,ev⟩ := A006077Prime.sparse_prime_square_compressed hp split
  have wm : W (p-1)=(m:ℚ) := by
    have it : W (p-1) = ((Matrix.of fun i j : Fin (p-1+1) => sparse (i.val+j.val)).det : ℚ) := A006077Prime.integral_det (p-1)
    have sz : p-1+1=p := by have := hp.pos; omega
    rw [sz] at it
    exact it
  refine ⟨m,b,wm,rec,?_⟩
  have even : Even u := by
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    rw [Nat.even_iff]; omega
  have head : sparse (p-1) = cubicCoeff u := by
    simp [sparse, cubicCoeff, show (p-1)/3=u by omega,show (p-1)%3=0 by omega,even.neg_one_pow]
  change (m:ZMod (p^2)) = (-1)^(p/2)*(cubicCoeff u:ZMod (p^2))^p *
      (1+(p:ZMod (p^2))*∑ d ∈ range (u+1), ((p-3*d:ℕ):ZMod (p^2))*(b d*
        (if d=0 then 0 else ((cubicCoeff (u+d)/(p:ℤ):ℤ):ZMod (p^2))))) at ev
  have headEq : (sparse (p-1):ZMod (p^2))^p = ((2*u).choose u:ZMod (p^2))^p := A006077Scalar.head_power hp split
  rw [←head,headEq] at ev
  let s : ℤ := ∑ d ∈ range (u+1), 3*(d:ℤ)*((b d).val:ℤ)*(cubicCoeff (u+d)/(p:ℤ))
  let t (d : ℕ) : ZMod (p^2) := if d=0 then 0 else ((cubicCoeff (u+d)/(p:ℤ):ℤ):ZMod (p^2))
  have sc : (s:ZMod (p^2)) =
      ∑ d ∈ range (u+1), 3*(d:ZMod (p^2))*b d*t d := by
    dsimp only [s]; push_cast
    apply sum_congr rfl
    intro d _
    by_cases zero : d=0 <;> simp [t,zero]
  have nil : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have correction : (p:ZMod (p^2))*(∑ d ∈ range (u+1), ((p-3*d:ℕ):ZMod (p^2))*(b d*t d)) =
      -(p:ZMod (p^2))*(s:ZMod (p^2)) := by
    rw [sc,mul_sum,mul_sum]
    apply sum_congr rfl
    intro d hd
    have le : 3*d≤p := by have := mem_range.mp hd; omega
    rw [Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (b d * t d)*nil
  change (m : ZMod (p^2)) = _ * (1+(p:ZMod (p^2))*(∑ d ∈ range (u+1), ((p-3*d:ℕ):ZMod (p^2))*(b d*t d))) at ev
  rw [correction,neg_mul,←sub_eq_add_neg,mul_assoc] at ev
  rw [ev, (isUnit_one.neg.pow (p/2)).mul_right_inj]
  have unit : ¬p ∣ (2*u).choose u := by
    intro h
    apply (not_le.mpr (by omega : 2*u<p) : ¬p≤2*u)
    apply hp.dvd_factorial.mp
    rw [←Nat.choose_mul_factorial_mul_factorial (by omega : u≤2*u)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  rw [A006077Scalar.cancels_iff_fermat hp unit s]
  dsimp only [s]
  push_cast
  rfl

end A006077Scalar

namespace OMA.R_oeis_a006077_R2
open OMA.S_oeis_a006077 Matrix Finset

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a006077.main := by
  intro h1 h2 h3
  refine ⟨SunApery.registered_zero,?_,?_⟩
  · intro n residue
    obtain ⟨k,hk⟩ := h1 n residue
    refine ⟨k,?_⟩
    have eq := A006077Prime.integral_det n
    rw [eq,div_eq_iff (by positivity : (6:ℚ)^n ≠ 0)]
    exact_mod_cast hk
  · intro p x y hp split rep xmod
    let u := p/3
    have shape : p=3*u+1 := by dsimp [u]; omega
    let c (j : ℕ) : ℤ := ((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
    obtain ⟨m,b,wm,rec,iff_fermat⟩ := A006077Scalar.registered_fermat_criterion p u hp shape
    let red := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    have reduce_b (d : ℕ) : red (b d)=((b d).val:ZMod p) := by
      have : NeZero p := ⟨hp.ne_zero⟩
      simp [red]
    have recp (k : ℕ) (hk : k≤u) :
        ∑ r ∈ range (k+1), (c (u-r):ZMod p)*red (b (k-r)) = if k=0 then 1 else 0 := by
      have eq := congrArg red (rec k hk)
      by_cases he : k=0 <;> simpa only [map_sum, map_mul,map_intCast,he,if_false,if_true,map_zero,map_one] using eq
    have scalar := h3 p u hp shape (fun i => red (b i)) recp
    simp_rw [reduce_b] at scalar
    have mv := iff_fermat.mpr scalar
    have mh : m ≡ (-1:ℤ)^(p/2)*((2*u).choose u:ℤ) [ZMOD (p:ℤ)^2] := by
      have e := (ZMod.intCast_eq_intCast_iff m ((-1:ℤ)^(p/2)*((2*u).choose u:ℤ)) (p^2)).1 (by simpa using mv)
      simpa using e
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
    have e : (p+1)/2=p/2+1 := by omega
    refine ⟨m,wm,?_⟩
    calc
      x*m ≡ x*((-1:ℤ)^(p/2)*((2*u).choose u:ℤ)) [ZMOD (p:ℤ)^2] := mh.mul_left x
      _ = (-1:ℤ)^(p/2)*(x*((2*u).choose u:ℤ)) := by ring
      _ ≡ (-1:ℤ)^(p/2)*((p:ℤ)-x^2) [ZMOD (p:ℤ)^2] := (h2 p u x y hp shape rep xmod).mul_left _
      _ = (-1:ℤ)^((p+1)/2)*(x^2-(p:ℤ)) := by rw [e,pow_succ]; ring

end OMA.R_oeis_a006077_R2
