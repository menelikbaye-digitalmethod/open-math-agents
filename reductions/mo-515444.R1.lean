import OMAStatements.S_mo_515444

/-!
# Shifted Pascal characteristic polynomials and normalized Touchard polynomials

The signed Touchard form was identified by Peter Taylor and Fred Hucht in the
comments on Philip Weiss's question, https://mathoverflow.net/questions/515444.
The normalized Touchard irreducibility conjecture also appears as Claim 0.44
in Peđa Terzić, *Irreducible Polynomials* (2022).

The determinant argument, integral divisor reduction, and finite-field argument
below justify the two obligations. The first concerns the complementary Bell
number at the remaining composite indices. The second concerns higher-degree
monic integral factors of the normalized polynomial. At a prime index p the
reduction X^(p-1)+1 has only quadratic irreducible factors over the prime field.

Each candidate high-degree monic factor has constant coefficient +1: a factor
with negative constant term would have a positive real zero, whereas the
normalized Touchard polynomial is positive on the nonnegative real axis.

The modulo-eight certificate proves the residue restriction used here. Stronger
published nonvanishing results are due to De Wannemacker, Laffey and Osburn
(2007), https://arxiv.org/abs/math/0608085, and De Angelis and Marcello (2016),
https://vdeangel.xula.edu/Publications/Wilf_Reprint.pdf.
-/

open Matrix Finset
namespace OMA.PascalParity

theorem shifted_det (R : Type*) [CommRing R] (n : ℕ) :
    (Matrix.of (fun i j : Fin n => ((i.val+1).choose j.val : R))).det = 1 := by
  let L : Matrix (Fin n) (Fin n) R := fun i j => (i.val.choose j.val : R)
  let E : Matrix (Fin n) (Fin n) R := fun i j => if j.val = i.val+1 then 1 else 0
  have hL : L.IsLowerTriangular := by
    intro i j hij
    change (i.val.choose j.val : R) = 0
    simp [Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
  have hE : (1+E).IsUpperTriangular := by
    intro i j hji
    have hji' : j.val < i.val := hji
    change (1 : Matrix (Fin n) (Fin n) R) i j + (if j.val = i.val+1 then 1 else 0) = 0
    simp [show i ≠ j from ne_of_gt hji, show j.val ≠ i.val+1 by omega]
  have hprod : Matrix.of (fun i j : Fin n => ((i.val+1).choose j.val : R)) = L*(1+E) := by
    rw [mul_add, mul_one]
    ext i j
    change ((i.val+1).choose j.val : R) = (i.val.choose j.val : R) +
      ∑ k : Fin n, (i.val.choose k.val : R) * (if j.val = k.val+1 then 1 else 0)
    by_cases hj : j.val = 0
    · simp [hj]
    · let k : Fin n := ⟨j.val-1, by have := j.isLt; omega⟩
      have hk : j.val = k.val+1 := by dsimp [k]; omega
      rw [sum_eq_single k]
      · rw [if_pos hk, mul_one]
        conv_lhs => rw [hk, Nat.choose_succ_succ]
        rw [Nat.cast_add, hk]
        ring
      · intro b _ hbk
        have hn : j.val ≠ b.val+1 := fun h => hbk (Fin.ext (by omega))
        simp [hn]
      · simp
  have hdiag (i : Fin n) : (1+E) i i = 1 := by
    change (1 : Matrix (Fin n) (Fin n) R) i i + (if i.val = i.val+1 then 1 else 0) = 1
    simp
  rw [hprod, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL,
    Matrix.det_of_isUpperTriangular hE]
  simp [L, hdiag]
end OMA.PascalParity

open Matrix Polynomial Finset
namespace OMA.PascalParity

theorem root_is_unit (n : ℕ) (q : ℚ) (hq : (OMA.S_mo_515444.shiftedPascal n).charpoly.IsRoot q) :
    q = 1 ∨ q = -1 := by
  let M := Matrix.of (fun i j : Fin n => ((i.val+1).choose j.val : ℤ))
  have hmap : M.map (Int.castRingHom ℚ) = OMA.S_mo_515444.shiftedPascal n := by
    ext i j
    change (((i.val+1).choose j.val : ℤ) : ℚ) = ((i.val+1).choose j.val : ℚ)
    norm_cast
  have he : aeval q M.charpoly = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    change (M.charpoly.map (Int.castRingHom ℚ)).eval q = 0
    rwa [← Matrix.charpoly_map, hmap]
  obtain ⟨r, hqr, hr⟩ := exists_integer_of_is_root_of_monic M.charpoly_monic he
  have hd : M.det = 1 := shifted_det ℤ n
  have hr1 : r ∣ 1 := by
    rw [← hd, M.det_eq_sign_charpoly_coeff]
    exact dvd_mul_of_dvd_right hr _
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hr1) with h | h
  · left; simpa [h] using hqr
  · right; simpa [h] using hqr

end OMA.PascalParity

open Matrix Polynomial Finset
namespace OMA.PascalTouchard

theorem binomial_rows (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1) * F n - X * derivative (F n)) :
    ∀ n, ∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j = X * F n := by
  intro n
  induction n with
  | zero => simp [sum_range_succ, hstep, h0]
  | succ n ih =>
    rw [Finset.sum_choose_succ_mul (fun i _ => F i) (n+1)]
    have hlin : ∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F (j+1) =
        (X-1) * (∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j) -
        X * derivative (∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j) := by
      rw [derivative_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [hstep, derivative_natCast_mul]
      ring
    rw [hlin, ih, hstep n, derivative_mul, derivative_X]
    ring

private lemma truncated_row (F : ℕ → ℚ[X])
    (hrow : ∀ i, ∑ j ∈ range (i+2), ((i+1).choose j : ℚ[X]) * F j = X*F i)
    (n : ℕ) (i : Fin (n+1)) :
    X*F i.val - ∑ j : Fin (n+1), ((i.val+1).choose j.val : ℚ[X]) * F j.val =
      if i = Fin.last n then F (n+1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((i.val+1).choose j : ℚ[X]) * F j)]
  by_cases hi : i = Fin.last n
  · subst i
    simp only [Fin.val_last, if_true]
    rw [← hrow, sum_range_succ _ (n+1)]
    simp
  · rw [if_neg hi, sub_eq_zero, ← hrow]
    apply sum_subset (range_mono ?_)
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [Nat.choose_eq_zero_of_lt (show i.val+1<j by omega)]
    · have hne : i.val ≠ n := fun h => hi (Fin.ext h)
      have := i.isLt
      omega

theorem charpoly_from_rows (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hrow : ∀ i, ∑ j ∈ range (i+2), ((i+1).choose j : ℚ[X]) * F j = X*F i)
    (n : ℕ) : (OMA.S_mo_515444.shiftedPascal n).charpoly = F n := by
  cases n with
  | zero => simp [Matrix.charpoly, h0]
  | succ n =>
    let A := (OMA.S_mo_515444.shiftedPascal (n+1)).charmatrix
    let v (i : Fin (n+1)) := if i = Fin.last n then F (n+1) else 0
    have hcol (i : Fin (n+1)) : ∑ j : Fin (n+1), F j.val • A i j = v i := by
      have hentry (j : Fin (n+1)) : A i j =
          (if i=j then X else 0) - ((i.val+1).choose j.val : ℚ[X]) := by
        rw [show A i j = _ from Matrix.charmatrix_apply _ i j, Matrix.diagonal_apply]
        simp [OMA.S_mo_515444.shiftedPascal]
      simp_rw [hentry, smul_eq_mul, mul_sub, mul_ite, mul_zero]
      rw [sum_sub_distrib]
      simp only [sum_ite_eq, mem_univ, if_true]
      simpa only [mul_comm] using truncated_row F hrow n i
    have hdet : (A.updateCol 0 v).det = A.det := by
      have h := Matrix.det_updateCol_sum A 0 (fun j => F j.val)
      simpa only [hcol, Fin.val_zero, h0, one_smul] using h
    let B := (A.updateCol 0 v).submatrix (Fin.last n).succAbove Fin.succ
    have hentry (i j : Fin n) (hij : i.val < j.val+1) :
        B i j = -C (((i.val+1).choose (j.val+1)) : ℚ) := by
      have hne : i.castSucc ≠ j.succ := fun h => (ne_of_lt hij) (congrArg Fin.val h)
      change (A.updateCol 0 v) ((Fin.last n).succAbove i) j.succ = _
      rw [Fin.succAbove_last_apply, Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      exact Matrix.charmatrix_apply_ne _ _ _ hne
    have hB : B.IsLowerTriangular := by
      intro i j hij
      have hij' : i.val < j.val := hij
      rw [hentry i j (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hdiag (i : Fin n) : B i i = -1 := by rw [hentry i i (by omega)]; simp
    have hminor : B.det = (-1)^n := by
      rw [Matrix.det_of_isLowerTriangular B hB]
      simp [hdiag]
    change A.det = F (n+1)
    rw [← hdet, det_succ_column_zero, sum_eq_single (Fin.last n)]
    · change (-1:ℚ[X]) ^ n * (A.updateCol 0 v) (Fin.last n) 0 * B.det = F (n+1)
      rw [Matrix.updateCol_self, hminor]
      simp only [v, if_true]
      calc
        _ = ((-1 : ℚ[X])^2)^n * F (n+1) := by rw [pow_two, mul_pow]; ring
        _ = _ := by simp
    · intro i _ hi
      simp [Matrix.updateCol_self, v, hi]
    · simp

theorem charpoly_recurrence (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1)*F n - X*derivative (F n)) (n : ℕ) :
    (OMA.S_mo_515444.shiftedPascal n).charpoly = F n :=
  charpoly_from_rows F h0 (binomial_rows F h0 hstep) n

end OMA.PascalTouchard

namespace OMA.ShiftedPascal
open Polynomial

/-- Coefficients of the signed Touchard recurrence in terms of Stirling numbers. -/
theorem coeff_signed_touchard (F : ℕ → Polynomial ℚ) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1)*F n-X*(F n).derivative) (n k : ℕ) :
    (F n).coeff k = (-1:ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [h0,Nat.stirlingSecond_self]
    | succ k =>
      have hz : Nat.stirlingSecond 1 (k+1+1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp [h0,hz,coeff_one]
  | succ n ih =>
    rw [hstep,sub_mul,one_mul]
    cases k with
    | zero =>
      simp [ih,pow_succ,Nat.stirlingSecond_one_right]
    | succ k =>
      simp only [coeff_sub,coeff_X_mul,coeff_derivative,ih]
      rw [Nat.stirlingSecond_succ_succ (n+1) (k+1)]
      push_cast
      have es : n+1+(k+1)=(n+k+1)+1 := by omega
      rw [es,show n+(k+1)=n+k+1 by omega, pow_succ, pow_succ]
      ring

private theorem degree_bound (F : ℕ → Polynomial ℚ) {n : ℕ}
    (h : ∀ k, (F n).coeff k = (-1:ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1)) :
    (F n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [h, Nat.stirlingSecond_eq_zero_of_lt (by omega : n+1 < k+1)]
  simp

/-- Evaluation at 1 is the complementary Bell number, up to the indexing sign. -/
theorem eval_one_signed_touchard (F : ℕ → Polynomial ℚ) {n : ℕ}
    (h : ∀ k, (F n).coeff k = (-1:ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1)) :
    (F n).eval 1 = (-1:ℚ)^n * ∑ k ∈ Finset.range (n+1),
      (-1:ℚ)^k * Nat.stirlingSecond (n+1) (k+1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (degree_bound F h)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h, pow_add]
  ring

/-- The conventional complementary Bell sum, with its index starting at zero. -/
theorem eval_one_complementary_bell (F : ℕ → Polynomial ℚ) {n : ℕ}
    (h : ∀ k, (F n).coeff k = (-1:ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1)) :
    (F n).eval 1 = (-1:ℚ)^(n+1) * ∑ j ∈ Finset.range (n+2),
      (-1:ℚ)^j * Nat.stirlingSecond (n+1) j := by
  rw [eval_one_signed_touchard F h, Finset.sum_range_succ' _ (n+1)]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, add_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, pow_succ]
  ring

end OMA.ShiftedPascal

open Finset Polynomial Matrix
namespace OMA.PascalTouchard

theorem signed_representation (n : ℕ)
    (hcoeff : ∀ k, (OMA.S_mo_515444.shiftedPascal n).charpoly.coeff k =
      (-1 : ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1)) :
    (OMA.S_mo_515444.shiftedPascal n).charpoly =
      (-1 : ℚ[X])^n *
      (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).comp (-X) := by
  let P := (OMA.S_mo_515444.shiftedPascal n).charpoly
  change P = _
  rw [Polynomial.sum_comp, mul_sum]
  calc
    P = ∑ k ∈ range (n+1), C (P.coeff k) * X^k := by
      apply as_sum_range_C_mul_X_pow'
      simp [P]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [show P.coeff k = _ from hcoeff k]
      simp only [pow_add, map_mul, map_pow, map_neg, map_one, mul_comp, C_comp,
        pow_comp, X_comp]
      rw [show (-X : ℚ[X]) = (-1)*X by ring, mul_pow]
      ring

theorem irreducible_sign_iff (n : ℕ) (U : ℚ[X]) :
    Irreducible ((-1 : ℚ[X])^n * U.comp (-X)) ↔ Irreducible U := by
  rw [irreducible_isUnit_mul (isUnit_one.neg.pow n)]
  exact MulEquiv.irreducible_iff (Polynomial.algEquivAevalNegX (R := ℚ)).toMulEquiv

theorem touchard_positive (n : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    0 < (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).eval x := by
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply sum_pos'
  · exact fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx i)
  · refine ⟨0, by simp, ?_⟩
    simp [Nat.stirlingSecond_one_right]

end OMA.PascalTouchard

open Finset Polynomial Matrix
namespace OMA.PascalTouchard

theorem actual_coeff (n k : ℕ) : (OMA.S_mo_515444.shiftedPascal n).charpoly.coeff k =
    (-1 : ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1) := by
  let F : ℕ → ℚ[X] := Nat.rec 1 (fun _ P => (X-1)*P-X*derivative P)
  have h0 : F 0 = 1 := rfl
  have hstep : ∀ i, F (i+1) = (X-1)*F i-X*derivative (F i) := fun _ => rfl
  rw [charpoly_recurrence F h0 hstep n]
  exact OMA.ShiftedPascal.coeff_signed_touchard F h0 hstep n k

theorem actual_signed_touchard (n : ℕ) : (OMA.S_mo_515444.shiftedPascal n).charpoly =
    (-1 : ℚ[X])^n *
    (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).comp (-X) :=
  signed_representation n (actual_coeff n)

theorem normalize_touchard (n : ℕ) :
    X * (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k) =
      ∑ k ∈ range (n+2), C (Nat.stirlingSecond (n+1) k : ℚ) * X^k := by
  rw [sum_range_succ' _ (n+1), mul_sum]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, map_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro k _
  ring

theorem actual_irreducible_iff (n : ℕ) : Irreducible (OMA.S_mo_515444.shiftedPascal n).charpoly ↔
    Irreducible (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k) := by
  rw [actual_signed_touchard, irreducible_sign_iff]

theorem no_nonpositive_root (n : ℕ) (q : ℚ) (hq : q ≤ 0) :
    ¬ (OMA.S_mo_515444.shiftedPascal n).charpoly.IsRoot q := by
  rw [IsRoot, actual_signed_touchard, eval_mul, eval_pow, eval_neg, eval_one, eval_comp,
    eval_neg, eval_X]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (touchard_positive n (-q) (by linarith)))

theorem complementary_test (n : ℕ) :
    (OMA.S_mo_515444.shiftedPascal n).charpoly.IsRoot 1 ↔
      (∑ j ∈ range (n+2), (-1:ℚ)^j * Nat.stirlingSecond (n+1) j) = 0 := by
  have h := OMA.ShiftedPascal.eval_one_complementary_bell (fun i => (OMA.S_mo_515444.shiftedPascal i).charpoly) (actual_coeff n)
  rw [IsRoot, h]
  simp

end OMA.PascalTouchard


namespace OMA.ShiftedPascal
open Polynomial Finset

/-- The positive-coefficient Touchard quotient has only its endpoint coefficients
after reducing modulo the prime index. -/
theorem normalized_prime_map {p : ℕ} (hp : p.Prime)
    (hmid : ∀ j, 1 < j → j < p → p ∣ Nat.stirlingSecond p j) :
    (∑ k ∈ range p, C (Nat.stirlingSecond p (k+1) : ℤ) * X^k).map (Int.castRingHom (ZMod p)) =
      (X^(p-1)+1 : Polynomial (ZMod p)) := by
  classical
  have coeffs (k : ℕ) :
      (∑ i ∈ range p, C (Nat.stirlingSecond p (i+1) : ℤ) * X^i).coeff k =
        if k < p then (Nat.stirlingSecond p (k+1):ℤ) else 0 := by
    simp [coeff_X_pow]
  ext k
  rw [coeff_map,coeffs,coeff_add,coeff_X_pow,coeff_one]
  by_cases hzero : k = 0
  · subst k
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hl : l ≠ 0 := by have := hp.two_le; omega
    simp [Nat.stirlingSecond_one_right, hl, eq_comm]
  by_cases hlast : k = p-1
  · subst k
    have hend : p-1+1=p := by have := hp.pos; omega
    have hlt : p-1<p := by have := hp.pos; omega
    simp [hzero, hend, hlt, Nat.stirlingSecond_self]
  by_cases hk : k < p
  · have hm : p ∣ Nat.stirlingSecond p (k+1) := hmid _ (by omega) (by omega)
    have e : (Nat.stirlingSecond p (k+1):ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hm
    simp [hk, hzero, hlast, e]
  · simp [hk, hzero, hlast]

end OMA.ShiftedPascal

/- The following five lemmas are from @rothsa, proofs/oeis-a143138.lean, commit
17bb537bb1, lines 76–231. We reproduce them because a submission can import only
the official target. The proof of prime_dvd_stirlingSecond is part of that prior result. -/
namespace OMA.PascalPrior
lemma prime_dvd_factorial {p n : ℕ} (hp : p.Prime) : p ∣ n.factorial ↔ p ≤ n := by
  induction n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.dvd_one, Nat.le_zero]
    have := hp.two_le
    omega
  | succ n ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (h1 | h2)
      · exact Nat.le_of_dvd (by omega) h1
      · omega
    · intro hle
      by_cases h : p ≤ n
      · exact Or.inr h
      · have heq : p = n + 1 := by omega
        exact Or.inl (heq ▸ dvd_refl p)

lemma prime_dvd_choose {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ p.choose k := by
  have hmul : p.choose k * k.factorial * (p - k).factorial = p.factorial :=
    Nat.choose_mul_factorial_mul_factorial (le_of_lt hkp)
  have hpf : p ∣ p.factorial := (prime_dvd_factorial hp).mpr (le_refl p)
  rw [← hmul, mul_assoc] at hpf
  have hcop1 : p.Coprime k.factorial :=
    hp.coprime_iff_not_dvd.mpr fun hd => Nat.not_le_of_gt hkp ((prime_dvd_factorial hp).mp hd)
  have hcop2 : p.Coprime (p - k).factorial :=
    hp.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_le_of_gt (by omega : p - k < p) ((prime_dvd_factorial hp).mp hd)
  exact (hcop1.mul_right hcop2).dvd_of_dvd_mul_right hpf

lemma fermat_little_nat {p : ℕ} (hp : p.Prime) (x : ℕ) : p ∣ x ^ p - x := by
  induction x with
  | zero =>
    rw [zero_pow hp.ne_zero]
    simp
  | succ x ih =>
    have hge : x ≤ x ^ p := Nat.le_self_pow hp.ne_zero x
    have hpow : (x + 1) ^ p = ∑ i ∈ Finset.range (p + 1), p.choose i * x ^ i := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [one_pow, mul_one, Nat.cast_id]
      exact mul_comm _ _
    have hmid : p ∣ ∑ i ∈ Finset.range (p - 1), p.choose (i + 1) * x ^ (i + 1) := by
      apply Finset.dvd_sum
      intro i hi
      rw [Finset.mem_range] at hi
      exact dvd_mul_of_dvd_left (prime_dvd_choose hp (by omega) (by omega)) _
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : (∑ i ∈ Finset.range (p + 1), p.choose i * x ^ i) =
        x ^ p + 1 + ∑ i ∈ Finset.range (p - 1), p.choose (i + 1) * x ^ (i + 1) := by
      rw [Finset.sum_range_succ]
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => enter [1, 1]; rw [hp1]
      rw [Finset.sum_range_succ']
      simp [Nat.choose_self, Nat.choose_zero_right]
      ring
    have hsub : (x + 1) ^ p - (x + 1) =
        (x ^ p - x) + ∑ i ∈ Finset.range (p - 1), p.choose (i + 1) * x ^ (i + 1) := by
      rw [hpow, hsplit]
      omega
    rw [hsub]
    exact dvd_add ih hmid

lemma pow_eq_sum_stirlingSecond (n x : ℕ) :
    x ^ n = ∑ r ∈ Finset.range (n + 1), r.factorial * x.choose r * Nat.stirlingSecond n r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : x ^ (n + 1) =
        ∑ r ∈ Finset.range (n + 1), (r.factorial * x.choose r * Nat.stirlingSecond n r) * x := by
      rw [pow_succ, ih, Finset.sum_mul]
    have hterm : ∀ r : ℕ, (r.factorial * x.choose r * Nat.stirlingSecond n r) * x =
        r.factorial * x.choose r * (r * Nat.stirlingSecond n r) +
        (r + 1).factorial * x.choose (r + 1) * Nat.stirlingSecond n r := by
      intro r
      by_cases hrx : r ≤ x
      · have hch : (x - r) * x.choose r = (r + 1) * x.choose (r + 1) := by
          have := Nat.choose_succ_right_eq x r
          linarith
        have hsplitx : Nat.stirlingSecond n r * x =
            Nat.stirlingSecond n r * r + Nat.stirlingSecond n r * (x - r) := by
          rw [← mul_add, Nat.add_sub_of_le hrx]
        calc
          (r.factorial * x.choose r * Nat.stirlingSecond n r) * x
              = r.factorial * x.choose r * (Nat.stirlingSecond n r * x) := by ring
          _ = r.factorial * x.choose r * (Nat.stirlingSecond n r * r) +
              r.factorial * ((x - r) * x.choose r) * Nat.stirlingSecond n r := by
                rw [hsplitx]; ring
          _ = r.factorial * x.choose r * (r * Nat.stirlingSecond n r) +
              (r + 1).factorial * x.choose (r + 1) * Nat.stirlingSecond n r := by
                rw [hch, Nat.factorial_succ]; ring
      · push Not at hrx
        rw [Nat.choose_eq_zero_of_lt hrx, Nat.choose_eq_zero_of_lt (by omega : x < r + 1)]
        simp
    rw [hmul, Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_add_distrib]
    have hleft : (∑ r ∈ Finset.range (n + 1), r.factorial * x.choose r * (r * Nat.stirlingSecond n r)) =
        ∑ r ∈ Finset.range (n + 1),
          (r + 1).factorial * x.choose (r + 1) * ((r + 1) * Nat.stirlingSecond n (r + 1)) := by
      rw [Finset.sum_range_succ' _ n]
      simp only [zero_mul, mul_zero, add_zero]
      rw [Finset.sum_range_succ _ n]
      rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [mul_zero, add_zero]
    rw [hleft, ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.stirlingSecond_succ_succ]
    ring

lemma prime_dvd_stirlingSecond {p r : ℕ} (hp : p.Prime) (hr1 : 1 < r) (hrp : r < p) :
    p ∣ Nat.stirlingSecond p r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hpow := pow_eq_sum_stirlingSecond p r
    have htrunc : (∑ k ∈ Finset.range (p + 1), k.factorial * r.choose k * Nat.stirlingSecond p k) =
        ∑ k ∈ Finset.range (r + 1), k.factorial * r.choose k * Nat.stirlingSecond p k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hkr
      rw [Finset.mem_range, not_lt] at hkr
      rw [Nat.choose_eq_zero_of_lt hkr]
      simp
    rw [htrunc] at hpow
    rw [Finset.sum_range_succ] at hpow
    have hp0 : p = (p - 1) + 1 := by omega
    have hs0 : Nat.stirlingSecond p 0 = 0 := by rw [hp0]; exact Nat.stirlingSecond_succ_zero _
    have hs1 : Nat.stirlingSecond p 1 = 1 := by rw [hp0]; exact Nat.stirlingSecond_one_right _
    have hlow : (∑ k ∈ Finset.range r, k.factorial * r.choose k * Nat.stirlingSecond p k) =
        r + ∑ j ∈ Finset.range (r - 2),
          (j + 2).factorial * r.choose (j + 2) * Nat.stirlingSecond p (j + 2) := by
      have hr2 : r = (r - 2) + 1 + 1 := by omega
      conv_lhs => enter [1, 1]; rw [hr2]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [hs0, hs1, Nat.choose_one_right]
      ring
    rw [hlow, Nat.choose_self, mul_one] at hpow
    have hmid : p ∣ ∑ j ∈ Finset.range (r - 2),
        (j + 2).factorial * r.choose (j + 2) * Nat.stirlingSecond p (j + 2) := by
      apply Finset.dvd_sum
      intro j hj
      rw [Finset.mem_range] at hj
      exact dvd_mul_of_dvd_right (ih (j + 2) (by omega) (by omega) (by omega)) _
    have hfermat := fermat_little_nat hp r
    have hsub : r ^ p - r =
        (∑ j ∈ Finset.range (r - 2),
          (j + 2).factorial * r.choose (j + 2) * Nat.stirlingSecond p (j + 2)) +
        r.factorial * Nat.stirlingSecond p r := by
      omega
    rw [hsub] at hfermat
    have hdvd_prod : p ∣ r.factorial * Nat.stirlingSecond p r :=
      (Nat.dvd_add_right hmid).mp hfermat
    have hcop : p.Coprime r.factorial :=
      hp.coprime_iff_not_dvd.mpr fun hd => Nat.not_le_of_gt hrp ((prime_dvd_factorial hp).mp hd)
    exact hcop.dvd_of_dvd_mul_left hdvd_prod


end OMA.PascalPrior

open Polynomial
namespace OMA.PascalTouchard

theorem modp_factor_degree {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∀ g : (ZMod p)[X], Irreducible g → g ∣ X^(p-1)+1 → g.natDegree = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  intro g hg hdiv
  have heven : Even (p+1) := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k+1, by omega⟩
  have hbig : (X^(p-1)+1 : (ZMod p)[X]) ∣ X^(p^2)-X := by
    have h := sub_dvd_pow_sub_pow (X^(p-1) : (ZMod p)[X]) (-1) (p+1)
    rw [heven.neg_one_pow, sub_neg_eq_add] at h
    have he : (p-1)*(p+1)+1=p^2 := by
      have h1 : p = (p-1)+1 := by omega
      nlinarith
    rw [← he, pow_succ, pow_mul]
    simpa only [sub_mul, one_mul] using dvd_mul_of_dvd_left h X
  have hdeg : g.natDegree ∣ 2 := by
    apply hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    simpa [Nat.card_eq_fintype_card] using hdiv.trans hbig
  rcases (Nat.dvd_prime Nat.prime_two).mp hdeg with h1 | h2
  · obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hg.ne_zero, h1]; rfl)
    obtain ⟨q, hq⟩ := hdiv
    have hz := congrArg (Polynomial.eval x) hq
    simp only [eval_add, eval_pow, eval_X, eval_one, eval_mul, hx.eq_zero, zero_mul] at hz
    by_cases hx0 : x = 0
    · simp [hx0, show p-1 ≠ 0 by omega] at hz
    · rw [ZMod.pow_card_sub_one_eq_one hx0, ← Nat.cast_one (R := ZMod p)] at hz
      have hz2 : ((2 : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_ofNat, one_add_one_eq_two] using hz
      exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) hp2) ((ZMod.natCast_eq_zero_iff ..).mp hz2))
  · exact h2

theorem modp_divisor_even {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (g : (ZMod p)[X]) :
    g ∣ X^(p-1)+1 → Even g.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => intro _; simp [natDegree_eq_zero_of_isUnit hu]
  | mul a i ha hi ih =>
    intro h
    rw [natDegree_mul hi.ne_zero ha, modp_factor_degree hp hp2 i hi ((dvd_mul_right i a).trans h)]
    exact (show Even 2 by decide).add (ih ((dvd_mul_left a i).trans h))

end OMA.PascalTouchard

open Finset Polynomial Matrix
namespace OMA.PascalTouchard

theorem modular_transfer_even {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (P : ℤ[X]) (hP : P.Monic)
    (hmod : P.map (Int.castRingHom (ZMod p)) = X^(p-1)+1)
    (g : ℚ[X]) (hg : g ∣ P.map (algebraMap ℤ ℚ)) : Even g.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let f := algebraMap ℤ ℚ
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (hP.map f).ne_zero hg
  let V := g * C g.leadingCoeff⁻¹
  have hV : V.Monic := monic_mul_leadingCoeff_inv hg0
  have hDiv : V ∣ P.map f := by
    apply dvd_trans _ hg
    use C g.leadingCoeff
    dsimp [V]
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0), map_one, mul_one]
  obtain ⟨V', hV'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hDiv
  rw [hV.leadingCoeff, map_one, mul_one] at hV'
  have hm : V'.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (by rwa [hV'])
  have hi : V' ∣ P := hP.dvd_of_fraction_map_dvd_fraction_map hm (by rwa [hV'])
  have hmap := map_dvd (Int.castRingHom (ZMod p)) hi
  rw [hmod] at hmap
  have hd := modp_divisor_even hp hp2 _ hmap
  rw [hm.natDegree_map] at hd
  have he : V'.natDegree = g.natDegree := by
    rw [← hm.natDegree_map (algebraMap ℤ ℚ), hV']
    exact natDegree_mul_leadingCoeff_inv _ hg0
  rwa [← he]

theorem normalized_prime_rat_even {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hmid : ∀ j, 1 < j → j < p → p ∣ Nat.stirlingSecond p j) (g : ℚ[X])
    (hg : g ∣ ∑ k ∈ range p, C (Nat.stirlingSecond p (k+1) : ℚ) * X^k) : Even g.natDegree := by
  let P : ℤ[X] := ∑ k ∈ range p, C (Nat.stirlingSecond p (k+1) : ℤ) * X^k
  have hpred : p - 1 + 1 = p := by have := hp.pos; omega
  have hP : P.Monic := by
    have hsum : P = X^(p-1) + ∑ k ∈ range (p-1), C (Nat.stirlingSecond p (k+1) : ℤ) * X^k := by
      dsimp [P]
      conv_lhs => enter [1,1]; rw [← hpred]
      rw [sum_range_succ, hpred, Nat.stirlingSecond_self, Nat.cast_one, map_one, one_mul, add_comm]
    rw [hsum]
    apply monic_X_pow_add
    rw [← Fin.sum_univ_eq_sum_range (fun k => C (Nat.stirlingSecond p (k+1) : ℤ) * X^k)]
    exact degree_sum_fin_lt (fun k : Fin (p-1) => (Nat.stirlingSecond p (k.val+1) : ℤ))
  apply modular_transfer_even hp hp2 P hP (OMA.ShiftedPascal.normalized_prime_map hp hmid)
  simpa [P, Polynomial.map_sum] using hg

end OMA.PascalTouchard

namespace OMA.ShiftedPascal
open Polynomial

private theorem translated_step (F : ℕ → Polynomial ℤ)
    (hs : ∀ n, F (n+1) = (X-1) * F n - X * (F n).derivative) (n : ℕ) :
    (F (n+1)).comp (X+1) =
      X * (F n).comp (X+1) - X * ((F n).comp (X+1)).derivative - ((F n).comp (X+1)).derivative := by
  rw [hs]
  simp only [sub_comp, mul_comp, X_comp, one_comp, add_sub_cancel_right, derivative_comp,
    derivative_add, derivative_X, derivative_one, add_zero, one_mul]
  ring

theorem zero_at_one_mod_twelve (F : ℕ → Polynomial ℤ) (h0 : F 0 = 1)
    (hs : ∀ n, F (n+1) = (X-1)*F n-X*(F n).derivative) (n : ℕ)
    (hz : (F n).eval 1 = 0) : n % 12 = 1 := by
  let advance : (Fin 8 → ZMod 8) → Fin 8 → ZMod 8 := (fun (v : Fin 8 → ZMod 8) (i : Fin 8) =>
    (ite (i = 0) (0:ZMod 8) (v (i-1))) - (Fin.val i:ZMod 8)*v i - (Fin.val i+1:ZMod 8)*v (i+1))

  let residues : Fin 48 → Fin 8 → ZMod 8 := (![
    ![1,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0],
    ![7,7,1,0,0,0,0,0],
    ![1,6,5,1,0,0,0,0],
    ![2,1,1,2,1,0,0,0],
    ![7,7,1,7,6,1,0,0],
    ![1,6,0,4,2,1,1,0],
    ![2,3,2,4,7,7,3,1],
    ![5,3,3,2,5,2,6,4],
    ![5,4,7,1,4,7,2,2],
    ![4,3,3,4,6,5,5,4],
    ![5,3,1,7,3,7,3,1],
    ![5,0,4,0,0,6,6,4],
    ![0,5,0,4,2,6,6,2],
    ![3,3,1,4,6,0,4,0],
    ![5,6,5,5,4,6,0,4],
    ![2,5,5,6,7,6,2,4],
    ![3,3,1,7,4,5,6,6],
    ![5,6,4,4,6,7,7,4],
    ![2,7,2,0,1,1,1,3],
    ![1,7,3,6,7,6,6,4],
    ![1,4,7,5,4,5,6,2],
    ![4,7,7,0,4,7,3,0],
    ![1,7,1,7,5,7,5,3],
    ![1,0,0,0,0,4,4,0],
    ![0,1,0,0,4,4,4,4],
    ![7,7,1,0,4,0,0,0],
    ![1,6,5,1,0,4,0,0],
    ![2,1,1,2,5,4,4,0],
    ![7,7,1,7,2,1,4,4],
    ![1,6,0,4,2,5,5,0],
    ![2,3,2,4,3,3,7,5],
    ![5,3,3,2,1,2,6,4],
    ![5,4,7,1,4,3,2,2],
    ![4,3,3,4,2,1,1,4],
    ![5,3,1,7,7,7,7,5],
    ![5,0,4,0,0,2,2,4],
    ![0,5,0,4,6,2,2,6],
    ![3,3,1,4,2,0,4,0],
    ![5,6,5,5,4,2,0,4],
    ![2,5,5,6,3,2,6,4],
    ![3,3,1,7,0,5,2,2],
    ![5,6,4,4,6,3,3,4],
    ![2,7,2,0,5,5,5,7],
    ![1,7,3,6,3,6,6,4],
    ![1,4,7,5,4,1,6,2],
    ![4,7,7,0,0,3,7,0],
    ![1,7,1,7,1,7,1,7]] : Fin 48 → Fin 8 → ZMod 8)

  have table_step : ∀ j : Fin 48, advance (residues j) = residues (j+1) := by
    dsimp only [residues, advance]
    decide +kernel
  
  have table_zero : ∀ j : Fin 48, residues j 0 = 0 → j.val % 12 = 1 := by
    dsimp only [residues]
    decide +kernel

  have transition (H K : Polynomial ℤ)
      (h : K = X*H-X*H.derivative-H.derivative) :
      (fun i : Fin 8 => (K.coeff i : ZMod 8)) =
        advance (fun i : Fin 8 => (H.coeff i : ZMod 8)) := by
    have height : (8:ZMod 8) = 0 := by decide
    dsimp only [advance]
    subst K
    funext i
    fin_cases i <;>
      norm_num [coeff_sub, coeff_X_mul, coeff_X_mul_zero, coeff_derivative,
        Fin.add_def, Fin.sub_def] <;> ring_nf
    all_goals simp [height]

  have alln (n : ℕ) : (fun i : Fin 8 => (((F n).comp (X+1)).coeff i : ZMod 8)) = residues (Fin.ofNat 48 n) := by
    induction n with
    | zero =>
      rw [h0, one_comp]
      funext i
      simp only [coeff_one]
      dsimp only [residues]
      fin_cases i <;> decide +kernel
    | succ n ih =>
      rw [transition _ _ (translated_step F hs n), ih]
      have ht := table_step (Fin.ofNat 48 n)
      rw [Fin.ofNat_add] at ht
      exact ht
  have hc := congrFun (alln n) 0
  have hc' : residues (Fin.ofNat 48 n) 0 = 0 := by
    rw [← hc]
    change (((F n).comp (X+1)).coeff 0 : ZMod 8) = 0
    rw [coeff_zero_eq_eval_zero, eval_comp]
    simp [hz]
  have hmod := table_zero (Fin.ofNat 48 n) hc'
  change (n%48)%12 = 1 at hmod
  simpa [Nat.mod_mod_of_dvd n (by decide : 12 ∣ 48)] using hmod

end OMA.ShiftedPascal

open Polynomial Matrix
namespace OMA.PascalTouchard
theorem remaining_residue (n : ℕ)
    (h : (OMA.S_mo_515444.shiftedPascal n).charpoly.IsRoot 1) : n%12 = 1 := by
  let F : ℕ → ℤ[X] := Nat.rec 1 (fun _ P => (X-1)*P-X*derivative P)
  have h0 : F 0 = 1 := rfl
  have hs : ∀ k, F (k+1) = (X-1)*F k-X*derivative (F k) := fun _ => rfl
  let Q (k : ℕ) := (F k).map (Int.castRingHom ℚ)
  have hq0 : Q 0 = 1 := by simp [Q,h0]
  have hqs (k : ℕ) : Q (k+1) = (X-1)*Q k-X*derivative (Q k) := by
    simp [Q,hs, derivative_map]
  have hc := charpoly_recurrence Q hq0 hqs n
  rw [IsRoot, hc] at h
  have he := Polynomial.eval_map_apply (p := F n) (Int.castRingHom ℚ) 1
  have hcast : (((F n).eval 1 : ℤ) : ℚ) = 0 := by
    exact he.symm.trans (by simpa [Q] using h)
  exact OMA.ShiftedPascal.zero_at_one_mod_twelve F h0 hs n (by exact_mod_cast hcast)
end OMA.PascalTouchard

open Finset Polynomial Filter
namespace OMA.ShiftedPascal

theorem positive_divisor_constant (n : ℕ) (g : ℤ[X]) (hg : g.Monic) (hpos : 0 < g.natDegree)
    (hd : g ∣ ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k) :
    g.coeff 0 = 1 := by
  let P : ℤ[X] := ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k
  have hP0 : P.coeff 0 = 1 := by simp [P, coeff_X_pow, Nat.stirlingSecond_one_right]
  obtain ⟨a,ha⟩ := hd
  change P = g*a at ha
  rw [ha, mul_coeff_zero] at hP0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hP0 with h | h
  · exact h
  · exfalso
    let Gr := g.map (Int.castRingHom ℝ)
    have hm : Gr.Monic := hg.map _
    have hdg : 0 < Gr.degree := by
      rw [degree_eq_natDegree hm.ne_zero]
      change (0 : WithBot ℕ) < (↑(g.map (Int.castRingHom ℝ)).natDegree : WithBot ℕ)
      rw [hg.natDegree_map]
      exact WithBot.coe_lt_coe.mpr hpos
    have hlim := Gr.tendsto_atTop_of_leadingCoeff_nonneg hdg (by rw [hm.leadingCoeff]; norm_num)
    obtain ⟨b, hb0, hb⟩ := ((eventually_ge_atTop (0:ℝ)).and (hlim.eventually_gt_atTop 0)).exists
    have hz : Gr.eval 0 ≤ 0 := by
      rw [← coeff_zero_eq_eval_zero]
      simp [Gr, coeff_map, h]
    obtain ⟨x,hx,hgx⟩ := intermediate_value_Icc hb0 Gr.continuous.continuousOn (show (0:ℝ) ∈ Set.Icc (Gr.eval 0) (Gr.eval b) from ⟨hz,hb.le⟩)
    have hGt : 0 < (P.map (Int.castRingHom ℝ)).eval x := by
      simp only [P, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
        eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply sum_pos'
      · intro k _
        apply mul_nonneg _ (pow_nonneg hx.1 k)
        change (0:ℝ) ≤ ((Nat.stirlingSecond (n+1) (k+1) : ℤ) : ℝ)
        positivity
      · refine ⟨0, by simp, ?_⟩
        simp [Nat.stirlingSecond_one_right]
    rw [ha, Polynomial.map_mul, eval_mul] at hGt
    change Gr.eval x = 0 at hgx
    change 0 < Gr.eval x * _ at hGt
    rw [hgx,zero_mul] at hGt
    exact (lt_irrefl _ hGt)
end OMA.ShiftedPascal

open Finset Polynomial Matrix
namespace OMA.R_mo_515444_R1

/-- The complementary Bell number at the remaining composite indices is nonzero. -/
def H1 : Prop := ∀ m : ℕ, 2 < m → m % 12 = 2 → ¬ m.Prime →
  (∑ j ∈ range (m+1), (-1 : ℤ)^j * Nat.stirlingSecond m j) ≠ 0

/-- The normalized Touchard polynomial has no higher-degree integral monic divisor
of degree at most half its degree. At prime indices only even degrees remain. -/
def H2 : Prop := ∀ (n : ℕ) (g : ℤ[X]), 4 ≤ n → g.Monic →
  2 ≤ g.natDegree → 2*g.natDegree ≤ n → g.coeff 0 = 1 →
  ((n+1).Prime → Even g.natDegree) →
  ¬ g ∣ ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k

private lemma root_one (n : ℕ) (q : ℚ) (h : (OMA.S_mo_515444.shiftedPascal n).charpoly.IsRoot q) :
    q = 1 := by
  rcases OMA.PascalParity.root_is_unit n q h with hq | hq
  · exact hq
  · exact (OMA.PascalTouchard.no_nonpositive_root n q (by rw [hq]; norm_num) h).elim

private lemma small_indices (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) :
    Irreducible (OMA.S_mo_515444.shiftedPascal n).charpoly := by
  by_cases h1 : n=1
  · subst n
    apply irreducible_of_degree_eq_one
    simp [Matrix.charpoly_degree_eq_dim]
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · simpa using mem_Icc.mpr (And.intro hn hn')
    · intro q h
      rw [root_one n q h] at h
      have := OMA.PascalTouchard.remaining_residue n h
      omega

private lemma normalized_monic (n : ℕ) :
    (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k).Monic := by
  rw [sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, map_one, one_mul, add_comm]
  apply monic_X_pow_add
  rw [← Fin.sum_univ_eq_sum_range (fun k => C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k)]
  exact degree_sum_fin_lt _

theorem main : H1 → H2 → type_of% @OMA.S_mo_515444.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 3
  · exact small_indices n hn hsmall
  have hn4 : 4 ≤ n := by omega
  let P : ℤ[X] := ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℤ) * X^k
  let U : ℚ[X] := ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k
  have hP : P.Monic := normalized_monic n
  have hmap : P.map (algebraMap ℤ ℚ) = U := by simp [P, U, Polynomial.map_sum]
  have hU : U.Monic := hmap ▸ hP.map _
  have hdeg : U.natDegree = n := by
    change (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).natDegree = _
    rw [sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, map_one, one_mul, add_comm]
    apply natDegree_eq_of_degree_eq_some
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow, ← Fin.sum_univ_eq_sum_range (fun k => C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k)]
    exact degree_sum_fin_lt _
  have hU1 : U ≠ 1 := fun he => by rw [he,natDegree_one] at hdeg; omega
  apply (OMA.PascalTouchard.actual_irreducible_iff n).mpr
  change Irreducible U
  rw [hU.irreducible_iff_lt_natDegree_lt hU1]
  intro q hq hdegree hdiv
  rw [mem_Ioc,hdeg] at hdegree
  have hprime (hp : (n+1).Prime) : Even q.natDegree := by
    apply OMA.PascalTouchard.normalized_prime_rat_even hp (by omega)
      (fun _ hj hjp => OMA.PascalPrior.prime_dvd_stirlingSecond hp hj hjp) q
    exact hdiv
  by_cases hlinear : q.natDegree = 1
  · obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hq.ne_zero,hlinear]; rfl)
    obtain ⟨a,ha⟩ := hdiv
    have hu : U.IsRoot x := by simp [IsRoot,ha,hx.eq_zero]
    have hc : (OMA.S_mo_515444.shiftedPascal n).charpoly.IsRoot (-x) := by
      rw [IsRoot, OMA.PascalTouchard.actual_signed_touchard, eval_mul, eval_comp, eval_neg, eval_X, neg_neg]
      change _ * U.eval x = 0
      rw [hu.eq_zero,mul_zero]
    rw [root_one n (-x) hc] at hc
    have hcomp : ¬ (n+1).Prime := by
      intro hp
      have he := hprime hp
      simp [hlinear] at he
    have hm12 := OMA.PascalTouchard.remaining_residue n hc
    have hz := (OMA.PascalTouchard.complementary_test n).mp hc
    apply h1 (n+1) (by omega) (by omega) hcomp
    exact_mod_cast hz
  · rw [← hmap] at hdiv
    obtain ⟨g,hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hdiv
    rw [hq.leadingCoeff, map_one, mul_one] at hg
    have hgm : g.Monic := monic_of_injective (IsFractionRing.injective ℤ ℚ) (by rwa [hg])
    have hd : g ∣ P := hP.dvd_of_fraction_map_dvd_fraction_map hgm (by rwa [hg])
    have hgd : g.natDegree = q.natDegree := by rw [← hgm.natDegree_map (algebraMap ℤ ℚ),hg]
    have hg0 := OMA.ShiftedPascal.positive_divisor_constant n g hgm (by omega) hd
    exact h2 n g hn4 hgm (by omega) (by omega) hg0 (hgd ▸ hprime) hd

end OMA.R_mo_515444_R1
