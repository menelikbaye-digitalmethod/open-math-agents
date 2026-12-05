import OMAStatements.S_oeis_a055836

/-!
# Mathar's recurrence for A055836

With `D = 1 - X - X²` and `F = 1/D`, column `k+1` has generating series
`X^(k+2) (1+X) F^(k+2)`. For `n ≥ 3`, the recurrence is the coefficient
of degree `m = n+1` in `X G' - m G`, where `G = R(n) F^n`.
-/

namespace A055836

open PowerSeries OMA.S_oeis_a055836

private abbrev P := PowerSeries ℤ
private noncomputable abbrev x : P := PowerSeries.X
private noncomputable abbrev D : P := 1 - x - x ^ 2

private noncomputable def col (k : ℕ) : P := PowerSeries.mk fun r => (T r k : ℤ)
private noncomputable abbrev F := col 0

private lemma col_rec (k : ℕ) : D * col k =
    match k with
    | 0 => 1
    | 1 => x * col 0 - x
    | k + 2 => x * col (k + 1) := by
  ext r
  unfold D
  rw [sub_mul, sub_mul, one_mul, pow_two, mul_assoc]
  rcases r with _ | _ | r <;> rcases k with _ | _ | k <;>
    simp [map_sub, coeff_succ_X_mul, coeff_zero_X_mul, coeff_one, coeff_X,
      col, T, Nat.cast_add] <;> ring

private lemma inv_eq : D * F = 1 := col_rec 0

private lemma col_formula (k : ℕ) :
    col (k+1) = x ^ (k+2) * ((1+x) * F ^ (k+2)) := by
  induction k with
  | zero =>
    have h := col_rec 1
    change D * col 1 = x * F - x at h
    change col 1 = x ^ 2 * ((1+x) * F ^ 2)
    have hi := inv_eq
    unfold D at h hi
    linear_combination F * h + (x * F - col 1) * hi
  | succ k ih =>
    have h := col_rec (k+2)
    change D * col (k+2) = x * col (k+1) at h
    rw [ih] at h
    change col (k+2) = x ^ ((k+2)+1) * ((1+x) * F ^ ((k+2)+1))
    rw [pow_succ x, pow_succ F]
    linear_combination F * h - col (k+2) * inv_eq

private lemma a_eq (k : ℕ) :
    a (k+1) = coeff (k+2) ((1+x) * F ^ (k+2)) := by
  unfold a
  rw [← show coeff (2*(k+1)+2) (col (k+1)) = _ from coeff_mk _ _]
  rw [col_formula, show 2*(k+1)+2 = (k+2)+(k+2) by omega, coeff_X_pow_mul]

private lemma deriv_F : derivative ℤ F = (1 + 2*x) * F^2 := by
  have h := congrArg (derivative ℤ) inv_eq
  have hi := inv_eq
  unfold D at h hi
  simp [Derivation.leibniz, smul_eq_mul, x] at h
  linear_combination F * h - derivative ℤ F * hi


private noncomputable def R (n : ℤ) : P :=
    C (-5*n*(7*n-5)*(n-1)) +
    C ((49*n^2+7*n-27)*(n-1)) * x^1 +
    C (182*n^3-270*n^2+31*n+48) * x^2 +
    C (n*(2*n-1)*(7*n+2)) * x^3 +
    C (-(3*n-2)*(7*n-8)*(7*n+2)) * x^4 +
    C (-3*(3*n-2)*(7*n+2)*(n-1)) * x^5

private lemma certificate (n : ℤ) :
    x * D * derivative ℤ (R n) +
        (C n * x * (1+2*x) - C (n+1) * D) * R n =
      C (n-1) * (1+x) *
        (C (5*n*(n+1)*(7*n-5)) + C (-n*(154*n^2+2*n-77)) * x * D + C (-3*(3*n-4)*(7*n+2)*(3*n-2)) * x^2 * D^2) := by
  simp only [R, D, x, map_add (derivative ℤ), Derivation.leibniz, smul_eq_mul,
    derivative_pow, derivative_C, derivative_X, mul_zero, add_zero, zero_add]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one,
    Nat.cast_ofNat, Nat.reduceSub]
  ring

private lemma shift (k : ℕ) : D * F^(k+1) = F^k := by
  rw [pow_succ F, mul_left_comm, inv_eq, mul_one]

private lemma recurrence (k : ℕ) :
    let n : ℤ := k+3
    (5*n*(n+1)*(7*n-5)) * a (k+3) + (-n*(154*n^2+2*n-77)) * a (k+2) + (-3*(3*n-4)*(7*n+2)*(3*n-2)) * a (k+1) = 0 := by
  let n : ℤ := k+3
  let G := R n * F^(k+3)
  let H := fun j : ℕ => (1+x)*F^j
  let m := k+4
  have hs : x * derivative ℤ G - C (n+1) * G =
      C (n-1) * (C (5*n*(n+1)*(7*n-5)) * H (k+4) +
        x * (C (-n*(154*n^2+2*n-77)) * H (k+3)) + x^2 * (C (-3*(3*n-4)*(7*n+2)*(3*n-2)) * H (k+2))) := by
    have h1 := shift (k+3)
    have h2 : D^2 * F^(k+4) = F^(k+2) := by
      rw [pow_two, mul_assoc, h1, shift]
    have hp : derivative ℤ (F^(k+3)) = C n * F^(k+4) * (1+2*x) := by
      rw [derivative_pow, deriv_F]
      simp only [n, map_add, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_ofNat,
        show k+3-1 = k+2 by omega]
      rw [show k+4 = (k+2)+2 by omega, pow_add]
      ring
    dsimp only [G, H]
    rw [Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    linear_combination F^(k+4) * certificate n +
      (C (n-1)*(1+x)*C (-n*(154*n^2+2*n-77))*x - x * derivative ℤ (R n) + C (n+1) * R n) * h1 +
      (C (n-1)*(1+x)*C (-3*(3*n-4)*(7*n+2)*(3*n-2))*x^2) * h2
  have h := congrArg (coeff m) hs
  simp only [map_sub (coeff _), map_add (coeff _), coeff_C_mul, coeff_succ_X_mul,
    pow_two x, mul_assoc x x,
    coeff_derivative, m, Nat.cast_add, Nat.cast_ofNat] at h
  change (5*n*(n+1)*(7*n-5)) * a (k+3) + (-n*(154*n^2+2*n-77)) * a (k+2) + (-3*(3*n-4)*(7*n+2)*(3*n-2)) * a (k+1) = 0
  rw [a_eq (k+2), a_eq (k+1), a_eq k]
  dsimp only [H] at h
  have he : (n-1) * ((5*n*(n+1)*(7*n-5)) * coeff (k+4) (H (k+4)) +
      (-n*(154*n^2+2*n-77)) * coeff (k+3) (H (k+3)) + (-3*(3*n-4)*(7*n+2)*(3*n-2)) * coeff (k+2) (H (k+2))) = 0 := by
    dsimp only [n, H] at *
    linear_combination -h
  exact (mul_eq_zero.mp he).resolve_left (by dsimp [n]; omega)

end A055836

theorem OMA.solution : type_of% @OMA.S_oeis_a055836.main := by
  intro n hn
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · decide
  · have h := A055836.recurrence k
    dsimp only at h
    simp only [show k+1+1+1-1 = k+2 by omega, show k+1+1+1-2 = k+1 by omega,
      show k+1+1+1 = k+3 by omega, Nat.cast_add, Nat.cast_ofNat]
    linear_combination h
