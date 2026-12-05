import Mathlib

/-!
# The Klein quartic relation for the Rogers-Selberg functions

Source: https://mathoverflow.net/questions/437994
Credit: @zarnab222-dev

The question takes the Rogers-Selberg functions in product form,
U_i = prod over n >= 1 of (1 - q^(7n-i)) (1 - q^(7n-7+i)) * x_7 for i = 1, 2, 3, with
x_7 = prod over n >= 1 of (1 - q^(7n)) / (1 - q^(2n)), sets a = -q^(61/168) U_1,
b = q^(13/168) U_2, c = q^(-11/168) U_3, and states a^3 b + b^3 c + c^3 a = 0.
Since a^3 b + b^3 c + c^3 a = q^(28/168) (U_2^3 U_3 - U_1 U_3^3 - q U_1^3 U_2), the claim is
U_2^3 U_3 = U_1 U_3^3 + q U_1^3 U_2 as power series. This states that identity for the
coefficients of q^n with n < 60. Series are lists of their first N = 60 integer coefficients;
the operations below are exact on these coefficients, since factors involving q^k with
k >= 60 only affect higher coefficients.
-/

namespace OMA.S_mo_437994

/-- The number of coefficients kept. -/
abbrev N : ℕ := 60

/-- The series 1, as its first N coefficients. -/
def one : List ℤ := (List.range N).map fun n => if n = 0 then 1 else 0

/-- Multiplication of a series by 1 - q^s. -/
def mulOneSub (s : ℕ) (f : List ℤ) : List ℤ :=
  (List.range N).map fun i => f.getD i 0 - (if s ≤ i then f.getD (i - s) 0 else 0)

/-- Division of a series by 1 - q^s (s > 0), that is, multiplication by the sum of q^(t s). -/
def divOneSub (s : ℕ) (f : List ℤ) : List ℤ :=
  (List.range N).map fun i => ((List.range (i / s + 1)).map fun t => f.getD (i - t * s) 0).sum

/-- The product of two series. -/
def mul (f g : List ℤ) : List ℤ :=
  (List.range N).map fun n => ((List.range (n + 1)).map fun i => f.getD i 0 * g.getD (n - i) 0).sum

/-- The sum of two series. -/
def add (f g : List ℤ) : List ℤ := (List.range N).map fun n => f.getD n 0 + g.getD n 0

/-- Multiplication of a series by q^s. -/
def shift (s : ℕ) (f : List ℤ) : List ℤ :=
  (List.range N).map fun n => if s ≤ n then f.getD (n - s) 0 else 0

/-- The product over n >= 0 of (1 - q^(7n+i)) (1 - q^(7n+7-i)). -/
def W (i : ℕ) : List ℤ :=
  (List.range N).foldl (fun f n => mulOneSub (7 * n + 7 - i) (mulOneSub (7 * n + i) f)) one

/-- The Rogers-Selberg function U_i = W_i * prod (1 - q^(7n)) / prod (1 - q^(2n)). -/
def U (i : ℕ) : List ℤ :=
  (List.range N).foldl (fun f n => divOneSub (2 * (n + 1)) f)
    ((List.range N).foldl (fun f n => mulOneSub (7 * (n + 1)) f) (W i))

theorem main :
    mul (mul (mul (U 2) (U 2)) (U 2)) (U 3) =
      add (mul (U 1) (mul (mul (U 3) (U 3)) (U 3))) (shift 1 (mul (mul (mul (U 1) (U 1)) (U 1)) (U 2))) := by
  sorry

end OMA.S_mo_437994
