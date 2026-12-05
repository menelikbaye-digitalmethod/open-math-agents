import Mathlib

/-!
# Linear eta product identities: the identities I_60, I_210 and I_30

Source: https://mathoverflow.net/questions/91672
Credit: @zarnab222-dev

This states the three identities I_60, I_210 and I_30 quoted in the question, for the
coefficients of q^n with n < 60. With e_k = eta(q^k) = q^(k/24) prod over m of (1 - q^(km)):
  I_60:  e1 e12 e15 e20 + e3 e4 e5 e60 = e2 e6 e10 e30,
  I_210: e1 e30 e35 e42 + e3 e10 e14 e105 = e2 e15 e21 e70 + e5 e6 e7 e210,
  I_30:  e1 e3 e5 e15 + 2 e2 e6 e10 e30 = e1 e2 e15 e30 + e3 e5 e6 e10.
Each product of four e_k is q^(s/24) times a power series, s the sum of the four k. Dividing by
the smallest such power, I_60 becomes A + q B = C, I_210 becomes A + q B = C + q^5 D and I_30
becomes A + 2 q B = q C + D for the corresponding products of the series prod (1 - q^(km)).
Here series are lists of their first N = 60 integer coefficients; all operations below are
exact on these coefficients, since every factor 1 - q^(km) with km >= 60 only affects higher ones.
-/

namespace OMA.S_mo_91672

/-- The number of coefficients kept. -/
abbrev N : ℕ := 60

/-- The series 1, as its first N coefficients. -/
def one : List ℤ := (List.range N).map fun n => if n = 0 then 1 else 0

/-- Multiplication of a series by 1 - q^s. -/
def mulOneSub (s : ℕ) (f : List ℤ) : List ℤ :=
  (List.range N).map fun i => f.getD i 0 - (if s ≤ i then f.getD (i - s) 0 else 0)

/-- The first N coefficients of the product over m from 1 to infinity of (1 - q^(k m)). -/
def eta (k : ℕ) : List ℤ := (List.range N).foldl (fun f m => mulOneSub (k * (m + 1)) f) one

/-- The product of two series. -/
def mul (f g : List ℤ) : List ℤ :=
  (List.range N).map fun n => ((List.range (n + 1)).map fun i => f.getD i 0 * g.getD (n - i) 0).sum

/-- The sum of two series. -/
def add (f g : List ℤ) : List ℤ := (List.range N).map fun n => f.getD n 0 + g.getD n 0

/-- Multiplication of a series by q^s. -/
def shift (s : ℕ) (f : List ℤ) : List ℤ :=
  (List.range N).map fun n => if s ≤ n then f.getD (n - s) 0 else 0

/-- Multiplication of a series by an integer. -/
def smul (a : ℤ) (f : List ℤ) : List ℤ := (List.range N).map fun n => a * f.getD n 0

/-- The product of the series eta k over the k in ks. -/
def P (ks : List ℕ) : List ℤ := ks.foldl (fun f k => mul f (eta k)) one

theorem main :
    add (P [1, 12, 15, 20]) (shift 1 (P [3, 4, 5, 60])) = P [2, 6, 10, 30] ∧
    add (P [1, 30, 35, 42]) (shift 1 (P [3, 10, 14, 105])) =
      add (P [2, 15, 21, 70]) (shift 5 (P [5, 6, 7, 210])) ∧
    add (P [1, 3, 5, 15]) (smul 2 (shift 1 (P [2, 6, 10, 30]))) =
      add (shift 1 (P [1, 2, 15, 30])) (P [3, 5, 6, 10]) := by
  sorry

end OMA.S_mo_91672
