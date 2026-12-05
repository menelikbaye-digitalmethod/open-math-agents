import Mathlib

/-!
# Row-marked Schur Cauchy sums

Source: https://mathoverflow.net/questions/114275

A partition of length at most m is encoded by its m successive differences.
The bialternant gives a finite rational expression for the arbitrarily marked
Schur sum on its domain of convergence and away from the Vandermonde zeros.
Already in three variables marking just the last two rows can give a negative
value with all eight parameters in the open unit interval in absolute value.
Thus a Cauchy product of factors 1 minus a nonconstant monomial, with arbitrary
integer multiplicities, cannot give this specialization.
-/

namespace OMA.S_mo_114275

open Finset

def rows {m : ℕ} (d : Fin m → ℕ) (i : Fin m) : ℕ := ∑ j, if i ≤ j then d j else 0

def base {m : ℕ} (i : Fin m) : ℕ := m-1-i.val

def alternant {K : Type*} [Field K] {m : ℕ} (x : Fin m → K) (e : Fin m → ℕ) : K :=
  ∑ p : Equiv.Perm (Fin m), (((Equiv.Perm.sign p : ℤˣ) : ℤ) : K) * ∏ i, x (p i)^e i

def schur {K : Type*} [Field K] {m : ℕ} (x : Fin m → K) (d : Fin m → ℕ) : K :=
  alternant x (fun i => rows d i + base i) / alternant x base

def prefixWeight {K : Type*} [Field K] {m : ℕ} (v : Fin m → K) (j : Fin m) : K :=
  ∏ i, if i ≤ j then v i else 1

def rationalSum {K : Type*} [Field K] {m : ℕ} (x y z : Fin m → K) : K :=
  (∑ p : Equiv.Perm (Fin m), ∑ q : Equiv.Perm (Fin m),
    (((Equiv.Perm.sign p : ℤˣ) : ℤ) : K) * (((Equiv.Perm.sign q : ℤˣ) : ℤ) : K) *
    (∏ i, (x (p i)*y (q i))^(base i)) *
    ∏ j, (1-prefixWeight (fun i => z i*x (p i)*y (q i)) j)⁻¹) /
    (alternant x base * alternant y base)

def values : Fin 8 → ℚ := ![-9/10,-4/5,-3/5,2/5,1/2,9/10,3/5,-9/10]

theorem main : (∀ (m : ℕ) (x y z : Fin m → ℝ),
    alternant x base ≠ 0 → alternant y base ≠ 0 →
    (∀ (p q : Equiv.Perm (Fin m)) j, |prefixWeight (fun i => z i*x (p i)*y (q i)) j| < 1) →
    HasSum (fun d => (∏ i, z i^(rows d i)) * schur x d * schur y d) (rationalSum x y z)) ∧
    (let x : Fin 3 → ℚ := ![values 0,values 1,values 2]
     let y : Fin 3 → ℚ := ![values 3,values 4,values 5]
     let z : Fin 3 → ℚ := ![1,values 6,values 7]
     ∀ (n : ℕ) (e : Fin n → Fin 8 → ℕ) (v : Fin n → ℤ),
       (∀ j, ∃ i, e j i ≠ 0) →
       rationalSum x y z ≠ ∏ j, (1-∏ i, values i ^ e j i)^v j) := by
  sorry

end OMA.S_mo_114275
