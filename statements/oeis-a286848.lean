import Mathlib

/-!
# OEIS A286848: number of minimal dominating sets in the grid graph P_3 X P_n

Source: https://oeis.org/A286848 (OEIS Foundation, CC BY-SA 4.0).

Entry A286848 (Andrew Howroyd, Aug 01 2017), offset 1: Number of minimal dominating sets in the
grid graph P_3 X P_n. Data: 2, 7, 16, 53, 154, 436, 1268, 3660, 10610, 30744, ...
Formula section:
* G.f.: x*(2 + 3*x - 2*x^2 - ... + 3*x^46 - x^47) / (1 - 2*x - 2*x^2 - ... - 3*x^47 + x^48)
  (conjectured). - Colin Barker, Aug 02 2017
* a(n) = Sum_{k=1..48} c(k)*a(n-k), where c = (2, 2, 4, -8, ..., -4, 3, -1) (conjectured).
  - Eric W. Weisstein, Aug 02 2017

Formalization notes:
* The vertices of P_3 X P_n are the pairs (i, j) with i in Fin 3 and j in Fin n; two vertices are
  adjacent when they agree in one coordinate and differ by one in the other (`Adj`).
* A set S of vertices is dominating (`Dominating`) when every vertex is in S or adjacent to a
  vertex of S. It is a minimal dominating set (`MinimalDominating`) when it is dominating and no
  proper subset of S is dominating.
* `numer` and `denom` list the coefficients (constant term first) of the numerator and the
  denominator of Barker's generating function, `coeffs` lists Weisstein's c(1), ..., c(48).
* The generating function is A(x) = Sum_{n >= 1} a(n) x^n (offset 1, constant term 0); since the
  denominator has constant term 1 it is stated as A(x) * denom = numer in the formal power series
  ring over the integers. The recurrence is stated for every n >= 49, where all of a(n-1), ...,
  a(n-48) lie in the range of the offset (the source gives no range).
* `main` is the conjunction of the two conjectures. A direct enumeration of this definition gives
  2, 7, 16, 53, 154 for n = 1..5, the entry's data.
-/

namespace OMA.S_oeis_a286848

open PowerSeries Finset

/-- Adjacency in the grid graph P_3 X P_n. -/
def Adj {n : ℕ} (u v : Fin 3 × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
    (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

instance {n : ℕ} (u v : Fin 3 × Fin n) : Decidable (Adj u v) := by unfold Adj; infer_instance

/-- S dominates P_3 X P_n: every vertex is in S or adjacent to a vertex of S. -/
def Dominating {n : ℕ} (S : Finset (Fin 3 × Fin n)) : Prop :=
  ∀ v : Fin 3 × Fin n, v ∈ S ∨ ∃ u ∈ S, Adj u v

instance {n : ℕ} (S : Finset (Fin 3 × Fin n)) : Decidable (Dominating S) := by
  unfold Dominating; infer_instance

/-- S is a minimal dominating set: it is dominating and no proper subset of S is dominating. -/
def MinimalDominating {n : ℕ} (S : Finset (Fin 3 × Fin n)) : Prop :=
  Dominating S ∧ ∀ T ∈ S.ssubsets, ¬ Dominating T

instance {n : ℕ} (S : Finset (Fin 3 × Fin n)) : Decidable (MinimalDominating S) := by
  unfold MinimalDominating; infer_instance

/-- A286848(n): the number of minimal dominating sets in P_3 X P_n. -/
def a (n : ℕ) : ℕ :=
  ((univ : Finset (Finset (Fin 3 × Fin n))).filter MinimalDominating).card

/-- Coefficients of the numerator of Barker's generating function, constant term first. -/
def numer : List ℤ :=
  [0, 2, 3, -2, -1, 4, 10, -14, -32, -29, -2, -21, -140, -140, 126, 80, 127, 143, 695, 401, 462,
    582, -8, -490, -660, -721, -960, -714, -925, 25, 206, 255, 494, 155, 443, -118, 80, -71, -172,
    78, -105, 79, 7, -28, 33, -7, -4, 3, -1]

/-- Coefficients of the denominator of Barker's generating function, constant term first. -/
def denom : List ℤ :=
  [1, -2, -2, -4, 8, -2, -2, -23, 14, 31, 31, -45, 50, 83, 122, -141, -54, -105, 36, -85, -275,
    -222, 63, 90, -140, 253, 399, 234, 190, -87, 59, -219, -222, -189, -270, 152, 56, 123, 158, -41,
    75, -62, -12, 21, -30, 7, 4, -3, 1]

/-- Weisstein's coefficients c(1), ..., c(48). -/
def coeffs : List ℤ :=
  [2, 2, 4, -8, 2, 2, 23, -14, -31, -31, 45, -50, -83, -122, 141, 54, 105, -36, 85, 275, 222, -63,
    -90, 140, -253, -399, -234, -190, 87, -59, 219, 222, 189, 270, -152, -56, -123, -158, 41, -75,
    62, 12, -21, 30, -7, -4, 3, -1]

/-- Barker's generating function and Weisstein's recurrence. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        PowerSeries.mk (fun k => denom.getD k 0) = PowerSeries.mk (fun k => numer.getD k 0) ∧
      ∀ n : ℕ, 49 ≤ n →
        (a n : ℤ) = ∑ k ∈ Finset.range 48, coeffs.getD k 0 * (a (n - (k + 1)) : ℤ) := by
  sorry

end OMA.S_oeis_a286848
