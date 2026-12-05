import Mathlib

/-!
# An approach to the Atiyah problem on configurations via real semi-algebraic geometry

Source: https://mathoverflow.net/questions/410278
Credit: Sudharsan Rajendiran

The asker defines, for n ≥ 2 and points z_ij of the Riemann sphere (1 ≤ i ≠ j ≤ n), the set 𝒵 of
families Z = (z_ij) satisfying
1. z_ij ≠ z_ji for all i ≠ j;
2. Im C(z_ij, z_ik; z_ji, z_ki) = 0 and Re C(z_ij, z_ik; z_ji, z_ki) ≥ 0 for distinct i, j, k,
   where C(z1, z2; z3, z4) = (z4 - z1)(z3 - z2) / ((z3 - z1)(z4 - z2));
3. Im H(z_jk, z_ki, z_ij; z_kj, z_ik, z_ji) = 0 and Re H(...) ≤ 0 for i < j < k, where
   H(z1, z2, z3; z4, z5, z6) = (z5 - z1)(z6 - z2)(z4 - z3) / ((z4 - z1)(z5 - z2)(z6 - z3)).
With p_i(z) = ∏_{j ≠ i} (z - z_ij), v_i its coefficient vector (increasing powers of z) and
D(Z) = det(v_1, ..., v_n) / ∏_{i<j} (z_ji - z_ij), the asker states Conjecture A: |D(Z)| ≥ 1 for
all Z ∈ 𝒵. (Its truth would imply the Atiyah-Sutcliffe conjecture 2.) We state Conjecture A; the
asker's stronger Conjecture B (Re D(Z) ≥ 1) is not included.

Formalisation conventions:
* The question prints p_i(z) = ∏_{j ≠ i} (z - z_j); in the Atiyah-Sutcliffe construction (and as the
  indexing of Z requires) the factors are z - z_ij, which we use.
* Indices are Fin n (0-based). A point of the Riemann sphere is given in homogeneous coordinates by a
  nonzero pair u = (a, b) ∈ ℂ × ℂ standing for a / b (b = 0 is ∞). A difference z - w is replaced by
  the bracket a b' - a' b for u = (a, b), w ↔ (a', b'). All of C, H and D are homogeneous of degree
  0 in each point, so this is the unique extension of the asker's formulas to points at ∞, and for
  finite points (b = 1) it is literally the asker's formula. Constraint 1 makes every denominator
  nonzero.
* p_i becomes ∏_{j ≠ i} (b_ij X - a_ij), whose X^m coefficient is the coefficient of X^m Y^(n-1-m)
  of the homogeneous form ∏_{j ≠ i} (b_ij X - a_ij Y).
-/

namespace OMA.S_mo_410278

open Polynomial

/-- The bracket standing for the difference z - w of the points represented by u and w. -/
def br (u w : ℂ × ℂ) : ℂ := u.1 * w.2 - w.1 * u.2

/-- The cross-ratio C(z1, z2; z3, z4) = (z4 - z1)(z3 - z2) / ((z3 - z1)(z4 - z2)). -/
noncomputable def crossC (z1 z2 z3 z4 : ℂ × ℂ) : ℂ :=
  br z4 z1 * br z3 z2 / (br z3 z1 * br z4 z2)

/-- H(z1, z2, z3; z4, z5, z6) = (z5 - z1)(z6 - z2)(z4 - z3) / ((z4 - z1)(z5 - z2)(z6 - z3)). -/
noncomputable def crossH (z1 z2 z3 z4 z5 z6 : ℂ × ℂ) : ℂ :=
  br z5 z1 * br z6 z2 * br z4 z3 / (br z4 z1 * br z5 z2 * br z6 z3)

/-- The polynomial p_i = ∏_{j ≠ i} (b_ij X - a_ij). -/
noncomputable def pPoly {n : ℕ} (z : Fin n → Fin n → ℂ × ℂ) (i : Fin n) : ℂ[X] :=
  ∏ j ∈ Finset.univ.erase i, (C (z i j).2 * X - C (z i j).1)

/-- D(Z) = det(v_1, ..., v_n) / ∏_{i<j} (z_ji - z_ij), with v_i the coefficient vector of p_i. -/
noncomputable def Dval {n : ℕ} (z : Fin n → Fin n → ℂ × ℂ) : ℂ :=
  (Matrix.of fun (m i : Fin n) => (pPoly z i).coeff m.val).det /
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), br (z j i) (z i j)

/-- The asker's set 𝒵 (in homogeneous coordinates). -/
def InZ {n : ℕ} (z : Fin n → Fin n → ℂ × ℂ) : Prop :=
  (∀ i j, i ≠ j → z i j ≠ 0) ∧
  (∀ i j, i ≠ j → br (z i j) (z j i) ≠ 0) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (crossC (z i j) (z i k) (z j i) (z k i)).im = 0 ∧
      0 ≤ (crossC (z i j) (z i k) (z j i) (z k i)).re) ∧
  (∀ i j k, i < j → j < k →
    (crossH (z j k) (z k i) (z i j) (z k j) (z i k) (z j i)).im = 0 ∧
      (crossH (z j k) (z k i) (z i j) (z k j) (z i k) (z j i)).re ≤ 0)

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ z : Fin n → Fin n → ℂ × ℂ, InZ z → 1 ≤ ‖Dval z‖ := by
  sorry

end OMA.S_mo_410278
