import Mathlib

/-!
# OEIS A078798: Mean Manhattan displacement of square-lattice self-avoiding walks

Source: https://oeis.org/A078798
Denominator: https://oeis.org/A046661

Fix the first step in the positive horizontal direction. The source
takes the mean Manhattan displacement over all such self-avoiding
walks of length n and conjectures growth proportional to n^(3/4).
-/

namespace OMA.S_oeis_a078798

def direction (d : Fin 4) : ℤ × ℤ :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

def position {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) : ℤ × ℤ :=
  (Finset.univ.filter fun i : Fin n => i.val < k).sum fun i => direction (w i)

def IsWalk {n : ℕ} (w : Fin n → Fin 4) : Prop :=
  (∀ i : Fin n, i.val = 0 → w i = 0) ∧
    ∀ i j : ℕ, i < j → j ≤ n → position w i ≠ position w j

noncomputable def walks (n : ℕ) : Finset (Fin n → Fin 4) := by
  classical
  exact Finset.univ.filter IsWalk

noncomputable def total (n : ℕ) : ℕ :=
  (walks n).sum fun w =>
    let p := position w n
    p.1.natAbs + p.2.natAbs

theorem main :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ =>
        (total n : ℝ) / ((walks n).card * Real.rpow (n : ℝ) (3 / 4)))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a078798

