import Mathlib

open BigOperators

namespace OMA.S_mo_387185

def A (m : ℕ) : Matrix (Fin m) (Fin (m+1)) ℤ :=
  fun i j => if j = Fin.castSucc i then -2
             else if j = Fin.succ i then 1 else 0

def g (m : ℕ) : Fin (m+1) → ℤ :=
  fun i => (2 : ℤ) ^ i.val

theorem main : ∀ (m : ℕ),
    (∀ i : Fin m,
      (Finset.univ.filter (fun j : Fin (m+1) => A m i j ≠ 0)).card ≤ 2) ∧
    (∀ j : Fin (m+1),
      (Finset.univ.filter (fun i : Fin m => A m i j ≠ 0)).card ≤ 2) ∧
    (∀ v : Fin (m+1) → ℤ, (A m).mulVec v = 0 →
      ∃ c : ℤ, v = c • g m) ∧
    (∀ v : Fin (m+1) → ℤ, (A m).mulVec v = 0 → v ≠ 0 →
      (∑ i : Fin (m+1), (v i)^2) ≥ (4 : ℤ)^m) ∧
    (A m).mulVec (g m) = 0 := by
  sorry

end OMA.S_mo_387185
