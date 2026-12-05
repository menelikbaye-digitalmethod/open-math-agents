import Mathlib

/-!
# Square billiard racks for every number of balls

Source: https://mathoverflow.net/questions/437980.
Fix the disk radius to one by scaling and let the square side length
vary. Rigidity means that even simultaneous continuous motions of all
disks inside the fixed square have to leave every center unchanged.
-/

namespace OMA.S_mo_437980

abbrev Centers (n : ℕ) := Fin n → Fin 2 → ℝ

def Packing {n : ℕ} (L : ℝ) (p : Centers n) : Prop :=
  (∀ i j, p i j ∈ Set.Icc 1 (L - 1)) ∧
    ∀ i j, i ≠ j → 4 ≤ ∑ k : Fin 2, (p i k - p j k) ^ 2

def Rigid {n : ℕ} (L : ℝ) (p : Centers n) : Prop :=
  ∀ path : C(unitInterval, Centers n), path 0 = p →
    (∀ t, Packing L (path t)) → ∀ t, path t = p

theorem main :
    ∀ n : ℕ, 0 < n → ∃ (L : ℝ) (p : Centers n),
      2 ≤ L ∧ Packing L p ∧ Rigid L p := by
  sorry

end OMA.S_mo_437980
