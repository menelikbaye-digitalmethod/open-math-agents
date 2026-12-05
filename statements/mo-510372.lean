import Mathlib

/-! Source: https://mathoverflow.net/questions/510372 -/

open Filter
open scoped Topology

namespace OMA.S_mo_510372

abbrev Cyclic (n : ℕ) := ZMod (2 ^ n)

def centered (n : ℕ) (j : Cyclic n) : ℤ :=
  if (2 : ℤ) * j.val < ((2 ^ n : ℕ) : ℤ) then j.val else
    (j.val : ℤ) - ((2 ^ n : ℕ) : ℤ)

/-- The finite character indexed by b, evaluated at a, in circle coordinates. -/
noncomputable def pairing (n : ℕ) (a b : Cyclic n) : UnitAddCircle :=
  ZMod.toAddCircle (a * b)

/-- Balanced residues recover integer addition eventually. Dyadic residues
recover circle addition by convergence, and the finite pairings converge
to the integer-circle character pairing. -/
theorem main :
    (∀ a b : ℤ, ∀ᶠ n : ℕ in atTop,
      centered n (a : Cyclic n) = a ∧ centered n (b : Cyclic n) = b ∧
      centered n ((a : Cyclic n) + (b : Cyclic n)) = a + b) ∧
    ∀ x y : UnitAddCircle, ∃ u v : (n : ℕ) → Cyclic n,
      Tendsto (fun n => ZMod.toAddCircle (u n)) atTop (𝓝 x) ∧
      Tendsto (fun n => ZMod.toAddCircle (v n)) atTop (𝓝 y) ∧
      Tendsto (fun n => ZMod.toAddCircle (u n + v n)) atTop (𝓝 (x + y)) ∧
      ∀ a : ℤ, Tendsto (fun n => pairing n (a : Cyclic n) (u n)) atTop (𝓝 (a • x)) := by sorry

end OMA.S_mo_510372
