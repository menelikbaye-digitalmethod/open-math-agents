import Mathlib
/-! # Matrices over ℤ_l
https://mathoverflow.net/questions/488480

Finite similarity test by linear algebra: compute the integral nullspace of the Sylvester matrix (e.g. by Smith reduction), take any generating family, and test only the indicated finite list of determinants. This works even without semisimplicity.
-/
namespace OMA.S_mo_488480
open Matrix
abbrev Mat (p n : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) ℤ_[p]
def intertw (p n : ℕ) [Fact p.Prime] (A B : Mat p n) : Submodule ℤ_[p] (Mat p n) where
  carrier := {X | X * A = B * X}
  zero_mem' := by simp
  add_mem' := by intro X Y h k; change (X+Y)*A = B*(X+Y); rw [add_mul,mul_add,h,k]
  smul_mem' := by intro c X h; change (c • X)*A = B*(c • X); rw [Matrix.smul_mul,Matrix.mul_smul,h]
theorem main : ∀ (p n : ℕ) [Fact p.Prime] (A B : Mat p n),
    (intertw p n A B).FG ∧ ∀ (k : ℕ) (E : Fin k → Mat p n),
    Submodule.span ℤ_[p] (Set.range E) = intertw p n A B →
    ((∃ U : (Mat p n)ˣ, (U : Mat p n) * A * ↑(U⁻¹) = B) ↔
      ∃ c : Fin k → ZMod p, (∑ i, c i • (E i).map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)).det ≠ 0) := by sorry
end OMA.S_mo_488480
