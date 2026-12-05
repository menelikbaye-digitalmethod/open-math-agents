import Mathlib

/-!
# Method to Generate Random Mutually Orthogonal Unitary Matrices

Source: https://mathoverflow.net/questions/171634
Credit: @marcusbuffett
-/

namespace OMA.S_mo_171634

open scoped BigOperators

open Matrix

/-- The shift-and-phase matrices indexed by two residues modulo the dimension. -/
noncomputable def weyl {n : ℕ} [NeZero n] (a b : ZMod n) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  fun i j => if i = j + a then ZMod.stdAddChar (b * j) else 0

/-- Draw one random unitary and multiply the deterministic Weyl family on the
left by that draw. Every realization is a family of `n²` unitary matrices
orthogonal for the Hilbert–Schmidt pairing. -/
theorem main :
    ∀ (n : ℕ) [NeZero n] (U : Matrix (ZMod n) (ZMod n) ℂ),
      U ∈ Matrix.unitaryGroup (ZMod n) ℂ →
      (∀ p : ZMod n × ZMod n,
        U * weyl p.1 p.2 ∈ Matrix.unitaryGroup (ZMod n) ℂ) ∧
      (∀ p q : ZMod n × ZMod n,
        ((U * weyl p.1 p.2)ᴴ * (U * weyl q.1 q.2)).trace =
          if p = q then (n : ℂ) else 0) := by sorry

end OMA.S_mo_171634
