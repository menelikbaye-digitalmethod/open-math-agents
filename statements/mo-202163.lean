import Mathlib

/-! Source: https://mathoverflow.net/questions/202163 -/

namespace OMA.S_mo_202163

open LinearMap

/-- In the Weyl algebra in odd prime characteristic, an inner derivation is nilpotent exactly when a power of its defining element with exponent a power of the characteristic is central. The criterion holds for every associative algebra in that characteristic. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k A : Type*) [Field k] [CharP k p]
    [Ring A] [Algebra k A] [Nontrivial A] (q : A),
    IsNilpotent (mulLeft k q - mulRight k q : Module.End k A) ↔
      ∃ j : ℕ, ∀ h : A, q ^ (p ^ j) * h = h * q ^ (p ^ j) := by sorry

end OMA.S_mo_202163
