import Mathlib

namespace OMA.S_mo_311790

/-- On the real coordinate space with its coordinates arranged in a cycle,
prime dimension is characterized by the fact that every nonidentity cyclic
shift fixes exactly the constant vectors. We restrict to dimensions above one
since in dimension one there are no nonidentity shifts. -/
theorem main :
    ∀ (n : ℕ) (hn : 1 < n),
    n.Prime ↔ ∀ (k : ZMod n), k ≠ 0 → ∀ v : ZMod n → ℝ,
      (∀ i, v (i + k) = v i) → ∀ i, v i = v 0 := by
  sorry

end OMA.S_mo_311790
