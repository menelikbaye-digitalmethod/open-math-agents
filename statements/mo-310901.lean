import Mathlib

namespace OMA.S_mo_310901

/-- https://mathoverflow.net/questions/310901
For n=K=1, the lattice 2ℤ has determinant equal to the length of the unit
ball. Its intersection with the interval [-2k,2k] consists of exactly 2k+1
points. This is a fixed-lattice, zero-shift case, not the random limit.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ k : ℕ,
    ((Finset.Icc (-(k : ℤ)) (k : ℤ)).image (fun z => 2 * z)).card = 2 * k + 1 ∧
    ∀ z : ℤ, |2 * z| ≤ 2 * (k : ℤ) ↔ z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
  sorry

end OMA.S_mo_310901