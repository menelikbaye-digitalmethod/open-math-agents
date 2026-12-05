import Mathlib

namespace OMA.S_mo_461192

/-- MathOverflow 461192, "Nilpotent elements of $K=(\mathbb{Z}/n \mathbb{Z})[x]/f(x)$"
https://mathoverflow.net/questions/461192

For an integer `n` and `f ∈ ℤ[x]`, let `K = (ℤ/nℤ)[x]/(f)` (here `AdjoinRoot` of the image of
`f` in `(ZMod n)[X]`) and `S = {g ∈ K : g² = 0}`. The asker looks for large subsets `S' ⊆ S`
with `∏ S' ≠ 0` and reports "Numerical experiments suggest `|S'| = 1`", i.e. that every finite
`S' ⊆ S` with nonzero product has at most one element. We state that suggested claim. -/
theorem main : ∀ (n : ℕ) (f : Polynomial ℤ)
    (S' : Finset (AdjoinRoot (f.map (Int.castRingHom (ZMod n))))),
    (∀ g ∈ S', g ^ 2 = 0) → S'.prod id ≠ 0 → S'.card ≤ 1 := by
  sorry

end OMA.S_mo_461192

