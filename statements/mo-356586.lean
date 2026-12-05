import Mathlib
/-! # m-regularity of sheaves
https://mathoverflow.net/questions/356586

Cohomological formulation of the requested deduction for the terms of the minimal resolution. K₀ is the ideal sheaf, Kₐ₊₁ is the kernel of Eₐ₊₁ → Kₐ. `V a q t` denotes vanishing of H^q(Kₐ(t)); `F a q t` denotes vanishing for Eₐ₊₁. `d a` lists its minimal generator shifts. The hypotheses record regularity-generation, cohomology of line bundles, and the long exact cohomology sequence (including surjectivity on sections from the graded resolution). -/
namespace OMA.S_mo_356586

def Regular (H : ℕ → ℤ → Prop) (m : ℤ) := ∀ q : ℕ, 0 < q → H q (m-q)

theorem main : ∀ (V F : ℕ → ℕ → ℤ → Prop) (d : ℕ → Set ℤ)
    (initial : Regular (V 0) 3)
    (generation : ∀ a m, Regular (V a) m → ∀ s ∈ d a, s ≤ m)
    (split : ∀ a (m : ℤ), (∀ s ∈ d a, s ≤ m) → ∀ q : ℕ, 0 < q → ∀ t : ℤ, m-q ≤ t → F a q t)
    (sections : ∀ a t, F a 1 t → V (a+1) 1 t)
    (les : ∀ a q t, 0 < q → V a q t → F a (q+1) t → V (a+1) (q+1) t),
    ∀ a : ℕ, Regular (V a) (a+3) ∧ Regular (F a) (a+3) ∧ ∀ s ∈ d a, s ≤ (a:ℤ)+3 := by sorry
end OMA.S_mo_356586
