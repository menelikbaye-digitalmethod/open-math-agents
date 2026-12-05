import Mathlib

/-! # Bounds on k-tuple points for intersections of hyperplanes
https://mathoverflow.net/questions/284300

Over the two-element field each projective point has a unique nonzero vector representative. -/
namespace OMA.S_mo_284300
abbrev V (n : ℕ) := Fin (n+1) → ZMod 2
noncomputable def mult {n d : ℕ} (H : Fin d → Submodule (ZMod 2) (V n)) (x : V n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => x ∈ H i).card
noncomputable def t {n d : ℕ} (H : Fin d → Submodule (ZMod 2) (V n)) (k : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (V n)).erase 0).filter fun x => mult H x = k).card

theorem main : ∀ (n d m : ℕ) (_ : 0 < n) (_ : n ≤ m) (_ : m ≤ d)
    (H : Fin d → Submodule (ZMod 2) (V n)), Function.Injective H →
    (∀ i, Module.finrank (ZMod 2) (H i) = n) →
    m * (∑ k ∈ Finset.Icc m d, t H k) ≤ d * (2^n - 1) := by sorry
end OMA.S_mo_284300
