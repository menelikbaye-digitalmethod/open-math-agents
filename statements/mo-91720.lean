import Mathlib

/-! # Weak maximum principle with Neumann conditions on an infinite cylinder
https://mathoverflow.net/questions/91720

The strip with transverse section (0,1) is one smooth bounded-section case.
Regularity is expressed using extensions to the closed strip.
-/
namespace OMA.S_mo_91720

abbrev P := ℝ × ℝ × ℝ
noncomputable def dx (u : P → ℝ) (p : P) := deriv (fun x => u (p.1,x,p.2.2)) p.2.1
noncomputable def dy (u : P → ℝ) (p : P) := deriv (fun y => u (p.1,p.2.1,y)) p.2.2
noncomputable def dt (u : P → ℝ) (p : P) := deriv (fun t => u (t,p.2)) p.1

theorem main : ∀ (q : ℝ × ℝ → ℝ × ℝ) (k u : P → ℝ),
    ContDiff ℝ ⊤ q → ContDiff ℝ ⊤ k → ContDiff ℝ 1 u →
    (∀ t : ℝ, ContDiff ℝ 2 (fun xy : ℝ × ℝ => u (t,xy))) →
    Continuous (dx (dx u)) → Continuous (dx (dy u)) →
    Continuous (dy (dx u)) → Continuous (dy (dy u)) →
    (∀ t x y : ℝ, y ∈ Set.Ioo 0 1 → let p : P := (t,x,y);
      0 ≤ dt u p - dx (dx u) p - dy (dy u) p +
        (q (x,y)).1 * dx u p + (q (x,y)).2 * dy u p - k p * u p) →
    (∀ t x : ℝ, dy u (t,x,0) = 0 ∧ dy u (t,x,1) = 0) →
    (∀ x y : ℝ, y ∈ Set.Icc 0 1 → 0 ≤ u (0,x,y)) →
    ∀ t x y : ℝ, 0 ≤ t → y ∈ Set.Icc 0 1 → 0 ≤ u (t,x,y) := by sorry

end OMA.S_mo_91720
