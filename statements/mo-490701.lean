import Mathlib
/-! # Smooth structure on the leaf space of a foliation
https://mathoverflow.net/questions/490701

We test the proposed structure on the complete flat square torus. For every slope `a` the constant line field spanned by `(1,a)` is smooth and involutive. Its integral leaves are the projected affine lines, hence totally geodesic by the local Euclidean isometry of the lattice covering. The orbit setoid below identifies exactly the points on each such leaf. A necessary condition for a natural smooth manifold structure is Hausdorffness with the quotient topology.
-/
namespace OMA.S_mo_490701
abbrev Circle1 := AddCircle (1 : ℝ)
abbrev Torus2 := Circle1 × Circle1

def leaves (a : ℝ) : Setoid Torus2 where
  r p q := ∃ t : ℝ, q.1 = p.1 + (t : Circle1) ∧ q.2 = p.2 + ((a*t : ℝ) : Circle1)
  iseqv := by
    constructor
    · intro p; exact ⟨0, by simp, by simp⟩
    · rintro p q ⟨t,h,k⟩; exact ⟨-t, by simp [h], by simp [k]⟩
    · rintro p q s ⟨t,h,k⟩ ⟨u,h',k'⟩; exact ⟨t+u, by simp [h',h,add_assoc], by simp [k',k,mul_add,add_assoc]⟩

theorem main : ∀ a : ℝ, T2Space (Quotient (leaves a)) := by sorry
end OMA.S_mo_490701
