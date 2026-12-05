import Mathlib
/-! # Dold-Thom with homotopy symmetric powers
https://mathoverflow.net/questions/462627

Restrict the proposed isomorphism to connected pointed groupoids BG, in degree one.
In the groupoid model the homotopy quotient is the action groupoid: an arrow
at the base tuple is a permutation of its indices together with one G-arrow
per index. Stabilization extends by the identity on new indices. We represent
these stable arrows on the disjoint union of regular right G-torsors: they
permute the torsors by equivariant bijections, identically off a finite stage.
Degree-one integral homology of BG is the abelianization of G (reduction
does not affect degree one).
-/
namespace OMA.S_mo_462627

def stableArrows (G : Type) [Group G] : Subgroup (Equiv.Perm (ℕ × G)) where
  carrier := {p | (∀ i g h, p (i, g * h) = ((p (i,g)).1, (p (i,g)).2 * h)) ∧ ∃ n : ℕ, ∀ i ≥ n, ∀ g, p (i,g) = (i,g)}
  one_mem' := by simp
  mul_mem' := by
    rintro p q ⟨hp,n,hn⟩ ⟨hq,m,hm⟩
    constructor
    · intro i g h
      simp only [Equiv.Perm.mul_apply, hq, hp]
    · exact ⟨max n m, fun i hi g => by simp [Equiv.Perm.mul_apply, hm i (le_trans (le_max_right _ _) hi), hn i (le_trans (le_max_left _ _) hi)]⟩
  inv_mem' := by
    rintro p ⟨hp,n,hn⟩
    constructor
    · intro i g h
      apply p.injective
      change p (p.symm (i,g*h)) = p ((p.symm (i,g)).1, (p.symm (i,g)).2*h)
      rw [Equiv.apply_symm_apply, hp]
      simp
    · exact ⟨n, fun i hi g => p.injective (by simp [hn i hi])⟩

theorem main : ∀ (G : Type) [Group G], Nonempty (stableArrows G ≃* Abelianization G) := by sorry
end OMA.S_mo_462627
