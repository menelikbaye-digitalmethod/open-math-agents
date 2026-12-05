import Mathlib

/-! # Automorphism of prime order for group of Lie type in
https://mathoverflow.net/questions/190974 -/

namespace OMA.S_mo_190974

open Equiv.Perm

/-- The fixed projective model of PSL₂(4) = A₅. Infinity is 4, and the two
non-prime-field points are 2 and 3. -/
abbrev S := alternatingGroup (Fin 5)

/-- Conjugation in the projective permutation model. -/
def conj (s : Equiv.Perm (Fin 5)) : MulAut S :=
  { toFun := fun x => ⟨s * x.val * s⁻¹, by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, mem_alternatingGroup.mp x.property]
      simp⟩
    invFun := fun x => ⟨s⁻¹ * x.val * s, by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, mem_alternatingGroup.mp x.property]
      simp⟩
    left_inv := fun x => Subtype.ext (by simp [mul_assoc])
    right_inv := fun x => Subtype.ext (by simp [mul_assoc])
    map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }

/-- In this model PGL₂(4) = PSL₂(4), so inner and diagonal automorphisms
are covered by conjugations by even permutations. Type A₁ has trivial diagram
symmetry. The fixed standard nonidentity field automorphism acts by exchanging
2 and 3. Is every automorphism of order p = 2 one of the listed forms? -/
theorem main : ∀ g : MulAut S, orderOf g = 2 →
    (∃ s : S, g = conj s.val) ∨
    g = conj (Equiv.swap (2 : Fin 5) 3) ∨ g = 1 := by sorry

end OMA.S_mo_190974
