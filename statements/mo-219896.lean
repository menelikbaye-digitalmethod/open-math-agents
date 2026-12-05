import Mathlib

/-!
# Bounds for first homology with coefficients in a normal subgroup's abelianization

MathOverflow 219896 asks how to compute or bound the first homology groups of a
finite p-group and its quotient by a normal subgroup, using the abelianization
of that subgroup with its induced conjugation action as coefficients.
https://mathoverflow.net/questions/219896

Both groups are finite. With H equal to G or G ⧸ N, their orders are bounded
by the order of Nᵃᵇ raised to the power |H| − 1.
-/

namespace OMA.S_mo_219896

variable {G : Type} [Group G]

/-- Conjugation by G on the abelianization of N, viewed as a ℤ-linear representation. -/
def conjRep (N : Subgroup G) [N.Normal] :
    Representation ℤ G (Additive (Abelianization N)) where
  toFun g :=
    (Abelianization.map (MulAut.conjNormal (H := N) g).toMonoidHom).toAdditive.toIntLinearMap
  map_one' := by
    ext a
    change Additive.ofMul (Abelianization.map (MulAut.conjNormal (H := N) 1).toMonoidHom a.toMul) = a
    rw [map_one]
    change Additive.ofMul (Abelianization.map (MonoidHom.id N) a.toMul) = a
    simp
  map_mul' g h := by
    ext a
    change Additive.ofMul
        (Abelianization.map (MulAut.conjNormal (H := N) (g * h)).toMonoidHom a.toMul) =
      Additive.ofMul
        (Abelianization.map (MulAut.conjNormal (H := N) g).toMonoidHom
          (Abelianization.map (MulAut.conjNormal (H := N) h).toMonoidHom a.toMul))
    rw [map_mul, Abelianization.map_map_apply]
    rfl

/-- The same coefficient action factored through G ⧸ N, since inner automorphisms
of N act trivially on its abelianization. -/
def quotientConjRep (N : Subgroup G) [N.Normal] :
    Representation ℤ (G ⧸ N) (Additive (Abelianization N)) :=
  QuotientGroup.lift N (conjRep N) (by
    intro g hg
    change conjRep N g = 1
    ext a
    change Additive.ofMul
      (Abelianization.map (MulAut.conjNormal (H := N) g).toMonoidHom a.toMul) = a
    let n : N := ⟨g, hg⟩
    change Additive.ofMul
      (Abelianization.map (MulAut.conjNormal (H := N) (n : G)).toMonoidHom a.toMul) = a
    rw [MulAut.conjNormal_val]
    have ha : ∀ x : Abelianization N,
        Abelianization.map (MulAut.conj n).toMonoidHom x = x := by
      rintro ⟨x⟩
      change Abelianization.map (MulAut.conj n).toMonoidHom (Abelianization.of x) =
        Abelianization.of x
      rw [Abelianization.map_of]
      change Abelianization.of (n * x * n⁻¹) = Abelianization.of x
      simp [mul_comm (Abelianization.of n), mul_assoc]
    rw [ha]
    rfl)

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → IsPGroup p G →
    ∀ (N : Subgroup G) [N.Normal],
      Finite (groupHomology.H1 (Rep.of (conjRep N))) ∧
      Finite (groupHomology.H1 (Rep.of (quotientConjRep N))) ∧
      Nat.card (groupHomology.H1 (Rep.of (conjRep N))) ≤
        Nat.card (Abelianization N) ^ (Nat.card G - 1) ∧
      Nat.card (groupHomology.H1 (Rep.of (quotientConjRep N))) ≤
        Nat.card (Abelianization N) ^ (Nat.card (G ⧸ N) - 1) := by
  sorry

end OMA.S_mo_219896
