import Mathlib

/-!
# Extensions of $Z/p$ by $Z/p$ and uniqueness of cokernels

Source: https://mathoverflow.net/questions/92986
Credit: @marcusbuffett
-/

namespace OMA.S_mo_92986

open scoped BigOperators

def inclusion (p : ℕ) : ZMod p →+ ZMod (p ^ 2) :=
  ZMod.lift p ⟨p • Int.castAddHom (ZMod (p ^ 2)), by
    change p • ((p : ℤ) : ZMod (p ^ 2)) = 0
    rw [nsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← pow_two, ZMod.natCast_self]⟩

def projection (p : ℕ) (i : ZMod p) : ZMod (p ^ 2) →+ ZMod p :=
  (AddMonoidHom.mulLeft i).comp (ZMod.castHom (by rw [pow_two]; exact dvd_mul_right p p) _).toAddMonoidHom

def IsCokernel {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (q : B →+ C) : Prop :=
  q.comp f = 0 ∧ ∀ (D : Type) [AddCommGroup D] (g : B →+ D), g.comp f = 0 →
    ∃! u : C →+ D, u.comp q = g

/-- The quotients differ by a unique change of coordinates on the target.
An equivalence of extensions must instead fix both endpoints. -/
theorem main : ∀ (p : ℕ) (_ : Fact p.Prime),
    Function.Injective (inclusion p) ∧
    (∀ i : (ZMod p)ˣ, IsCokernel (inclusion p) (projection p i)) ∧
    ∀ i j : (ZMod p)ˣ,
      (∃ e : ZMod p ≃+ ZMod p,
          e.toAddMonoidHom.comp (projection p i) = projection p j) ∧
      ((∃ e : ZMod (p ^ 2) ≃+ ZMod (p ^ 2),
          e.toAddMonoidHom.comp (inclusion p) = inclusion p ∧
          (projection p j).comp e.toAddMonoidHom = projection p i) ↔ i = j) := by
  sorry

end OMA.S_mo_92986
