import Mathlib

/-!
# Rank-two elementary abelian images in GL₄(Fₚ) and their split groups

Source: https://mathoverflow.net/questions/375835

The additive elementary abelian groups are written multiplicatively for the
semidirect-product construction. Every group automorphism of the additive
group of the prime-field vector space is Fₚ-linear. We count sets of
equivalent faithful actions separately for abstract group isomorphism and
conjugacy of images in the automorphism group of the four-space.
-/

namespace OMA.S_mo_375835

abbrev V (p : ℕ) := Multiplicative (Fin 4 → ZMod p)
abbrev H (p : ℕ) := Multiplicative (Fin 2 → ZMod p)
abbrev Action (p : ℕ) := {f : H p →* MulAut (V p) // Function.Injective f}

def abstractClass (p : ℕ) (f : Action p) : Set (Action p) :=
  {g | Nonempty ((V p ⋊[f.val] H p) ≃* (V p ⋊[g.val] H p))}

def imageClass (p : ℕ) (f : Action p) : Set (Action p) :=
  {g | ∃ u : MulAut (V p),
    f.val.range.map (MulAut.conj u).toMonoidHom = g.val.range}

theorem main :
    ∀ p : ℕ, p.Prime →
      let count : ℕ := if p = 2 then 6 else if p = 3 then 10 else 12
      Nat.card (Set.range (abstractClass p)) = count ∧
      Nat.card (Set.range (imageClass p)) = count := by
  sorry

end OMA.S_mo_375835
