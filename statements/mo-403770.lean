import Mathlib

/-! # Clarification of argument in “Elliptic curves over Q_infty are modular”
https://mathoverflow.net/questions/403770

In a Tate-module basis, the action on the ℓⁿ-torsion is obtained by reducing the ℓ-adic matrices modulo ℓⁿ. The Galois subgroup for the extension is the kernel of the map to its abelian Galois group. -/
namespace OMA.S_mo_403770

theorem main : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (G A : Type*) [Group G] [CommGroup A]
    (ρ : G →* GL (Fin 2) (PadicInt ℓ)) (hs : Function.Surjective ρ) (q : G →* A)
    (n : ℕ) (v : Fin 2 → ZMod (ℓ ^ n)),
    (∀ g ∈ q.ker, (((ρ g).val).map (PadicInt.toZModPow n)).mulVec v = v) → v = 0 := by
  sorry

end OMA.S_mo_403770
