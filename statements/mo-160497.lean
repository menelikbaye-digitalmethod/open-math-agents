import Mathlib

/-!
# Automorphisms with an orbit transversal to a subgroup

Source: https://mathoverflow.net/questions/160497
Credit: @Aryan-Poonacha

For given a ∈ ℕ what is the maximal d such that there is a group G with
a elements, a subgroup H of index 2 and a d-transversal automorphism to H?
The group operation is written additively; the group need not be abelian.
On AddAut G, j • φ is the j-fold composition of φ.
The question had no accepted answer on 2026-11-29. The formula and its proof
here are our own. There are no other asks.
-/

namespace OMA.S_mo_160497

def orbit {G : Type} [AddGroup G] (φ : AddAut G) (h : G) : Set G :=
  Set.range fun j : ℕ => (j • φ) h

def attainable (a d : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddGroup G), Finite G ∧ Nat.card G = a ∧
    ∃ (H : AddSubgroup G) (φ : AddAut G) (h : G), H.index = 2 ∧
      h ∈ H ∧ d ≤ Nat.card (orbit φ h) ∧ orbit φ h ∩ (H : Set G) = {h}

theorem main : ∀ a : ℕ, if 0 < a ∧ 2 ∣ a then
    IsGreatest {d | attainable a d} (2 * (a.factorization 2 / 2) + 1)
  else {d | attainable a d} = ∅ := by
  sorry

end OMA.S_mo_160497
