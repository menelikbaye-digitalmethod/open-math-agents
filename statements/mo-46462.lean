import Mathlib

/-! Original question: https://mathoverflow.net/questions/46462 -/
namespace OMA.S_mo_46462

/-- Products may have repeated factors and different lengths. -/
def productIdeal {R : Type*} [CommRing R] {ι : Type*} {n : ι → ℕ}
    (L : (i : ι) → Fin (n i) → R) : Ideal R :=
  Ideal.span (Set.range fun i => ∏ j, L i j)

def choiceIdeal {R : Type*} [CommRing R] {ι : Type*} {n : ι → ℕ}
    (L : (i : ι) → Fin (n i) → R) (c : (i : ι) → Fin (n i)) : Ideal R :=
  Ideal.span (Set.range fun i => L i (c i))

theorem main : ∀ (R : Type) [CommRing R] (ι : Type) (n : ι → ℕ) (L : (i : ι) → Fin (n i) → R),
  (productIdeal L).radical = ⨅ c : (i : ι) → Fin (n i), (choiceIdeal L c).radical := by
  sorry

end OMA.S_mo_46462
