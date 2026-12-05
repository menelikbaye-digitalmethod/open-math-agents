import Mathlib

/-! # Obstruction to finding a Whitney disk
Source: https://mathoverflow.net/questions/468497
-/
namespace OMA.S_mo_468497

def ambient {M : Type*} [TopologicalSpace M] {S : Set M} {x y : M}
    (hx : x ∈ S) (hy : y ∈ S) (a : Path (⟨x,hx⟩ : S) ⟨y,hy⟩) :
    Path.Homotopic.Quotient x y :=
  Path.Homotopic.Quotient.mk (a.map continuous_subtype_val)

theorem main : ∀ {M : Type*} [TopologicalSpace M] (P Q : Set M) (x y : M)
    (hx : x ∈ P) (hy : y ∈ P) (hx' : x ∈ Q) (hy' : y ∈ Q)
    (a : Path (⟨x,hx⟩ : P) ⟨y,hy⟩) (b : Path (⟨y,hy'⟩ : Q) ⟨x,hx'⟩),
    (∃ (c : Path (⟨x,hx⟩ : P) ⟨y,hy⟩) (d : Path (⟨y,hy'⟩ : Q) ⟨x,hx'⟩),
        (ambient hx hy c).trans (ambient hy' hx' d) = Path.Homotopic.Quotient.refl x) ↔
    ∃ (p : Path (⟨x,hx⟩ : P) ⟨x,hx⟩) (q : Path (⟨x,hx'⟩ : Q) ⟨x,hx'⟩),
        (ambient hx hy a).trans (ambient hy' hx' b) =
          (ambient hx hx p).trans (ambient hx' hx' q) := by sorry

end OMA.S_mo_468497
