import Mathlib

/-! Source: https://mathoverflow.net/questions/419963 -/

namespace OMA.S_mo_419963

open TrivSqZeroExt

abbrev A (k : Type*) [Field k] := TrivSqZeroExt k (k × k)

def u (k : Type*) [Field k] : A k := inr (1, 0)
def v (k : Type*) [Field k] : A k := inr (0, 1)

def U (k : Type*) [Field k] : Ideal (A k) := Ideal.span {u k}
def V (k : Type*) [Field k] : Ideal (A k) := Ideal.span {v k}

/-- A square-zero radical in a finite-dimensional local algebra splits into two simple left submodules, but no idempotent of the algebra projects the radical onto just one of them by right multiplication. -/
theorem main : ∀ (k : Type*) [Field k],
    IsAtom (U k) ∧ IsAtom (V k) ∧ Disjoint (U k) (V k) ∧
    ¬ ∃ e : A k, IsIdempotentElem e ∧
      (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) =
        (U k : Set (A k)) := by sorry

end OMA.S_mo_419963
