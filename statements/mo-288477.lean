import Mathlib
/-! # Normal form for finite groups
https://mathoverflow.net/questions/288477
The finite search enumerates all numberings and encodes the least multiplication
table as a unary string. Explicit finite groups include all permutation groups.
-/
namespace OMA.S_mo_288477
variable (G : Type) [Group G] [Fintype G] [DecidableEq G]
def table {n : ℕ} (e : Fin n ≃ G) := List.ofFn fun i => List.ofFn fun j => (e.symm (e i * e j)).val
def tables := Finset.univ.image (table G (n := Fintype.card G))
def least := if h : (tables G).Nonempty then (tables G).min' h else []
def normalForm : String := String.ofList (List.replicate (Encodable.encode (least G)) 'x')
theorem main : ∀ (G H : Type) [Group G] [Fintype G] [DecidableEq G] [Group H] [Fintype H] [DecidableEq H], normalForm G = normalForm H ↔ Nonempty (G ≃* H) := by sorry
end OMA.S_mo_288477
