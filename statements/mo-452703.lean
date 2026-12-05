import Mathlib

/-! # Higher coherences in A∞-spaces
https://mathoverflow.net/questions/452703
The circle is a strict topological group, hence admits constant higher coherences.
Its space of associators (paths between the two triple products) is not even
connected up to endpoint-preserving homotopy. -/
namespace OMA.S_mo_452703

abbrev T := Circle × Circle × Circle
noncomputable def leftProd : C(T, Circle) := ⟨fun x => (x.1 * x.2.1) * x.2.2, by fun_prop⟩
noncomputable def rightProd : C(T, Circle) := ⟨fun x => x.1 * (x.2.1 * x.2.2), by fun_prop⟩

theorem main : leftProd = rightProd ∧ ∃ p q : Path leftProd rightProd, ¬ p.Homotopic q := by sorry

end OMA.S_mo_452703
