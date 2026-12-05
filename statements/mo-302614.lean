import Mathlib
/-! # Singularities of quotient of a vector bundle by a lattice
https://mathoverflow.net/questions/302614

Use bundle coordinates on the disc and a basis of the integral local system.
The obstruction is local at the zero section, so continuous bundle coordinates suffice. -/
namespace OMA.S_mo_302614
abbrev D := Metric.ball (0 : ℂ) 1
def o : D := ⟨0, by simp⟩
abbrev E (g : ℕ) := Fin g → ℂ
abbrev H (g : ℕ) := Fin (2*g) → ℤ
def rel {g : ℕ} (f : D → H g →+ E g) : Setoid (D × E g) :=
  Setoid.comap Prod.fst ⊤ ⊓ { r := fun x y => x.1 = y.1 ∧ ∃ h, y.2 = x.2 + f x.1 h
                              iseqv := ⟨fun x => ⟨rfl, 0, by simp⟩, by
                                rintro x y ⟨e,h,p⟩; exact ⟨e.symm,-h, by rw [← e,p,map_neg]; abel⟩, by
                                rintro x y z ⟨e,h,p⟩ ⟨e',k,q⟩; exact ⟨e.trans e',h+k, by rw [q,← e,p,map_add]; abel⟩⟩ }
theorem main : ∀ (g : ℕ), 0 < g → ∀ (f : D → H g →+ E g),
  (∀ h, Continuous (fun t => f t h)) →
  (∀ t ≠ o, Function.Injective (f t) ∧ DiscreteTopology (f t).range ∧ IsCompact (Set.univ : Set (E g ⧸ (f t).range))) →
  Nonempty ((f o).ker ≃+ ℤ) → Submodule.span ℂ (Set.range (f o)) = ⊤ →
  ¬ ∃ U : Set (Quotient (rel f)), IsOpen U ∧ Quotient.mk (rel f) (o,0) ∈ U ∧ T2Space U := by sorry
end OMA.S_mo_302614
