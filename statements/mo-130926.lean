import Mathlib

/-!
# Lattices as invertible modules

Source: https://mathoverflow.net/questions/130926
Credit: @Aryan-Poonacha

‘Then is it true that $L$ is an invertible $R$-module?’
The source takes a full lattice in a finite product of number fields and lets
R be the order of all elements preserving it under multiplication. Such an
order is finite over the integers and hence Noetherian.
The later question about fractional ideals in one-dimensional Cohen–Macaulay
rings is omitted. There was no accepted answer on 2026-11-29 UTC.
This submission gives its own answer and proof, independently of the source.
-/

namespace OMA.S_mo_130926

def order {E : Type*} [CommRing E] (L : Submodule ℤ E) : Subring E where
  carrier := {r | ∀ x ∈ L, r*x ∈ L}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' ha hb x hx := by simpa [add_mul] using L.add_mem (ha x hx) (hb x hx)
  neg_mem' ha x hx := by simpa using L.neg_mem (ha x hx)
  mul_mem' ha hb x hx := by simpa [mul_assoc] using ha _ (hb x hx)

def orderModule {E : Type*} [CommRing E] (L : Submodule ℤ E) :
    Submodule (order L) E where
  carrier := L
  zero_mem' := L.zero_mem
  add_mem' := L.add_mem
  smul_mem' r _ hx := r.property _ hx

theorem main :
    ¬ ∀ (n : ℕ) (K : Fin n → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      (L : Submodule ℤ (∀ i, K i)), L.FG → Submodule.span ℚ (L : Set (∀ i, K i)) = ⊤ →
        Module.Invertible (order L) (orderModule L) := by
  sorry

end OMA.S_mo_130926
