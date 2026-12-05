import Mathlib

/-! # Enumerating encircled points
Source: https://mathoverflow.net/questions/393670

A diagram records incidences between dots and circles, with neither set of
objects intrinsically ordered. On the sphere either side of each circle can
be used to record its incidences.
-/

namespace OMA.S_mo_393670

abbrev Diagram (n m : ℕ) := Fin n → Fin m → Bool

def transform {n m : ℕ} (A : Diagram n m) (p : Equiv.Perm (Fin n))
    (q : Equiv.Perm (Fin m)) (f : Fin m → Bool) : Diagram n m :=
  fun i j => (A (p i) (q j)).xor (f j)

def Same {n m : ℕ} (sphere : Bool) (A B : Diagram n m) : Prop :=
  ∃ (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (f : Fin m → Bool),
    (∀ j, f j = true → sphere = true) ∧ B = transform A p q f

def bits {n m : ℕ} (A : Diagram n m) : List Bool :=
  List.ofFn fun k : Fin (n * m) => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def presentations {n m : ℕ} (sphere : Bool) (A : Diagram n m) :
    Finset (List Bool) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin m) × (Fin m → Bool))).filter
    (fun t => ∀ j, t.2.2 j = true → sphere = true)).image
    (fun t => bits (transform A t.1 t.2.1 t.2.2))

/-- The least flattened incidence word is a complete canonical notation, in
both the plane and sphere models, for every number of dots and circles. -/
theorem main : ∀ (n m : ℕ) (sphere : Bool) (A B : Diagram n m),
    (presentations sphere A).min = (presentations sphere B).min ↔ Same sphere A B := by
  sorry

end OMA.S_mo_393670
