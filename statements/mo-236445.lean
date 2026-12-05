import Mathlib

/-! Source: https://mathoverflow.net/questions/236445 -/

namespace OMA.S_mo_236445

open Filter

/-- The quotient limit has the relations that hold eventually in the quotients.
For an element of the marked limit group, evaluate any representative word
in the approximating marked groups to test membership in the kernel. -/
theorem main :
    ∀ (m : ℕ) (G A : Type) [Group G] [Group A]
      (Gi : ℕ → Type) [∀ i, Group (Gi i)] (Ki : ∀ i, Subgroup (Gi i))
      (g : FreeGroup (Fin m) →* G) (a : FreeGroup (Fin m) →* A)
      (gi : ∀ i, FreeGroup (Fin m) →* Gi i),
      Function.Surjective g → Function.Surjective a →
      (∀ w, ∀ᶠ i in atTop, gi i w = 1 ↔ g w = 1) →
      (∀ w, ∀ᶠ i in atTop, gi i w ∈ Ki i ↔ a w = 1) →
      ∃ φ : G →* A, Function.Surjective φ ∧ φ.comp g = a ∧
        ∀ w, g w ∈ φ.ker ↔ ∀ᶠ i in atTop, gi i w ∈ Ki i := by sorry

end OMA.S_mo_236445
