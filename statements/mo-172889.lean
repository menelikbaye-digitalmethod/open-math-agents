import Mathlib

/-! # Universal ribbon category of ribbon graphs

Source: https://mathoverflow.net/questions/172889

We isolate a necessary object-level assertion of the proposed theorem, in
order to disprove it. Objects of Turaev's graph category are words of signed
colors, with concatenation as tensor and the empty boundary as tensor unit.
`true` is the positive sign. `I` and `tensor` denote the unit and tensor on
colors. No arrow or duality data enter the two necessary strictness laws.
-/
namespace OMA.S_mo_172889

abbrev Boundary (V : Type) := List (V × Bool)

def StrictObjects {V : Type} (I : V) (tensor : V → V → V)
    (i : V → Boundary V) : Prop :=
  i I = [] ∧ ∀ X Y, i (tensor X Y) = i X ++ i Y

/-- Even the object assignment required of the proposed strict inclusion
would have to satisfy these laws (in particular for the terminal category). -/
theorem main : ∀ (V : Type) (I : V) (tensor : V → V → V),
    StrictObjects I tensor (fun X => [(X, true)]) := by sorry

end OMA.S_mo_172889
