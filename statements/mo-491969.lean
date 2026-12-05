import Mathlib

namespace OMA.S_mo_491969

/-- Restriction of a Schwartz function to Bruhat open cell over p-adic field.
https://mathoverflow.net/questions/491969

The characterization is stated for a dense open subspace of a Hausdorff space,
so it applies to the open dense Bruhat cell in the p-adic general linear group.
In addition to local constancy and compact ambient closure of the nonzero set,
the function must be constant on the part of the cell in some neighborhood of
each point outside the cell. -/
theorem main : ∀ (X Y : Type*) [TopologicalSpace X] [T2Space X]
    [Zero Y] (Ω : Set X), IsOpen Ω → Dense Ω → ∀ (g : Ω → Y),
    (∃ f : X → Y, IsLocallyConstant f ∧ HasCompactSupport f ∧
      ∀ x : Ω, f x = g x) ↔
    (IsLocallyConstant g ∧
      IsCompact (closure ((fun x : Ω => (x : X)) '' Function.support g)) ∧
      ∀ x : X, x ∉ Ω → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ c : Y, ∀ y : Ω, (y : X) ∈ U → g y = c) := by
  sorry

end OMA.S_mo_491969
