import Mathlib

/-! # Twisted cycles over Fuchsian differential equations
https://mathoverflow.net/questions/77844

Use cellular homology on a bouquet of three oriented circles, a spine of the
plane punctured at 0, 1 and x (distinct). With one vertex, the boundary of
an edge carrying v is its transported value minus v. There are no 2-cells,
so the kernel is H₁ itself. The units m are the three meridian holonomies
of the dual line system (inverse branch multipliers for the given powers).
Constant coefficients correspond to all three units being 1.
-/
namespace OMA.S_mo_77844

noncomputable def boundary (m : Fin 3 → ℂˣ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, ((m i : ℂ) - 1) • LinearMap.proj i

theorem main : ∀ m : Fin 3 → ℂˣ,
    Module.finrank ℂ (boundary m).ker = if ∀ i, m i = 1 then 3 else 2 := by sorry

end OMA.S_mo_77844
