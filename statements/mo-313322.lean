import Mathlib

/-!
Source: https://mathoverflow.net/questions/313322
Formalization: AI-generated with Codex, submitted by @Genbox.

For a continuous scalar-valued function, values on any dense set are dense
in its full range. Applied to the Gelfand transform, this proves the easy
separability-to-countable-spectral-values direction once the standard
spectrum/range theorem is supplied. The converse and Banach-algebra spectrum
identification are not formalized.
-/
namespace OMA.S_mo_313322

theorem main : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) (D : Set X) (hD : Dense D),
    closure (f '' D) = closure (Set.range f) := by
  sorry

end OMA.S_mo_313322
