import Mathlib

/-! Are there any known ``topological" invariants for branched coverings?
https://mathoverflow.net/questions/202519

The frontier of a target subset pulls back to the frontier of its whole
inverse image. This gives a topological invariant in pullback form, even
at branch points.
-/

namespace OMA.S_mo_202519

theorem main :
    ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → IsOpenMap f → ∀ S : Set Y,
        frontier (f ⁻¹' S) = f ⁻¹' frontier S := by sorry

end OMA.S_mo_202519
