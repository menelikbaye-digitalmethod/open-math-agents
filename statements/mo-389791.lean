import Mathlib

namespace OMA.S_mo_389791

/-- Zhu's algebra for the Virasoro VOA, https://mathoverflow.net/questions/389791.
`L n` denotes the Virasoro mode `L_{-n}`. Only nonpositive modes
are needed here, so the central term does not occur. The spanning
hypothesis is the vacuum-module spanning property. The span in the
conclusion is that of the three-term expressions (4.1), not the
space defined by all Zhu residues. -/
theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℂ V]
    (L : ℕ → Module.End ℂ V) (vac : V),
    (∀ (m n : ℕ) (a : V), L m (L n a) - L n (L m a) =
      ((n : ℂ) - (m : ℂ)) • L (n+m) a) →
    L 0 vac = 0 → L 1 vac = 0 →
    Submodule.span ℂ (Set.range fun ns : List ℕ =>
      ns.foldr (fun n v => L (n+1) v) vac) = ⊤ →
    ∀ b : V, (L 1 + L 0) b ∈ Submodule.span ℂ
      {v | ∃ (n : ℕ) (a : V),
        v = (L (n+3) + (2 : ℂ) • L (n+2) + L (n+1)) a} := by sorry

end OMA.S_mo_389791
