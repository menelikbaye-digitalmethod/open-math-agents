import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Inverting the orthogonal field transformation

Morris Ang and Ewain Gwynne, *Supercritical Liouville quantum gravity and CLE₄*,
Section 2.5.2, equations (2.14), (2.22) and (2.23).
https://arxiv.org/abs/2308.11832

The critical field and the independent field are recovered by the same
linear transformation that produced the supercritical field and its dual.
The identity is pointwise algebra on the real vector space of fields.
-/
namespace OMA.S_arxiv_2308_11832

theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℝ V],
    ∀ Q : ℝ, 0 < Q → Q < 2 → ∀ Φ₂ Ψ : V,
    let a := Q / 2
    let b := Real.sqrt (4 - Q^2) / 2
    let Φ := a • Φ₂ + b • Ψ
    let Φdual := b • Φ₂ - a • Ψ
    a • Φ + b • Φdual = Φ₂ ∧ b • Φ - a • Φdual = Ψ := by
  sorry

end OMA.S_arxiv_2308_11832
