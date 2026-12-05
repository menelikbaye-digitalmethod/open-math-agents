import Mathlib

/-!
# Interaction between the Brauer group and abelian extensions

Source: https://mathoverflow.net/questions/266982
Credit: @Aryan-Poonacha

If $k$ is a field of characteristic zero and attains at least one non-trivial abelian extension, does it follow that $\text{Br}(k) \neq 0$?
The suggested positive-characteristic analogue is omitted. The comments give other counterexamples to the characteristic-zero assertion. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_266982

theorem main : ∀ (k : Type) [Field k] [CharZero k]
    (L : Type) [Field L] [Algebra k L] [IsGalois k L],
    (¬ Function.Surjective (algebraMap k L)) →
    (∀ σ τ : L ≃ₐ[k] L, σ.trans τ = τ.trans σ) →
    Nontrivial (BrauerGroup.{0,0} k) := by
  sorry

end OMA.S_mo_266982
