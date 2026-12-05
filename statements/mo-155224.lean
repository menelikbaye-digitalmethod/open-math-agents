import Mathlib

/-!
# MathOverflow 155224

Source: https://mathoverflow.net/questions/155224

Being locally free does not descend along fpqc covers (Stacks Tag
05VF): there is a projective module which is not Zariski-locally free,
but becomes free after a faithfully flat base change. The same
question for fppf covers is open. In other words: if `A → B` is
faithfully flat and of finite presentation, and `M` is an `A`-module
for which `B ⊗[A] M` is free, must `M` be Zariski-locally free?

The answer is yes when `M` is finite, and also when `A` is Noetherian
(by results of Bass). The open case is that of an infinitely generated
module over a general commutative ring. The question is also recorded,
still unanswered, as Stacks Remark 35.7.8 (Tag 05VF).

Here "Zariski-locally free" means that `Spec A` is covered by basic
opens `D(s_i)` on which the localization of `M` is free (possibly of
infinite rank). Since `Spec A` is quasi-compact, a finite such cover
suffices.
-/

open LocalizedModule TensorProduct

namespace OMA.S_mo_155224

universe u v

/-- An `R`-module is Zariski-locally free if `Spec R` admits a finite
cover by basic opens on which the module becomes free. -/
def Module.IsZariskiLocallyFree (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ (n : ℕ) (s : Fin n → R),
    Ideal.span (Set.range s) = ⊤ ∧
      ∀ i, Module.Free (Localization.Away (s i)) (LocalizedModule.Away (s i) M)

/-- If `A → B` is faithfully flat of finite presentation and
`B ⊗[A] M` is free, is `M` Zariski-locally free as an `A`-module? -/
theorem main :
    ∀ (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B]
      [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B]
      (M : Type v) [AddCommGroup M] [Module A M],
      Module.Free B (B ⊗[A] M) →
        Module.IsZariskiLocallyFree A M := by
  sorry

end OMA.S_mo_155224
