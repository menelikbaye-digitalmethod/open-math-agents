import Mathlib

/-!
# Epimorphisms and quotients in Sch versus $\mathrm{Sh}(\mathrm{Ring}^{\mathrm{op}},\mathrm{Zar})$
Source: https://mathoverflow.net/questions/433894
Credit: @Aryan-Poonacha
Are there epimorphisms in $\Sch$ which are not epimorphisms in the larger category of sheaves on $\Ring^{\op}$ for a given topology?
No accepted answer on 2026-11-29. Marc Hoyois's comment of 2022-11-04 gives the affirmative answer using free
finite group actions. Only the Lean formalization is this submission's own.
Here the two-element group acts by complex conjugation.
Left out: The subsequent asks seek criteria for preserving epimorphisms, categorical quotients by internal equivalence relations, and examples of such quotients in practice.
For the big Zariski topology, a sheaf epimorphism lifts every affine test section
on an affine open neighborhood of each point. We use this local lifting criterion.
-/
namespace OMA.S_mo_433894

open CategoryTheory AlgebraicGeometry

theorem main :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y), Epi f ∧
      ¬ (∀ T : Scheme.{0}, IsAffine T →
        ∀ (g : T ⟶ Y) (t : T),
          ∃ (U : Scheme.{0}) (j : U ⟶ T) (u : U) (s : U ⟶ X),
            IsAffine U ∧ IsOpenImmersion j ∧ j u = t ∧ s ≫ f = j ≫ g) := by
  sorry

end OMA.S_mo_433894
