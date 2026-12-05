import Mathlib

/-!
# Pulling back a short exact sequence of Banach spaces

Leandro Candido, Marek Cúth, and Benjamin Vejnar,
*On the weak-star separability of the space of Lipschitz functions*, Lemma 3.
https://arxiv.org/abs/2406.03982

The pullback of a short exact sequence along a bounded linear map is a
short exact sequence with the same kernel, and the canonical diagram
commutes. A Lipschitz or bounded linear section of the original
quotient induces a section of the same kind on the pullback.
-/

namespace OMA.S_arxiv_2406_03982

open ContinuousLinearMap
open scoped NNReal

def pullback {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : Y →L[ℝ] Z) (T : W →L[ℝ] Z) :
    Submodule ℝ (Y × W) :=
  (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)).ker

theorem main : ∀ {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (d : X →L[ℝ] Y) (Q : Y →L[ℝ] Z) (T : W →L[ℝ] Z)
    (hd : Function.Injective d) (hQ : Function.Surjective Q)
    (hex : Q.ker = d.range),
    CompleteSpace (pullback Q T) ∧
    ∃ s : X →L[ℝ] pullback Q T, ∃ p : pullback Q T →L[ℝ] W,
      Function.Injective s ∧ Function.Surjective p ∧ p.ker = s.range ∧
      (∀ x, (s x).val.1 = d x) ∧ (∀ z, p z = z.val.2 ∧ Q z.val.1 = T (p z)) ∧
      ((∃ K : ℝ≥0, ∃ f : Z → Y, LipschitzWith K f ∧ Function.RightInverse f Q) →
        ∃ K : ℝ≥0, ∃ g : W → pullback Q T,
          LipschitzWith K g ∧ Function.RightInverse g p) ∧
      ((∃ f : Z →L[ℝ] Y, Function.RightInverse f Q) →
        ∃ g : W →L[ℝ] pullback Q T, Function.RightInverse g p) := by
  sorry

end OMA.S_arxiv_2406_03982
