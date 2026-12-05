import Mathlib

/-!
# A question concerning model theory of groups

Source: https://mathoverflow.net/questions/234529
Credit: @Aryan-Poonacha

Given a finite group $Q$, is there a sentence $\varphi$ in the group
language so that for any group $G$, $G\models \varphi$ if and only if
there is a surjective homomorphism from $G$ to $Q$?
No in general. I read the question and full comment thread on
2026-11-29 UTC. There were no answers. On 2016-03-26 Joel David
Hamkins suggested testing ultrapowers and YCor suggested an
unbounded-width obstruction for a quotient of order two. The
construction for a quotient of order three is this submission's own.
The language has identity, inverse and multiplication. Question 2
on profinite completions and the subsequent question on existential
equivalence are omitted.
-/

namespace OMA.S_mo_234529

universe u v

inductive GroupOp : ℕ → Type
  | one : GroupOp 0
  | inv : GroupOp 1
  | mul : GroupOp 2

def groupLanguage : FirstOrder.Language where
  Functions := GroupOp
  Relations := fun _ => Empty

def interpret (G : Type*) [Group G] : groupLanguage.Structure G where
  funMap := fun {_} f x => by
    cases f with
    | one => exact 1
    | inv => exact (x 0)⁻¹
    | mul => exact x 0 * x 1
  RelMap := fun {_} r => nomatch r

theorem main :
    ¬ (∀ (Q : Type u) [Group Q] [Finite Q], ∃ φ : groupLanguage.Sentence,
      ∀ (G : Type v) [Group G],
        letI : groupLanguage.Structure G := interpret G
        FirstOrder.Language.BoundedFormula.Realize φ (isEmptyElim : Empty → G)
          (Fin.elim0 : Fin 0 → G) ↔ ∃ f : G →* Q, Function.Surjective f) := by
  sorry

end OMA.S_mo_234529
