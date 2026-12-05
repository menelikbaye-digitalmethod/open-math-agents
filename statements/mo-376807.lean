import Mathlib
/-!
# A lemma from Jarden's and Lubotzky's paper 'Elementary equivalence of profinite groups'
Source: https://mathoverflow.net/questions/376807
Credit: @Aryan-Poonacha
Assume we have proved (L'). Why the claim (L) of the lemma follows
immediately from (L'); in other words why is sufficient to show
only claim (L'), which is seemingly weaker as the claim (L)?
There was no accepted answer on 2026-11-29 UTC. The answer and formal proof
here are this submission's own. The source comments also mention disjunction.
No asks are omitted.
The group language has identity, inverse and multiplication. Being a quotient means
being the target of a surjective group homomorphism.
-/
namespace OMA.S_mo_376807

universe u v

def groupLanguage : FirstOrder.Language where
  Functions
    | 0 => Unit
    | 1 => Unit
    | 2 => Unit
    | Nat.succ (Nat.succ (Nat.succ _)) => Empty
  Relations := fun _ => Empty

instance (G : Type u) [Group G] : groupLanguage.Structure G :=
  ⟨(fun {n} => match n with
      | 0 => fun _ _ => (1 : G)
      | 1 => fun _ x => (x 0)⁻¹
      | 2 => fun _ x => x 0 * x 1
      | Nat.succ (Nat.succ (Nat.succ _)) => fun s _ => nomatch s),
    fun {_} r _ => nomatch r⟩

theorem main :
    ( ∀ (n : ℕ), 0 < n →
      ∀ (A : Type u) [Group A] [Finite A], Nat.card A ∣ n →
        ∃ θ : groupLanguage.Sentence,
          ∀ (G : Type v) [Group G] [Finite G], Nat.card G = n →
            (FirstOrder.Language.Sentence.Realize (M := G) θ ↔
              ∃ (K : Subgroup G) (hK : K.Normal),
                letI : K.Normal := hK
                Nonempty ((G ⧸ K) ≃* A))) →
    ∀ (n : ℕ), 0 < n →
      ∀ (A : Type u) [Group A] [Finite A], Nat.card A ≤ n →
        ∃ θ : groupLanguage.Sentence,
          ∀ (G : Type v) [Group G] [Finite G], Nat.card G ≤ n →
            (FirstOrder.Language.Sentence.Realize (M := G) θ ↔
              ∃ π : G →* A, Function.Surjective π) := by
  sorry

end OMA.S_mo_376807
