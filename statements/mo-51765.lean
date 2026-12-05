import Mathlib

/-!
# Circular regular languages: a terminating DFA decision procedure

Source: https://mathoverflow.net/questions/51765
Credit: @jaredwilder

READING CHOICES:
- Words are finite lists over a finite alphabet α, with finite DFA states σ.
- A word w is repeated k times by concatenation; k ranges over positive integers.
- Circularity means each accepted word has all positive powers accepted.
- The reverse direction of the source's biconditional is automatic (k=1).
- The DFA input must give decidable acceptance at each state, as in a concrete DFA.
- This theorem provides an executable Bool test, not just classical decidability.
- The test enumerates bounded transformations of all states and bounded positive
  exponents; the proof verifies that those bounds cover every word and power.
- No assumption that the empty word belongs to the language is made.
-/

namespace OMA.S_mo_51765

universe u v
variable {α : Type u} {σ : Type v}

def repeatWord (w : List α) (k : ℕ) : List α :=
  (List.replicate k w).flatten


def Circular (M : DFA α σ) : Prop :=
  ∀ w : List α, M.eval w ∈ M.accept →
    ∀ k : ℕ, 0 < k → M.eval (repeatWord w k) ∈ M.accept

def SmallCheck [Fintype α] [Fintype σ] [DecidableEq α]
  [DecidableEq σ] (M : DFA α σ) : Prop :=
  ∀ n : Fin (Fintype.card (σ → σ)),
    ∀ w : List.Vector α n.val,
      M.eval w.1 ∈ M.accept →
        ∀ k : Fin (Fintype.card σ),
          M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept


def smallCheckDecidable [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (M : DFA α σ)
    [DecidablePred M.accept] : Decidable (SmallCheck M) := by
  unfold SmallCheck
  have h0 (n : Fin (Fintype.card (σ → σ)))
      (w : List.Vector α n.val) (k : Fin (Fintype.card σ)) :
      Decidable (M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept) :=
        (inferInstance : DecidablePred M.accept) _
  have h1 (n : Fin (Fintype.card (σ → σ)))
      (w : List.Vector α n.val) :
      Decidable (∀ k : Fin (Fintype.card σ),
        M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept) := by
    letI (k : Fin (Fintype.card σ)) :
       Decidable (M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept) := h0 n w k
    exact Fintype.decidableForallFintype
  have h2 (n : Fin (Fintype.card (σ → σ))) :
      Decidable (∀ w : List.Vector α n.val,
        M.eval w.1 ∈ M.accept →
        ∀ k : Fin (Fintype.card σ),
          M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept) := by
    letI (w : List.Vector α n.val) :
      Decidable (M.eval w.1 ∈ M.accept →
        ∀ k : Fin (Fintype.card σ),
          M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept) := by
      letI : Decidable (∀ k : Fin (Fintype.card σ),
          M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept) := h1 n w
      letI : Decidable (M.eval w.1 ∈ M.accept) :=
        (inferInstance : DecidablePred M.accept) _
      infer_instance
    exact Fintype.decidableForallFintype
  letI (n : Fin (Fintype.card (σ → σ))) :
      Decidable (∀ w : List.Vector α n.val,
        M.eval w.1 ∈ M.accept →
        ∀ k : Fin (Fintype.card σ),
          M.eval (repeatWord w.1 (k.val+1)) ∈ M.accept) := h2 n
  exact Fintype.decidableForallFintype


def circularDecision [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (M : DFA α σ)
    [DecidablePred M.accept] : Bool :=
  @decide (SmallCheck M) (smallCheckDecidable M)

theorem main :
    ∀ {α : Type u} {σ : Type v}
      [Fintype α] [Fintype σ] [DecidableEq α] [DecidableEq σ]
      (M : DFA α σ) [DecidablePred M.accept],
      circularDecision M = true ↔ Circular M := by
  sorry

end OMA.S_mo_51765
