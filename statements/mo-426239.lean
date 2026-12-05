import Mathlib

/-!
# Can conditioning on agreement destroy a Markov chain?

A uniform four-outcome space suffices. Conditional independence on a fiber is expressed by cross-multiplying the four event counts, so empty fibers impose no restriction.

Source: https://mathoverflow.net/questions/426239
Credit: @marcusbuffett
-/

namespace OMA.S_mo_426239

abbrev Sample := Fin 4
def countEvent (p : Sample → Bool) : ℕ := (List.finRange 4).countP p

def chain {D : Type} [BEq D] (a : Sample → Bool) (d : Sample → D)
    (b : Sample → Bool) : Prop :=
  ∀ x y : Bool, ∀ h : D,
    countEvent (fun w => a w == x && b w == y && d w == h) *
        countEvent (fun w => d w == h) =
      countEvent (fun w => a w == x && d w == h) *
        countEvent (fun w => b w == y && d w == h)

theorem main : ∃ a₁ b₁ a₂ b₂ a' b' d₂ d' : Sample → Bool,
    let t := fun w => (a₁ w, b₁ w) != (a₂ w, b₂ w)
    let d₁ := fun w => (if t w then d' w else d₂ w, t w)
    (∀ w, t w = true → (a₁ w, b₁ w) = (a' w, b' w)) ∧
      chain a₂ d₂ b₂ ∧ chain a' d' b' ∧ ¬ chain a₁ (fun w => (d₁ w, t w)) b₁ := by sorry

end OMA.S_mo_426239
