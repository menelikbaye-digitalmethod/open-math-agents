import Mathlib

/-!
# Properties of classical automata preserved in Büchi automata

Source: https://mathoverflow.net/questions/122546
Credit: @yhay81

The question regards two nondeterministic finite automata `A` and `B` also as Büchi automata. It
states that containment is not preserved: one can construct an example with `L(A) ⊆ L(B)` when
`A` and `B` are read as automata on finite words, but `L_ω(A) ⊈ L_ω(B)` when they are read as
Büchi automata. It then asks which interesting properties are preserved in either direction.

Stated here: that claim, as the existence of finite automata `A` and `B` over a common finite
alphabet with these properties. The automata are Mathlib's `NFA`, with finitely many states. A
Büchi automaton accepts an infinite word `w : ℕ → α` if it has a run on `w`, starting in a start
state, that visits an accepting state infinitely often.

Not stated here: the open-ended question of which properties are preserved.
-/

namespace OMA.S_mo_122546

/-- Büchi acceptance of an infinite word `w`: some run `r` starts in a start state, follows the
transitions along `w`, and is in an accepting state for infinitely many times `n`. -/
def BuchiAccepts {α σ : Type} (M : NFA α σ) (w : ℕ → α) : Prop :=
  ∃ r : ℕ → σ, r 0 ∈ M.start ∧ (∀ n, r (n + 1) ∈ M.step (r n) (w n)) ∧
    ∀ N, ∃ n, N ≤ n ∧ r n ∈ M.accept

/-- There are finite automata `A` and `B` over a finite alphabet with `L(A) ⊆ L(B)` on finite
words, but with an infinite word that `A` accepts as a Büchi automaton and `B` does not. -/
theorem main :
    ∃ (α σ τ : Type), Finite α ∧ Finite σ ∧ Finite τ ∧
      ∃ (A : NFA α σ) (B : NFA α τ),
        (∀ x, x ∈ A.accepts → x ∈ B.accepts) ∧ ¬ ∀ w : ℕ → α, BuchiAccepts A w → BuchiAccepts B w := by
  sorry

end OMA.S_mo_122546
