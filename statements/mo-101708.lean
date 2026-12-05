import Mathlib

/-!
# Wadge determinacy of related pairs of classes

Source: https://mathoverflow.net/questions/101708

For `A B ⊆ ω^ω` the Wadge game `(A, B)` is played as follows: player I plays `a 0`, then
player II plays `b 0`, then I plays `a 1`, then II plays `b 1`, and so on. Player I produces
`f = (a 0, a 1, ...)` and player II produces `g = (b 0, b 1, ...)`. Player II wins iff
`f ∈ A ↔ g ∈ B`; player I wins otherwise. The game is determined if one of the players has
a winning strategy. For classes `Γ Λ ⊆ P(ω^ω)`, `(Γ, Λ)` Wadge determinacy says that the game
`(A, B)` is determined for all `A ∈ Λ` and `B ∈ Γ` (this order of the two classes is the one
of the source). `¬Γ = {ω^ω - A : A ∈ Γ}`.

The question formalized is the main question of the post, for arbitrary classes, exactly as
asked: "does `(Γ, Λ)`-determinacy imply the determinacy of `(¬Γ, Λ)` or `(Λ, ¬Γ)`?"
It is stated as the affirmative claim, with the two alternatives joined by a disjunction
(so a refutation refutes each of the two alternatives separately as well). The later parts
of the post (which closure properties would be needed, the Borel case) are not precise single
claims, or were answered in the thread (Borel determinacy), and are not formalized.

Conventions.
* `ω^ω` is `ℕ → ℕ`; a class is a `Set (Set (ℕ → ℕ))`; no hypothesis on the classes.
* A strategy is a function `List ℕ → ℕ` of the opponent's moves made so far, listed in the
  order they were played. Player I moves first, so the `n`-th move of I (0-based) depends on
  the first `n` moves of II, and the `n`-th move of II depends on the first `n + 1` moves of I.
  (Letting a strategy also see the player's own earlier moves gives the same notion, as those
  are determined by the strategy and the opponent's moves.)
* A strategy is winning if it wins against every sequence of moves of the opponent.
-/

namespace OMA.S_mo_101708

/-- The sequence produced by player I following strategy `s` when player II plays `g`:
the `n`-th move of I is `s [g 0, ..., g (n - 1)]`. -/
def playI (s : List ℕ → ℕ) (g : ℕ → ℕ) : ℕ → ℕ :=
  fun n => s ((List.range n).map g)

/-- The sequence produced by player II following strategy `s` when player I plays `f`:
the `n`-th move of II is `s [f 0, ..., f n]`. -/
def playII (s : List ℕ → ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun n => s ((List.range (n + 1)).map f)

/-- Player I has a winning strategy in the Wadge game `(A, B)`: whatever `g` player II plays,
it is not the case that `f ∈ A ↔ g ∈ B`, where `f` is the play of I. -/
def IWins (A B : Set (ℕ → ℕ)) : Prop :=
  ∃ s : List ℕ → ℕ, ∀ g : ℕ → ℕ, ¬ (playI s g ∈ A ↔ g ∈ B)

/-- Player II has a winning strategy in the Wadge game `(A, B)`: whatever `f` player I plays,
`f ∈ A ↔ g ∈ B`, where `g` is the play of II. -/
def IIWins (A B : Set (ℕ → ℕ)) : Prop :=
  ∃ s : List ℕ → ℕ, ∀ f : ℕ → ℕ, (f ∈ A ↔ playII s f ∈ B)

/-- The Wadge game `(A, B)` is determined. -/
def Determined (A B : Set (ℕ → ℕ)) : Prop := IWins A B ∨ IIWins A B

/-- `(Γ, Λ)` Wadge determinacy: for all `A ∈ Λ` and `B ∈ Γ` the Wadge game `(A, B)` is
determined. -/
def WadgeDet (Γ Λ : Set (Set (ℕ → ℕ))) : Prop :=
  ∀ A ∈ Λ, ∀ B ∈ Γ, Determined A B

/-- The dual class `¬Γ = {ω^ω - A : A ∈ Γ}`. -/
def neg (Γ : Set (Set (ℕ → ℕ))) : Set (Set (ℕ → ℕ)) := {C | ∃ A ∈ Γ, C = Aᶜ}

theorem main : ∀ Γ Λ : Set (Set (ℕ → ℕ)),
    WadgeDet Γ Λ → WadgeDet (neg Γ) Λ ∨ WadgeDet Λ (neg Γ) := by sorry

end OMA.S_mo_101708
