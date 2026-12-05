import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Basic

/-!
# A pre-Ramsey set that is not Ramsey

Source: https://mathoverflow.net/questions/475972 (A pre-Ramsey set that is not Ramsey, asked by
Clement Yung on 29 July 2024).

The question, quoted:

  Recall that given a $A \in [\N]^\omega$ and $a \in [A]^{<\omega}$, the Ellentuck neighbourhood is
  defined to be: $[a,A] := \{B \in [\N]^\omega : a \sqsubseteq B \subseteq A\}$ where
  $a \sqsubseteq B$ means that $a$ is an initial segment of $B$. A set $X \subseteq [\N]^\omega$ is
  (completely) Ramsey if for all $A \in [\N]^\omega$ and $a \in [A]^{<\omega}$, there exists some
  $B \in [a,A]$ such that $[a,B] \subseteq X$ or $[a,B] \subseteq X^c$.
  Fix some $A \in [\N]^\omega$ and $a \in [A]^{<\omega}$. We consider the following infinite game we
  call $G[a,A]$: Player I chooses some $N_0 \geq 0$. Player II responds with some $x_0 \in A$ such
  that $x_0 > \max(a)$ and $x_0 \geq N_0$. Player I chooses some $N_1 \geq 0$. Player II responds
  with some $x_1 \in A$ such that $x_1 > x_0$ and $x_1 \geq N_1$. Etc.
  Player I wins iff $a \cup \{x_0,x_1,\dots\} \in X$. Let's call a subset $X \subseteq [\N]^\omega$
  pre-Ramsey if for all $A \in [\N]^\omega$ and $a \in [A]^{<\omega}$, there exists some
  $B \in [a,A]$ such that the game $G[a,B]$ is determined. It's clear that every Ramsey set is
  pre-Ramsey. I would like to know if the converse is true. [...] Is it provable in $\mathsf{ZFC}$,
  or at least consistent with $\mathsf{ZFC}$, that there exists a pre-Ramsey set that is not Ramsey?

`main` states that there is a pre-Ramsey set that is not Ramsey (the first, stronger alternative of
the question: it is a theorem).

Reading choices.
* Infinite sets of natural numbers are `A : Set ℕ` with `A.Infinite`, finite sets are
  `a : Finset ℕ`, and a set `X ⊆ [ℕ]^ω` is an `X : Set (Set ℕ)` all of whose elements are infinite.
  Since the elements of `[a,B]` are infinite, the complement of `X` may be taken in `Set ℕ`.
* `a ⊑ B`: `a ⊆ B` and every element of `B` that is not in `a` is larger than all elements of `a`.
* The condition `x_0 > max(a)` is: `x_0` is larger than every element of `a` (no condition if `a` is
  empty). All requirements on the moves `x_n` of player II are stated for every `n`; since the `x_n`
  increase this is the same as in the source.
* A strategy of player I is a function that gives `N_n` from the list `[x_0, ..., x_(n-1)]` of the
  previous moves of player II; it is winning if player I wins every play in which II obeys the
  rules. A strategy of player II is a function that gives `x_n` from the list `[N_0, ..., N_n]` of
  the moves of player I; it is winning if, whatever player I plays, it obeys the rules and player I
  does not win. The game is determined if one of the players has a winning strategy.
-/

namespace OMA.S_mo_475972

/-- `a` is an initial segment of `B`. -/
def IsInitial (a : Finset ℕ) (B : Set ℕ) : Prop :=
  (a : Set ℕ) ⊆ B ∧ ∀ x ∈ B, x ∉ a → ∀ y ∈ a, y < x

/-- The Ellentuck neighbourhood `[a, A]`. -/
def nbhd (a : Finset ℕ) (A : Set ℕ) : Set (Set ℕ) :=
  {B | B.Infinite ∧ IsInitial a B ∧ B ⊆ A}

/-- `X` is (completely) Ramsey. -/
def Ramsey (X : Set (Set ℕ)) : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∀ a : Finset ℕ, (a : Set ℕ) ⊆ A →
    ∃ B ∈ nbhd a A, nbhd a B ⊆ X ∨ nbhd a B ⊆ Xᶜ

/-- The moves `x` of player II obey the rules of the game `G[a, A]` against the moves `N` of
player I. -/
def Legal (a : Finset ℕ) (A : Set ℕ) (N x : ℕ → ℕ) : Prop :=
  ∀ n, x n ∈ A ∧ (∀ y ∈ a, y < x n) ∧ (∀ k < n, x k < x n) ∧ N n ≤ x n

/-- The result `a ∪ {x_0, x_1, ...}` of a play. -/
def result (a : Finset ℕ) (x : ℕ → ℕ) : Set ℕ := (a : Set ℕ) ∪ Set.range x

/-- Player I has a winning strategy in the game `G[a, A]` for `X`. -/
def FirstWins (X : Set (Set ℕ)) (a : Finset ℕ) (A : Set ℕ) : Prop :=
  ∃ σ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
    Legal a A (fun n => σ ((List.range n).map x)) x → result a x ∈ X

/-- Player II has a winning strategy in the game `G[a, A]` for `X`. -/
def SecondWins (X : Set (Set ℕ)) (a : Finset ℕ) (A : Set ℕ) : Prop :=
  ∃ τ : List ℕ → ℕ, ∀ N : ℕ → ℕ,
    Legal a A N (fun n => τ ((List.range (n + 1)).map N)) ∧
      result a (fun n => τ ((List.range (n + 1)).map N)) ∉ X

/-- `X` is pre-Ramsey. -/
def PreRamsey (X : Set (Set ℕ)) : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∀ a : Finset ℕ, (a : Set ℕ) ⊆ A →
    ∃ B ∈ nbhd a A, FirstWins X a B ∨ SecondWins X a B

/-- There is a pre-Ramsey set that is not Ramsey. -/
theorem main : ∃ X : Set (Set ℕ), (∀ S ∈ X, S.Infinite) ∧ PreRamsey X ∧ ¬ Ramsey X := by
  sorry

end OMA.S_mo_475972
