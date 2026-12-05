import Mathlib

/-!
# Does optimal play in the mod-5 finger game terminate?

Source: https://mathoverflow.net/questions/514521

Two players each have two hands with values in ℤ/5ℤ, all starting at 1, and player 1 moves first. A
move either adds a living own hand to a living opponent hand mod 5, or replaces the own pair by a
different pair with the same sum mod 5. A player who made the second kind of move may not make it
again on their next turn. A player whose hands are both 0 loses. `main` says that under optimal play
the game ends, so one player can force a win; its negation says optimal play cycles forever.
-/

namespace OMA.S_mo_514521

abbrev Hands := ZMod 5 × ZMod 5

structure Pos where
  mover : Hands
  other : Hands
  moverUsedSpecial : Bool
  otherUsedSpecial : Bool

def hand (h : Hands) (i : Fin 2) : ZMod 5 := if i = 0 then h.1 else h.2

def hit (h : Hands) (j : Fin 2) (x : ZMod 5) : Hands :=
  if j = 0 then (h.1 + x, h.2) else (h.1, h.2 + x)

def Pos.over (p : Pos) : Prop := p.mover = (0, 0) ∨ p.other = (0, 0)

inductive Move : Pos → Pos → Prop
  | attack (p : Pos) (i j : Fin 2) : ¬ p.over → hand p.mover i ≠ 0 → hand p.other j ≠ 0 →
      Move p ⟨hit p.other j (hand p.mover i), p.mover, p.otherUsedSpecial, false⟩
  | special (p : Pos) (c d : ZMod 5) : ¬ p.over → p.moverUsedSpecial = false →
      c + d = p.mover.1 + p.mover.2 → ({c, d} : Set (ZMod 5)) ≠ {p.mover.1, p.mover.2} →
      Move p ⟨p.other, (c, d), p.otherUsedSpecial, true⟩

inductive Forced : Bool → Pos → Prop
  | otherLost (p : Pos) : p.other = (0, 0) → p.mover ≠ (0, 0) → Forced true p
  | moverLost (p : Pos) : p.mover = (0, 0) → Forced false p
  | move (p q : Pos) : Move p q → Forced false q → Forced true p
  | allMoves (p : Pos) : ¬ p.over → (∀ q, Move p q → Forced true q) → Forced false p

def start : Pos := ⟨(1, 1), (1, 1), false, false⟩

theorem main : Forced true start ∨ Forced false start := by
  sorry

end OMA.S_mo_514521
