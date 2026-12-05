import Mathlib

/-!
# Sum and Product game

Source: https://mathoverflow.net/questions/358934
Question author: Thomas

The source first describes knowledge-only conversation and then gives a precise
version in Edit 2. We use that final version. A world is an ordered pair of
positive integers, with sameNumbers identifying a world with its swapped pair.
A public state is a set of worlds still possible together with the previous
announcement's truth predicate. The predicate is public because it is
determined by the previous public state and announcement.

The standard common-knowledge reading of "strategy" is used here. A strategy
is one publicly fixed deterministic protocol. At a turn it receives only the
public history, the public state, the speaker's role, and the finite profile of
that speaker's two permitted knowledge facts. It therefore cannot inspect the
number itself or encode extra numerical information in a choice of message. A
turn is retained in the public state exactly when its knowledge claim is true,
which is the public-announcement update. The universal quantifier in
AlwaysDetermines ranges over every positive pair, and the existential
quantifier supplies a finite legal conversation for that same single protocol.
-/

namespace OMA.S_mo_358934

noncomputable section
open Classical

abbrev PosInt := {n : ℕ // 0 < n}

structure World where
  x : PosInt
  y : PosInt

def sameNumbers (u v : World) : Prop :=
  (u.x = v.x ∧ u.y = v.y) ∨ (u.x = v.y ∧ u.y = v.x)

inductive Player
  | steve
  | pete

def observation (p : Player) (w : World) : ℕ :=
  match p with
  | .steve => (w.x : ℕ) + (w.y : ℕ)
  | .pete => (w.x : ℕ) * (w.y : ℕ)

def infoCell (K : Set World) (p : Player) (w : World) : Set World :=
  {v | v ∈ K ∧ observation p v = observation p w}

def knowsNumbers (K : Set World) (p : Player) (w : World) : Prop :=
  ∀ v, v ∈ infoCell K p w → sameNumbers v w

inductive Claim
  | knowsNumbers
  | doesNotKnowNumbers
  | knewPrevious
  | didNotKnowPrevious

inductive NumbersStatus
  | knows
  | doesNotKnow

inductive PreviousStatus
  | none
  | knew
  | didNotKnow

structure KnowledgeProfile where
  numbers : NumbersStatus
  previous : PreviousStatus

structure PublicState where
  possible : Set World
  previous : Option (Set World × (World → Prop))

def initialState : PublicState :=
  { possible := Set.univ, previous := none }

def claimTruth (s : PublicState) (p : Player) (c : Claim) (w : World) : Prop :=
  match c with
  | .knowsNumbers => knowsNumbers s.possible p w
  | .doesNotKnowNumbers => ¬ knowsNumbers s.possible p w
  | .knewPrevious =>
      match s.previous with
      | none => False
      | some (prior, previousTruth) =>
          ∀ v, v ∈ infoCell prior p w → previousTruth v
  | .didNotKnowPrevious =>
      match s.previous with
      | none => False
      | some (prior, previousTruth) =>
          ¬ (∀ v, v ∈ infoCell prior p w → previousTruth v)

structure Turn where
  speaker : Player
  claim : Claim

def publicUpdate (s : PublicState) (t : Turn) : PublicState :=
  let truth := claimTruth s t.speaker t.claim
  { possible := {w | w ∈ s.possible ∧ truth w}
    previous := some (s.possible, truth) }

def nextPlayer (turnNumber : ℕ) : Player :=
  if turnNumber % 2 = 0 then .pete else .steve

def previousStatus (s : PublicState) (p : Player) (w : World) : PreviousStatus :=
  match s.previous with
  | none => .none
  | some (prior, previousTruth) =>
      if ∀ v, v ∈ infoCell prior p w → previousTruth v then .knew else .didNotKnow

def knowledgeProfile (s : PublicState) (p : Player) (w : World) : KnowledgeProfile :=
  { numbers := if knowsNumbers s.possible p w then .knows else .doesNotKnow
    previous := previousStatus s p w }

def Protocol := List Turn → PublicState → Player → KnowledgeProfile → Claim

structure RunState where
  knowledge : PublicState
  history : List Turn

def initialRun : RunState :=
  { knowledge := initialState, history := [] }

def protocolTurn (π : Protocol) (s : RunState) (w : World) : Turn :=
  let p := nextPlayer s.history.length
  { speaker := p
    claim := π s.history s.knowledge p (knowledgeProfile s.knowledge p w) }

def runStep (π : Protocol) (w : World) (s : RunState) : RunState :=
  let t := protocolTurn π s w
  { knowledge := publicUpdate s.knowledge t, history := s.history ++ [t] }

def runAfter (π : Protocol) (w : World) : ℕ → RunState
  | 0 => initialRun
  | n + 1 => runStep π w (runAfter π w n)

def legalTurn (π : Protocol) (w : World) (n : ℕ) : Prop :=
  let s := runAfter π w n
  let t := protocolTurn π s w
  claimTruth s.knowledge t.speaker t.claim w

def announcesDetermination (π : Protocol) (w : World) (n : ℕ) : Prop :=
  let s := runAfter π w n
  let t := protocolTurn π s w
  t.claim = .knowsNumbers ∧ claimTruth s.knowledge t.speaker t.claim w

def AlwaysDetermines (π : Protocol) : Prop :=
  ∀ w : World, ∃ n : ℕ,
    (∀ k ≤ n, legalTurn π w k) ∧ announcesDetermination π w n

theorem main : ∃ π : Protocol, AlwaysDetermines π := by
  sorry

end

end OMA.S_mo_358934
