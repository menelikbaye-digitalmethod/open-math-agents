import Mathlib

/-!
# Is this system incomplete?

Source: https://mathoverflow.net/questions/168244
Credit: @xor2k

The question (MathOverflow 168244) reads, in part:
  Let SBM be the normal modal logic system defined as T plus the following two axioms:
  SB: Box(Diamond p -> p) -> (p -> Box p)
  M: Box Diamond p -> Diamond Box p
  If I am not mistaken, the frames for SBM are the same as the frames for Triv (T plus
  p <-> Box p), namely the frames where every world sees precisely itself.
  [a proof sketch in three steps follows]
  At this point there are two possibilities, but I cannot prove either of them:
  a) p <-> Box p is a theorem of SBM, i.e. the system SBM is the same as Triv.
  b) p <-> Box p is not a theorem of SBM, in which case SBM is distinct from Triv and therefore
  incomplete.

What is stated: the claim of the asker that a Kripke frame validates SBM if and only if every
world sees precisely itself. The choice between a) and b) is not stated: it needs a syntax of
modal formulas, a Hilbert calculus for SBM and soundness for general frames. The answer on the
page (score 1) cites R. A. Benton (2002), Theorem 4.2 for the frame claim stated here and
Lemma 4.5 for b).

Conventions:
* A frame is a type `W` of worlds with an accessibility relation `R`; `R w v` means that `w`
  sees `v`.
* A frame validates a normal modal logic iff it validates its axioms (the axioms of K hold on
  every frame, and modus ponens, necessitation and substitution preserve frame validity), and a
  formula in the single variable `p` is valid on a frame iff it is true at every world for every
  set `P` of worlds taken as the truth set of `p`. So validity of T, SB and M is written out
  semantically, with Box meaning truth at all successors and Diamond truth at some successor:
  T is Box p -> p, SB and M as in the question.
-/

namespace OMA.S_mo_168244

universe u

/-- The frame validates T: Box p -> p. -/
def ValidT {W : Type u} (R : W → W → Prop) : Prop :=
  ∀ (P : Set W) (w : W), (∀ v, R w v → v ∈ P) → w ∈ P

/-- The frame validates SB: Box(Diamond p -> p) -> (p -> Box p). -/
def ValidSB {W : Type u} (R : W → W → Prop) : Prop :=
  ∀ (P : Set W) (w : W), (∀ v, R w v → (∃ u, R v u ∧ u ∈ P) → v ∈ P) →
    w ∈ P → ∀ v, R w v → v ∈ P

/-- The frame validates M: Box Diamond p -> Diamond Box p. -/
def ValidM {W : Type u} (R : W → W → Prop) : Prop :=
  ∀ (P : Set W) (w : W), (∀ v, R w v → ∃ u, R v u ∧ u ∈ P) →
    ∃ v, R w v ∧ ∀ u, R v u → u ∈ P

/-- The frames for SBM are exactly the frames in which every world sees precisely itself. -/
theorem main :
    ∀ (W : Type u) (R : W → W → Prop),
      (ValidT R ∧ ValidSB R ∧ ValidM R) ↔ ∀ w v : W, R w v ↔ v = w := by
  sorry

end OMA.S_mo_168244
