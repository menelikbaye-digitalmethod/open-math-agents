import Mathlib

/-!
# Composition of 3-braids to obtain braids with trivial closure

Source: https://mathoverflow.net/questions/438502
Credit: @pankajarm

What is stated: for the 3-braid b = s1 s2^{-1} s1 s2^{-1} s1 there is NO 3-braid c such that both c
and c b have trivial closure. Here `B3` is the braid group on three strands, presented by two
generators s1, s2 and the braid relation s1 s2 s1 = s2 s1 s2, and `TrivialClosure x` says that x is
conjugate to one of 1, s1, s1^{-1}, s1 s2, s1^{-1} s2^{-1}, s1 s2^{-1}.
Reading choices: the closure being a trivial knot or link is made precise exactly as the asker does,
through the classification of 3-braids with trivial closure (Birman and Menasco): such a braid is
conjugate to s1 s2, s1^{-1} s2^{-1}, s1 s2^{-1} (unknot), s1 or s1^{-1} (two-component unlink) or the
identity (three-component unlink). The asker's list omits s1^{-1}; it is included here, which only
makes the negative statement stronger (it implies the statement for the asker's shorter list). The
product c b is the group product; since c b and b c are conjugate the order does not matter.
Asks left out: none (the question is this yes/no question; the answer is no).
How it is settled: refuted in the proof file, using the exponent sum B3 -> Z and the representation
B3 -> SL(2, Z), s1 -> [1,1;0,1], s2 -> [1,0;-1,1], taking traces, and congruences mod 8, mod 3.
-/

namespace OMA.S_mo_438502

/-- The braid relation s1 s2 s1 = s2 s1 s2, as a relator in the free group on two generators. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹}

/-- The braid group on three strands. -/
abbrev B3 : Type := PresentedGroup rels

/-- The first standard generator. -/
def s1 : B3 := PresentedGroup.of 0

/-- The second standard generator. -/
def s2 : B3 := PresentedGroup.of 1

/-- The closure of the 3-braid `x` is a trivial knot or link: `x` is conjugate to one of the six
representatives of the Birman-Menasco classification. -/
def TrivialClosure (x : B3) : Prop :=
  ∃ g a : B3, (a = 1 ∨ a = s1 ∨ a = s1⁻¹ ∨ a = s1 * s2 ∨ a = s1⁻¹ * s2⁻¹ ∨ a = s1 * s2⁻¹) ∧
    x = g * a * g⁻¹

theorem main : ¬ ∃ c : B3, TrivialClosure c ∧
    TrivialClosure (c * (s1 * s2⁻¹ * s1 * s2⁻¹ * s1)) := by sorry

end OMA.S_mo_438502
