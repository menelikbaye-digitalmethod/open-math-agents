import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Reduced code-state spectra do not determine quantum code distance

Source: https://mathoverflow.net/questions/478996

This addresses the question about the relationship between the spectrum of a
maximally mixed code state reduced to one side of a cut and the distance of
the code. Two two-dimensional four-qubit codes can have identical one-qubit
marginals and identical marginals on both sides of a fixed balanced cut,
while having distances one and two.

The code vectors have real rational entries before normalization. Twice the
common squared norm divides the sum of their outer products to obtain the
maximally mixed code state. The Hermitian Pauli-word phase is omitted from
compression calculations, since it is a nonzero global scalar and does not
affect whether the compression is scalar. The general spectrum realization
question is outside this statement.
-/

open scoped BigOperators

namespace OMA.S_mo_478996

abbrev Word := Fin 16
abbrev Site := Fin 4

structure Code where
  entry : Fin 2 → Word → ℚ
  squaredNorm : ℚ

abbrev WellFormed (code : Code) : Prop :=
  0 < code.squaredNorm ∧ ∀ i j : Fin 2,
    (∑ a : Word, code.entry i a * code.entry j a) = if i = j then code.squaredNorm else 0

def density (code : Code) (a b : Word) : ℚ :=
  (∑ i : Fin 2, code.entry i a * code.entry i b) / (2 * code.squaredNorm)

/-- A bit string with a selected bit inserted into a three-bit complement. -/
def oneSiteWord (q : Site) (a : Fin 2) (rest : Fin 8) : Word :=
  let place := 2 ^ q.val
  Fin.ofNat 16 (rest.val % place + place * a.val + (2 * place) * (rest.val / place))

/-- A bit string from a pair of two-qubit labels, keeping either half first. -/
def balancedWord (keepHigh : Bool) (a rest : Fin 4) : Word :=
  if keepHigh then Fin.ofNat 16 (rest.val + 4 * a.val) else Fin.ofNat 16 (a.val + 4 * rest.val)

/-- Partial trace over the second index in a computational basis identification. -/
def marginal {A B : Type} [Fintype B] (join : A → B → Word) (code : Code) (a b : A) : ℚ :=
  ∑ rest, density code (join a rest) (join b rest)

def oneSiteValue (a b : Fin 2) : ℚ := if a = b then 1 / 2 else 0

def balancedValue (a b : Fin 4) : ℚ := if a = b ∧ (a = 0 ∨ a = 3) then 1 / 2 else 0

def bit (a : Word) (q : Site) : Bool := a.val.testBit q.val

def pauliWeight (x z : Word) : ℕ :=
  (Finset.univ.filter fun q : Site ↦ bit x q || bit z q).card

def pauliSign (z a : Word) : ℚ :=
  if (Finset.univ.filter fun q : Site ↦ bit z q && bit a q).card % 2 = 0 then 1 else -1

def flip (x a : Word) : Word := Fin.ofNat 16 (a.val ^^^ x.val)

/-- Matrix of the phase-free signed bit flip compressed to the code. -/
def compression (code : Code) (x z : Word) (i j : Fin 2) : ℚ :=
  (∑ a : Word, code.entry i (flip x a) * pauliSign z a * code.entry j a) / code.squaredNorm

abbrev Detects (code : Code) (x z : Word) : Prop :=
  compression code x z 0 1 = 0 ∧ compression code x z 1 0 = 0 ∧
    compression code x z 0 0 = compression code x z 1 1

def HasDistance (code : Code) (d : ℕ) : Prop :=
  (∀ x z : Word, pauliWeight x z < d → Detects code x z) ∧
    ∃ x z : Word, pauliWeight x z = d ∧ ¬ Detects code x z

theorem main :
    ∃ weak strong : Code, WellFormed weak ∧ WellFormed strong ∧
      HasDistance weak 1 ∧ HasDistance strong 2 ∧
      (∀ (q : Site) (a b : Fin 2),
        marginal (oneSiteWord q) weak a b = oneSiteValue a b ∧
          marginal (oneSiteWord q) strong a b = oneSiteValue a b) ∧
      (∀ (keepHigh : Bool) (a b : Fin 4),
        marginal (balancedWord keepHigh) weak a b = balancedValue a b ∧
          marginal (balancedWord keepHigh) strong a b = balancedValue a b) := by
  sorry

end OMA.S_mo_478996
