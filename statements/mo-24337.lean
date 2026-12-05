import Mathlib

/-!
# Recovering the missing coordinates of the two algebraic unit vectors

Source: https://mathoverflow.net/questions/24337
Contributor: @thomasharvey94

This uses the exact printed inputs and PARI's one-based increasing real-root
ordering. The data have two real solutions because changing the sign of the
third coordinate preserves the unit and dot-product constraints. The root
ordering and both input-vector identities are part of the result.
-/

namespace OMA.S_mo_24337
open Polynomial Set
noncomputable section

def coordX : Polynomial ℚ :=
  98*X^12 - 2814*X^10 - 9555*X^9 + 25335*X^8 + 133140*X^7 + 146288*X^6 - 278778*X^5 + 3780*X^4 + 64836*X^3 - 6090*X^2 - 2571*X + 59

def coordY : Polynomial ℚ :=
  9604*X^24 + 436296*X^22 + 7451136*X^20 + 104590437*X^18 + 1010241768*X^16 + 2770851456*X^14 + 38854511616*X^12 - 268919935488*X^10 + 614263209984*X^8 - 702584930304*X^6 + 438328295424*X^4 - 142973337600*X^2 + 19138609152

def dotPoly : Polynomial ℚ :=
  14*X^9 + 42*X^8 + 804*X^7 + 935*X^6 + 9318*X^5 - 6627*X^4 - 13488*X^3 + 8217*X^2 + 4536*X - 2727

def prodPoly : Polynomial ℚ :=
  941192*X^18 + 27025656*X^17 + 137462052*X^16 - 6953962106*X^15 - 84970588458*X^14 + 117612302514*X^13 + 8850508638259*X^12 + 7009827208866*X^11 - 62417542754208*X^10 - 174929280314834*X^9 - 5794674063903*X^8 + 222618099273210*X^7 + 228018482057086*X^6 + 48834186405150*X^5 - 686321579547*X^4 - 399708345506*X^3 - 118507164*X^2 + 57123210*X + 205379

/-- One-based ordinal position among the distinct real roots. -/
def rootNumber (p : Polynomial ℚ) (j : ℕ) (x : ℝ) : Prop :=
  aeval x p=0 ∧ ∃ s:Finset ℝ,s.card+1=j ∧
    ∀ y:ℝ,y∈s ↔ aeval y p=0 ∧ y<x

def source (a u b d q : ℝ) : Prop :=
  rootNumber coordX 2 a ∧ rootNumber coordY 11 u ∧ rootNumber coordX 5 b ∧
  rootNumber dotPoly 3 d ∧ rootNumber prodPoly 2 q

def fits (a u b d:ℝ) (B:Fin 3→ℝ) : Prop :=
  B 0=b ∧ dotProduct ![a,u,0] B=d ∧ dotProduct B B=1

theorem main :
    (∃ a u b d q:ℝ,source a u b d q) ∧
    ∀ a u b d q:ℝ,source a u b d q →
      let y := (d-q)/u
      let z := Real.sqrt (1-b^2-y^2)
      a^2+u^2=1 ∧ a*b=q ∧
      y∈Ioo 0.77836676676 0.77836676678 ∧ z∈Ioo 0.17169022025 0.17169022038 ∧
      IsAlgebraic ℚ y ∧ IsAlgebraic ℚ z ∧
      {B:Fin 3→ℝ | fits a u b d B}.ncard=2 ∧
      ∀ B:Fin 3→ℝ, fits a u b d B ↔ B=![b,y,z] ∨ B=![b,y,-z] := by
  sorry

end
end OMA.S_mo_24337
