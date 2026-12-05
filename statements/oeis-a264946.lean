import Mathlib

/-!
# OEIS A264946: 3 X n arrays with n copies of each of 0, 1, 2, no equal horizontal neighbors

Source: https://oeis.org/A264946
Credit: Sudharsan Rajendiran

A264946(n) (offset 1) is the number of 3 X n arrays containing n copies of each of the values
`0..2`, with no equal horizontal neighbors and new values introduced sequentially from 0.
Manuel Kauers and Christoph Koutschan conjectured (Mar 2023) a linear recurrence of order 9 and
degree 13 with polynomial coefficients; based on it, Vaclav Kotesovec conjectured (Mar 2023)
`a(n) ~ 3^(7/2) * 2^(3n - 5) / (Pi * n)`. We state both, as a conjunction: the recurrence (copied
verbatim from the entry, with `x = n` and `b k = a(n + k)`) for every `n ≥ 1`, and the asymptotic
equivalence over `ℝ`.

Conventions: an array is `v : Fin 3 → Fin n → Fin 3` (row `i`, column `j`). Horizontal neighbors
are `v i j` and `v i (j + 1)`. New values are introduced sequentially in row-major reading order
(this matches the examples in the entry): every value `c` smaller than an entry `v i j` already
occurs at some earlier position in that order. The definition is also meaningful for `n = 0`, but
only `n ≥ 1` is used.
-/

namespace OMA.S_oeis_a264946

/-- Position `(k, l)` comes strictly before `(i, j)` in row-major reading order. -/
def Before {n : ℕ} (k : Fin 3) (l : Fin n) (i : Fin 3) (j : Fin n) : Prop :=
  k < i ∨ (k = i ∧ l < j)

/-- The defining property of the arrays counted by A264946. -/
def Good (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
  (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l) ∧
  (∀ (i : Fin 3) (j : Fin n) (c : Fin 3), c < v i j →
    ∃ (k : Fin 3) (l : Fin n), Before k l i j ∧ v k l = c)

/-- A264946(n): the number of 3 X n arrays containing n copies of each of `0..2` with no equal
horizontal neighbors and new values introduced sequentially from 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter (Good n)).card

/-- The left-hand side of the conjectured order-9 recurrence, with `x = n` and `b k = a(n + k)`. -/
def R (x : ℤ) (b : ℕ → ℤ) : ℤ :=
  (x + 7)*(x + 9)*(x + 11)*(x + 12)*(1125*x^9 + 71100*x^8 + 1849290*x^7 + 25782456*x^6 +
    208721101*x^5 + 972463852*x^4 + 2219593700*x^3 + 50298752*x^2 - 10311481536*x -
    14857032960)*b 9 - (x + 8)*(x + 11)*(1125*x^11 + 105975*x^10 + 4287165*x^9 + 97635351*x^8 +
    1380358747*x^7 + 12566316081*x^6 + 73253605103*x^5 + 255547606333*x^4 + 398433897060*x^3 -
    409020958588*x^2 - 2573789550288*x - 2893020641280)*b 8 - (x + 7)*(55125*x^12 +
    5043150*x^11 + 203593785*x^10 + 4783109874*x^9 + 72494563771*x^8 + 740695604282*x^7 +
    5151899227595*x^6 + 23797245731102*x^5 + 66502991649164*x^4 + 73821686951912*x^3 -
    148787634331808*x^2 - 594255830565888*x - 585045220193280)*b 7 + (-111375*x^13 -
    10629900*x^12 - 452242260*x^11 - 11349359364*x^10 - 187042020462*x^9 - 2127929201500*x^8 -
    17043729555112*x^7 - 95651673757276*x^6 - 362118971182795*x^5 - 819923758737640*x^4 -
    569404973885116*x^3 + 2298397321892016*x^2 + 6690359386550016*x + 5779315376271360)*b 6 +
    4*(68625*x^13 + 6350850*x^12 + 262268790*x^11 + 6397257006*x^10 + 102643250092*x^9 +
    1138907266426*x^8 + 8907524302014*x^7 + 48769985579898*x^6 + 178866084976275*x^5 +
    380439835948764*x^4 + 162302253918524*x^3 - 1409022793603840*x^2 - 3584273436805056*x -
    2901502849512960)*b 5 + 8*(113625*x^13 + 10109475*x^12 + 400010115*x^11 + 9340598391*x^10 +
    143726469497*x^9 + 1536021852345*x^8 + 11649644036681*x^7 + 62442624371309*x^6 +
    227373943553018*x^5 + 494618567601008*x^4 + 295071232164264*x^3 - 1523160592469296*x^2 -
    4224581839405248*x - 3597712690682880)*b 4 + 16*(10125*x^13 + 791775*x^12 + 27734085*x^11 +
    599490219*x^10 + 9285055875*x^9 + 110260636645*x^8 + 1005826848007*x^7 + 6794028883657*x^6
    + 32142152171668*x^5 + 97251455731576*x^4 + 145564079336272*x^3 - 68830984119216*x^2 -
    616978454170176*x - 699609347458560)*b 3 - 16*(102375*x^13 + 8429850*x^12 + 302519490*x^11
    + 6252315786*x^10 + 82728789292*x^9 + 735119632054*x^8 + 4454619907050*x^7 +
    18120079094814*x^6 + 45886145527965*x^5 + 51009713975544*x^4 - 78118093654492*x^3 -
    396941915101552*x^2 - 632960801821824*x - 397766739363840)*b 2 - 64*(x + 1)*(28125*x^11 +
    2145375*x^10 + 69983925*x^9 + 1286257695*x^8 + 14737434403*x^7 + 109491713225*x^6 +
    526473720215*x^5 + 1544097805013*x^4 + 2140227079172*x^3 - 1382380121116*x^2 -
    9705594256208*x - 11040556116480)*x*b 1 - 512*(x - 1)*(x + 1)*(1125*x^9 + 81225*x^8 +
    2458590*x^7 + 40812786*x^6 + 406374277*x^5 + 2472650097*x^4 + 8781110488*x^3 +
    15058677204*x^2 + 1549576672*x - 21689733120)*x^2*b 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → R n (fun k => (a (n + k) : ℤ)) = 0) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 : ℝ) ^ ((7 : ℝ) / 2) * (2 : ℝ) ^ (3 * (n : ℝ) - 5) / (Real.pi * n)) := by
  sorry

end OMA.S_oeis_a264946
