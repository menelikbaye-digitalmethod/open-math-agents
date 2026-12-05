import Mathlib

/-!
# A326499: a(n) = A046693(n) - A309407(n). Excess E of a length n sparse ruler.

Source: https://oeis.org/A326499
Credit: @K0-3A

The entry (by Ed Pegg Jr, Sep 12 2019) records, in its COMMENT field:

  Luschny's conjecture: `1^3 24^1 5^1 4^5 3^2` with length 58 is the last non-Wichmann optimal
  ruler. If this is true, all terms are 0 or 1.

and links Peter Luschny's page "Are optimal rulers of Wichmann type?"
(http://www.luschny.de/math/rulers/optimalconjecture.html), which states the conjecture as:

  In the set of optimal rulers with `S` segments where `S > 12` there exists at least one ruler of
  Wichmann type, i. e. a ruler and integers `r > 0` and `s > 0` exist such that the difference
  representation of the ruler has the form `1^r, r+1, (2r+1)^r, (4r+3)^s, (2r+2)^(r+1), 1^r`.

Reading of the comment. The ruler `1^3 24 5 4^5 3^2` has 12 segments, and the optimal rulers with
12 segments (length 58) are the last ones of which none is of Wichmann type. Taken word for word
("no optimal ruler longer than 58 is non-Wichmann") the comment is false: Luschny lists the optimal
ruler `[0, 1, 2, 8, 15, 16, 26, 36, 46, 56, 59, 63, 65, 68]` (differences `1^2 6 7 1 10^4 3 4 2 3`,
13 segments) as "an optimal ruler that is not of Wichmann type"
(https://oeis.org/wiki/User:Peter_Luschny/PerfectRulers; the other optimal ruler of length 68 is
`W(2, 3)`), and his sharper form of the conjecture ("all optimal rulers with more than 13 segments
are either Wichmann rulers or the mirror images of Wichmann rulers") accordingly starts above 13
segments. We therefore state the conjecture as the linked page does, with its threshold `S > 12`,
which is the one matching length 58 (12 segments): for every `S > 12` some optimal ruler with `S`
segments is a Wichmann ruler. We also include what the comment asserts about the named ruler: it is
an optimal ruler and it is not of Wichmann type.

The consequence "all terms are 0 or 1" (that is, `0 ≤ A046693(n) - round(sqrt(3n + 9/4)) ≤ 1`) is
not part of the statement. The bound `E ≤ 1` is recorded in the entry as proved by Ed Pegg Jr
(Oct 16 2019); the conjecture would give the lower bound (Pegg: "If Luschny's conjecture is correct,
then the lowest possible excess is 0").

Conventions (Luschny's definitions on the PerfectRulers page).
* A ruler is a finite set `R ⊆ ℕ` of marks. It is a complete ruler of length `n` if
  `R ⊆ {0, ..., n}` and every distance `d ∈ {0, ..., n}` is the difference of two marks; this forces
  `0, n ∈ R`, so `n` is the difference between the last and the first mark (as in A046693 and in
  `statements/oeis-a308766.lean`). Its segments are the gaps between consecutive marks, so a ruler
  with `S` segments has `S + 1` marks.
* PERFECT: complete, and no complete ruler of the same length has fewer marks.
* OPTIMAL: perfect, and no perfect ruler with the same number of marks has a greater length.
* A ruler is written by its difference representation, the list of consecutive gaps from mark `0`
  (`ofGaps`); `a^k` is `a` repeated `k` times, so `1^3 24^1 5^1 4^5 3^2` is the ruler
  `{0, 1, 2, 3, 27, 32, 36, 40, 44, 48, 52, 55, 58}` with 13 marks.
* Wichmann type: the difference representation is
  `W(r, s) = 1^r, r+1, (2r+1)^r, (4r+3)^s, (2r+2)^(r+1), 1^r` with `r > 0` and `s > 0`, as on the
  linked page. It has `4r + s + 2` segments and length `4r(r + s + 2) + 3(s + 1)`. (Luschny's wiki
  page allows `r, s ≥ 0`; this gives the same statement, since for `S > 12` segments `W(0, s)` and
  `W(r, 0)` are shorter than some `W(r', s')` with `r', s' > 0` and the same number of segments, so
  they are not optimal. No mirror image is needed in the existence statement: the mirror image of an
  optimal ruler is optimal.)
-/

namespace OMA.S_oeis_a326499

/-- `R` is a complete ruler of length `n`: every mark lies in `{0, ..., n}` and every distance
`d ∈ {0, ..., n}` is the difference `i - j` of two marks `i, j ∈ R`. -/
def IsCompleteRuler (n : ℕ) (R : Finset ℕ) : Prop :=
  R ⊆ Finset.range (n + 1) ∧ ∀ d ≤ n, ∃ i ∈ R, ∃ j ∈ R, i = j + d

/-- Luschny's PERFECT ruler of length `n`: complete, and no complete ruler of length `n` has fewer
marks. -/
def IsPerfectRuler (n : ℕ) (R : Finset ℕ) : Prop :=
  IsCompleteRuler n R ∧ ∀ T : Finset ℕ, IsCompleteRuler n T → R.card ≤ T.card

/-- Luschny's OPTIMAL ruler of length `n`: perfect, and no perfect ruler with the same number of
marks has a greater length. -/
def IsOptimalRuler (n : ℕ) (R : Finset ℕ) : Prop :=
  IsPerfectRuler n R ∧
    ∀ m : ℕ, ∀ T : Finset ℕ, IsPerfectRuler m T → T.card = R.card → m ≤ n

/-- The ruler with difference representation `g`: the marks `0, g₁, g₁ + g₂, ...`. -/
def ofGaps (g : List ℕ) : Finset ℕ :=
  (g.scanl (· + ·) 0).toFinset

/-- Wichmann's difference representation
`W(r, s) = 1^r, r+1, (2r+1)^r, (4r+3)^s, (2r+2)^(r+1), 1^r`. -/
def wichmannGaps (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++ [r + 1] ++ List.replicate r (2 * r + 1) ++ List.replicate s (4 * r + 3) ++
    List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1

/-- `R` is of Wichmann type: its difference representation is `W(r, s)` for some `r > 0`,
`s > 0`. -/
def IsWichmannType (R : Finset ℕ) : Prop :=
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ R = ofGaps (wichmannGaps r s)

/-- The ruler `1^3 24^1 5^1 4^5 3^2` of length 58 named in the conjecture. -/
def ruler58 : Finset ℕ :=
  ofGaps (List.replicate 3 1 ++ [24] ++ [5] ++ List.replicate 5 4 ++ List.replicate 2 3)

/-- Luschny's conjecture, as recorded in OEIS A326499 ("`1^3 24^1 5^1 4^5 3^2` with length 58 is the
last non-Wichmann optimal ruler") and stated on the linked page: the ruler `1^3 24 5 4^5 3^2` is an
optimal ruler of length 58 that is not of Wichmann type, and for every `S > 12` there is an optimal
ruler with `S` segments (`S + 1` marks) that is of Wichmann type. -/
theorem main :
    (IsOptimalRuler 58 ruler58 ∧ ¬ IsWichmannType ruler58) ∧
      ∀ S : ℕ, 12 < S →
        ∃ n : ℕ, ∃ R : Finset ℕ, IsOptimalRuler n R ∧ R.card = S + 1 ∧ IsWichmannType R := by
  sorry

end OMA.S_oeis_a326499
