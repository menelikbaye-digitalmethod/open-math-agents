import OMAStatements.S_mo_315409

open OMA.S_mo_315409

/- The lists below materialize the two enumerations in slices of at most 32 rows.
Both enumeration identities are checked by reduction. -/

private def algebraData1 : List (List ℕ) :=
  [[2, 3, 4, 5, 6, 7, 8, 8], [3, 3, 4, 5, 6, 7, 8, 8], [2, 4, 4, 5, 6, 7, 8, 8],
   [3, 4, 4, 5, 6, 7, 8, 8], [4, 4, 4, 5, 6, 7, 8, 8], [2, 3, 5, 5, 6, 7, 8, 8],
   [3, 3, 5, 5, 6, 7, 8, 8], [2, 4, 5, 5, 6, 7, 8, 8], [3, 4, 5, 5, 6, 7, 8, 8],
   [4, 4, 5, 5, 6, 7, 8, 8], [2, 5, 5, 5, 6, 7, 8, 8], [3, 5, 5, 5, 6, 7, 8, 8],
   [4, 5, 5, 5, 6, 7, 8, 8], [5, 5, 5, 5, 6, 7, 8, 8], [2, 3, 4, 6, 6, 7, 8, 8],
   [3, 3, 4, 6, 6, 7, 8, 8], [2, 4, 4, 6, 6, 7, 8, 8], [3, 4, 4, 6, 6, 7, 8, 8],
   [4, 4, 4, 6, 6, 7, 8, 8], [2, 3, 5, 6, 6, 7, 8, 8], [3, 3, 5, 6, 6, 7, 8, 8],
   [2, 4, 5, 6, 6, 7, 8, 8], [3, 4, 5, 6, 6, 7, 8, 8], [4, 4, 5, 6, 6, 7, 8, 8],
   [2, 5, 5, 6, 6, 7, 8, 8], [3, 5, 5, 6, 6, 7, 8, 8], [4, 5, 5, 6, 6, 7, 8, 8],
   [5, 5, 5, 6, 6, 7, 8, 8], [2, 3, 6, 6, 6, 7, 8, 8], [3, 3, 6, 6, 6, 7, 8, 8],
   [2, 4, 6, 6, 6, 7, 8, 8], [3, 4, 6, 6, 6, 7, 8, 8]]

private def algebraData2 : List (List ℕ) :=
  [[4, 4, 6, 6, 6, 7, 8, 8], [2, 5, 6, 6, 6, 7, 8, 8], [3, 5, 6, 6, 6, 7, 8, 8],
   [4, 5, 6, 6, 6, 7, 8, 8], [5, 5, 6, 6, 6, 7, 8, 8], [2, 6, 6, 6, 6, 7, 8, 8],
   [3, 6, 6, 6, 6, 7, 8, 8], [4, 6, 6, 6, 6, 7, 8, 8], [5, 6, 6, 6, 6, 7, 8, 8],
   [6, 6, 6, 6, 6, 7, 8, 8], [2, 3, 4, 5, 7, 7, 8, 8], [3, 3, 4, 5, 7, 7, 8, 8],
   [2, 4, 4, 5, 7, 7, 8, 8], [3, 4, 4, 5, 7, 7, 8, 8], [4, 4, 4, 5, 7, 7, 8, 8],
   [2, 3, 5, 5, 7, 7, 8, 8], [3, 3, 5, 5, 7, 7, 8, 8], [2, 4, 5, 5, 7, 7, 8, 8],
   [3, 4, 5, 5, 7, 7, 8, 8], [4, 4, 5, 5, 7, 7, 8, 8], [2, 5, 5, 5, 7, 7, 8, 8],
   [3, 5, 5, 5, 7, 7, 8, 8], [4, 5, 5, 5, 7, 7, 8, 8], [5, 5, 5, 5, 7, 7, 8, 8],
   [2, 3, 4, 6, 7, 7, 8, 8], [3, 3, 4, 6, 7, 7, 8, 8], [2, 4, 4, 6, 7, 7, 8, 8],
   [3, 4, 4, 6, 7, 7, 8, 8], [4, 4, 4, 6, 7, 7, 8, 8], [2, 3, 5, 6, 7, 7, 8, 8],
   [3, 3, 5, 6, 7, 7, 8, 8], [2, 4, 5, 6, 7, 7, 8, 8]]

private def algebraData3 : List (List ℕ) :=
  [[3, 4, 5, 6, 7, 7, 8, 8], [4, 4, 5, 6, 7, 7, 8, 8], [2, 5, 5, 6, 7, 7, 8, 8],
   [3, 5, 5, 6, 7, 7, 8, 8], [4, 5, 5, 6, 7, 7, 8, 8], [5, 5, 5, 6, 7, 7, 8, 8],
   [2, 3, 6, 6, 7, 7, 8, 8], [3, 3, 6, 6, 7, 7, 8, 8], [2, 4, 6, 6, 7, 7, 8, 8],
   [3, 4, 6, 6, 7, 7, 8, 8], [4, 4, 6, 6, 7, 7, 8, 8], [2, 5, 6, 6, 7, 7, 8, 8],
   [3, 5, 6, 6, 7, 7, 8, 8], [4, 5, 6, 6, 7, 7, 8, 8], [5, 5, 6, 6, 7, 7, 8, 8],
   [2, 6, 6, 6, 7, 7, 8, 8], [3, 6, 6, 6, 7, 7, 8, 8], [4, 6, 6, 6, 7, 7, 8, 8],
   [5, 6, 6, 6, 7, 7, 8, 8], [6, 6, 6, 6, 7, 7, 8, 8], [2, 3, 4, 7, 7, 7, 8, 8],
   [3, 3, 4, 7, 7, 7, 8, 8], [2, 4, 4, 7, 7, 7, 8, 8], [3, 4, 4, 7, 7, 7, 8, 8],
   [4, 4, 4, 7, 7, 7, 8, 8], [2, 3, 5, 7, 7, 7, 8, 8], [3, 3, 5, 7, 7, 7, 8, 8],
   [2, 4, 5, 7, 7, 7, 8, 8], [3, 4, 5, 7, 7, 7, 8, 8], [4, 4, 5, 7, 7, 7, 8, 8],
   [2, 5, 5, 7, 7, 7, 8, 8], [3, 5, 5, 7, 7, 7, 8, 8]]

private def algebraData4 : List (List ℕ) :=
  [[4, 5, 5, 7, 7, 7, 8, 8], [5, 5, 5, 7, 7, 7, 8, 8], [2, 3, 6, 7, 7, 7, 8, 8],
   [3, 3, 6, 7, 7, 7, 8, 8], [2, 4, 6, 7, 7, 7, 8, 8], [3, 4, 6, 7, 7, 7, 8, 8],
   [4, 4, 6, 7, 7, 7, 8, 8], [2, 5, 6, 7, 7, 7, 8, 8], [3, 5, 6, 7, 7, 7, 8, 8],
   [4, 5, 6, 7, 7, 7, 8, 8], [5, 5, 6, 7, 7, 7, 8, 8], [2, 6, 6, 7, 7, 7, 8, 8],
   [3, 6, 6, 7, 7, 7, 8, 8], [4, 6, 6, 7, 7, 7, 8, 8], [5, 6, 6, 7, 7, 7, 8, 8],
   [6, 6, 6, 7, 7, 7, 8, 8], [2, 3, 7, 7, 7, 7, 8, 8], [3, 3, 7, 7, 7, 7, 8, 8],
   [2, 4, 7, 7, 7, 7, 8, 8], [3, 4, 7, 7, 7, 7, 8, 8], [4, 4, 7, 7, 7, 7, 8, 8],
   [2, 5, 7, 7, 7, 7, 8, 8], [3, 5, 7, 7, 7, 7, 8, 8], [4, 5, 7, 7, 7, 7, 8, 8],
   [5, 5, 7, 7, 7, 7, 8, 8], [2, 6, 7, 7, 7, 7, 8, 8], [3, 6, 7, 7, 7, 7, 8, 8],
   [4, 6, 7, 7, 7, 7, 8, 8], [5, 6, 7, 7, 7, 7, 8, 8], [6, 6, 7, 7, 7, 7, 8, 8],
   [2, 7, 7, 7, 7, 7, 8, 8], [3, 7, 7, 7, 7, 7, 8, 8]]

private def algebraData5 : List (List ℕ) :=
  [[4, 7, 7, 7, 7, 7, 8, 8], [5, 7, 7, 7, 7, 7, 8, 8], [6, 7, 7, 7, 7, 7, 8, 8],
   [7, 7, 7, 7, 7, 7, 8, 8], [2, 3, 4, 5, 6, 8, 8, 8], [3, 3, 4, 5, 6, 8, 8, 8],
   [2, 4, 4, 5, 6, 8, 8, 8], [3, 4, 4, 5, 6, 8, 8, 8], [4, 4, 4, 5, 6, 8, 8, 8],
   [2, 3, 5, 5, 6, 8, 8, 8], [3, 3, 5, 5, 6, 8, 8, 8], [2, 4, 5, 5, 6, 8, 8, 8],
   [3, 4, 5, 5, 6, 8, 8, 8], [4, 4, 5, 5, 6, 8, 8, 8], [2, 5, 5, 5, 6, 8, 8, 8],
   [3, 5, 5, 5, 6, 8, 8, 8], [4, 5, 5, 5, 6, 8, 8, 8], [5, 5, 5, 5, 6, 8, 8, 8],
   [2, 3, 4, 6, 6, 8, 8, 8], [3, 3, 4, 6, 6, 8, 8, 8], [2, 4, 4, 6, 6, 8, 8, 8],
   [3, 4, 4, 6, 6, 8, 8, 8], [4, 4, 4, 6, 6, 8, 8, 8], [2, 3, 5, 6, 6, 8, 8, 8],
   [3, 3, 5, 6, 6, 8, 8, 8], [2, 4, 5, 6, 6, 8, 8, 8], [3, 4, 5, 6, 6, 8, 8, 8],
   [4, 4, 5, 6, 6, 8, 8, 8], [2, 5, 5, 6, 6, 8, 8, 8], [3, 5, 5, 6, 6, 8, 8, 8],
   [4, 5, 5, 6, 6, 8, 8, 8], [5, 5, 5, 6, 6, 8, 8, 8]]

private def algebraData6 : List (List ℕ) :=
  [[2, 3, 6, 6, 6, 8, 8, 8], [3, 3, 6, 6, 6, 8, 8, 8], [2, 4, 6, 6, 6, 8, 8, 8],
   [3, 4, 6, 6, 6, 8, 8, 8], [4, 4, 6, 6, 6, 8, 8, 8], [2, 5, 6, 6, 6, 8, 8, 8],
   [3, 5, 6, 6, 6, 8, 8, 8], [4, 5, 6, 6, 6, 8, 8, 8], [5, 5, 6, 6, 6, 8, 8, 8],
   [2, 6, 6, 6, 6, 8, 8, 8], [3, 6, 6, 6, 6, 8, 8, 8], [4, 6, 6, 6, 6, 8, 8, 8],
   [5, 6, 6, 6, 6, 8, 8, 8], [6, 6, 6, 6, 6, 8, 8, 8], [2, 3, 4, 5, 7, 8, 8, 8],
   [3, 3, 4, 5, 7, 8, 8, 8], [2, 4, 4, 5, 7, 8, 8, 8], [3, 4, 4, 5, 7, 8, 8, 8],
   [4, 4, 4, 5, 7, 8, 8, 8], [2, 3, 5, 5, 7, 8, 8, 8], [3, 3, 5, 5, 7, 8, 8, 8],
   [2, 4, 5, 5, 7, 8, 8, 8], [3, 4, 5, 5, 7, 8, 8, 8], [4, 4, 5, 5, 7, 8, 8, 8],
   [2, 5, 5, 5, 7, 8, 8, 8], [3, 5, 5, 5, 7, 8, 8, 8], [4, 5, 5, 5, 7, 8, 8, 8],
   [5, 5, 5, 5, 7, 8, 8, 8], [2, 3, 4, 6, 7, 8, 8, 8], [3, 3, 4, 6, 7, 8, 8, 8],
   [2, 4, 4, 6, 7, 8, 8, 8], [3, 4, 4, 6, 7, 8, 8, 8]]

private def algebraData7 : List (List ℕ) :=
  [[4, 4, 4, 6, 7, 8, 8, 8], [2, 3, 5, 6, 7, 8, 8, 8], [3, 3, 5, 6, 7, 8, 8, 8],
   [2, 4, 5, 6, 7, 8, 8, 8], [3, 4, 5, 6, 7, 8, 8, 8], [4, 4, 5, 6, 7, 8, 8, 8],
   [2, 5, 5, 6, 7, 8, 8, 8], [3, 5, 5, 6, 7, 8, 8, 8], [4, 5, 5, 6, 7, 8, 8, 8],
   [5, 5, 5, 6, 7, 8, 8, 8], [2, 3, 6, 6, 7, 8, 8, 8], [3, 3, 6, 6, 7, 8, 8, 8],
   [2, 4, 6, 6, 7, 8, 8, 8], [3, 4, 6, 6, 7, 8, 8, 8], [4, 4, 6, 6, 7, 8, 8, 8],
   [2, 5, 6, 6, 7, 8, 8, 8], [3, 5, 6, 6, 7, 8, 8, 8], [4, 5, 6, 6, 7, 8, 8, 8],
   [5, 5, 6, 6, 7, 8, 8, 8], [2, 6, 6, 6, 7, 8, 8, 8], [3, 6, 6, 6, 7, 8, 8, 8],
   [4, 6, 6, 6, 7, 8, 8, 8], [5, 6, 6, 6, 7, 8, 8, 8], [6, 6, 6, 6, 7, 8, 8, 8],
   [2, 3, 4, 7, 7, 8, 8, 8], [3, 3, 4, 7, 7, 8, 8, 8], [2, 4, 4, 7, 7, 8, 8, 8],
   [3, 4, 4, 7, 7, 8, 8, 8], [4, 4, 4, 7, 7, 8, 8, 8], [2, 3, 5, 7, 7, 8, 8, 8],
   [3, 3, 5, 7, 7, 8, 8, 8], [2, 4, 5, 7, 7, 8, 8, 8]]

private def algebraData8 : List (List ℕ) :=
  [[3, 4, 5, 7, 7, 8, 8, 8], [4, 4, 5, 7, 7, 8, 8, 8], [2, 5, 5, 7, 7, 8, 8, 8],
   [3, 5, 5, 7, 7, 8, 8, 8], [4, 5, 5, 7, 7, 8, 8, 8], [5, 5, 5, 7, 7, 8, 8, 8],
   [2, 3, 6, 7, 7, 8, 8, 8], [3, 3, 6, 7, 7, 8, 8, 8], [2, 4, 6, 7, 7, 8, 8, 8],
   [3, 4, 6, 7, 7, 8, 8, 8], [4, 4, 6, 7, 7, 8, 8, 8], [2, 5, 6, 7, 7, 8, 8, 8],
   [3, 5, 6, 7, 7, 8, 8, 8], [4, 5, 6, 7, 7, 8, 8, 8], [5, 5, 6, 7, 7, 8, 8, 8],
   [2, 6, 6, 7, 7, 8, 8, 8], [3, 6, 6, 7, 7, 8, 8, 8], [4, 6, 6, 7, 7, 8, 8, 8],
   [5, 6, 6, 7, 7, 8, 8, 8], [6, 6, 6, 7, 7, 8, 8, 8], [2, 3, 7, 7, 7, 8, 8, 8],
   [3, 3, 7, 7, 7, 8, 8, 8], [2, 4, 7, 7, 7, 8, 8, 8], [3, 4, 7, 7, 7, 8, 8, 8],
   [4, 4, 7, 7, 7, 8, 8, 8], [2, 5, 7, 7, 7, 8, 8, 8], [3, 5, 7, 7, 7, 8, 8, 8],
   [4, 5, 7, 7, 7, 8, 8, 8], [5, 5, 7, 7, 7, 8, 8, 8], [2, 6, 7, 7, 7, 8, 8, 8],
   [3, 6, 7, 7, 7, 8, 8, 8], [4, 6, 7, 7, 7, 8, 8, 8]]

private def algebraData9 : List (List ℕ) :=
  [[5, 6, 7, 7, 7, 8, 8, 8], [6, 6, 7, 7, 7, 8, 8, 8], [2, 7, 7, 7, 7, 8, 8, 8],
   [3, 7, 7, 7, 7, 8, 8, 8], [4, 7, 7, 7, 7, 8, 8, 8], [5, 7, 7, 7, 7, 8, 8, 8],
   [6, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 8, 8, 8], [2, 3, 4, 5, 8, 8, 8, 8],
   [3, 3, 4, 5, 8, 8, 8, 8], [2, 4, 4, 5, 8, 8, 8, 8], [3, 4, 4, 5, 8, 8, 8, 8],
   [4, 4, 4, 5, 8, 8, 8, 8], [2, 3, 5, 5, 8, 8, 8, 8], [3, 3, 5, 5, 8, 8, 8, 8],
   [2, 4, 5, 5, 8, 8, 8, 8], [3, 4, 5, 5, 8, 8, 8, 8], [4, 4, 5, 5, 8, 8, 8, 8],
   [2, 5, 5, 5, 8, 8, 8, 8], [3, 5, 5, 5, 8, 8, 8, 8], [4, 5, 5, 5, 8, 8, 8, 8],
   [5, 5, 5, 5, 8, 8, 8, 8], [2, 3, 4, 6, 8, 8, 8, 8], [3, 3, 4, 6, 8, 8, 8, 8],
   [2, 4, 4, 6, 8, 8, 8, 8], [3, 4, 4, 6, 8, 8, 8, 8], [4, 4, 4, 6, 8, 8, 8, 8],
   [2, 3, 5, 6, 8, 8, 8, 8], [3, 3, 5, 6, 8, 8, 8, 8], [2, 4, 5, 6, 8, 8, 8, 8],
   [3, 4, 5, 6, 8, 8, 8, 8], [4, 4, 5, 6, 8, 8, 8, 8]]

private def algebraData10 : List (List ℕ) :=
  [[2, 5, 5, 6, 8, 8, 8, 8], [3, 5, 5, 6, 8, 8, 8, 8], [4, 5, 5, 6, 8, 8, 8, 8],
   [5, 5, 5, 6, 8, 8, 8, 8], [2, 3, 6, 6, 8, 8, 8, 8], [3, 3, 6, 6, 8, 8, 8, 8],
   [2, 4, 6, 6, 8, 8, 8, 8], [3, 4, 6, 6, 8, 8, 8, 8], [4, 4, 6, 6, 8, 8, 8, 8],
   [2, 5, 6, 6, 8, 8, 8, 8], [3, 5, 6, 6, 8, 8, 8, 8], [4, 5, 6, 6, 8, 8, 8, 8],
   [5, 5, 6, 6, 8, 8, 8, 8], [2, 6, 6, 6, 8, 8, 8, 8], [3, 6, 6, 6, 8, 8, 8, 8],
   [4, 6, 6, 6, 8, 8, 8, 8], [5, 6, 6, 6, 8, 8, 8, 8], [6, 6, 6, 6, 8, 8, 8, 8],
   [2, 3, 4, 7, 8, 8, 8, 8], [3, 3, 4, 7, 8, 8, 8, 8], [2, 4, 4, 7, 8, 8, 8, 8],
   [3, 4, 4, 7, 8, 8, 8, 8], [4, 4, 4, 7, 8, 8, 8, 8], [2, 3, 5, 7, 8, 8, 8, 8],
   [3, 3, 5, 7, 8, 8, 8, 8], [2, 4, 5, 7, 8, 8, 8, 8], [3, 4, 5, 7, 8, 8, 8, 8],
   [4, 4, 5, 7, 8, 8, 8, 8], [2, 5, 5, 7, 8, 8, 8, 8], [3, 5, 5, 7, 8, 8, 8, 8],
   [4, 5, 5, 7, 8, 8, 8, 8], [5, 5, 5, 7, 8, 8, 8, 8]]

private def algebraData11 : List (List ℕ) :=
  [[2, 3, 6, 7, 8, 8, 8, 8], [3, 3, 6, 7, 8, 8, 8, 8], [2, 4, 6, 7, 8, 8, 8, 8],
   [3, 4, 6, 7, 8, 8, 8, 8], [4, 4, 6, 7, 8, 8, 8, 8], [2, 5, 6, 7, 8, 8, 8, 8],
   [3, 5, 6, 7, 8, 8, 8, 8], [4, 5, 6, 7, 8, 8, 8, 8], [5, 5, 6, 7, 8, 8, 8, 8],
   [2, 6, 6, 7, 8, 8, 8, 8], [3, 6, 6, 7, 8, 8, 8, 8], [4, 6, 6, 7, 8, 8, 8, 8],
   [5, 6, 6, 7, 8, 8, 8, 8], [6, 6, 6, 7, 8, 8, 8, 8], [2, 3, 7, 7, 8, 8, 8, 8],
   [3, 3, 7, 7, 8, 8, 8, 8], [2, 4, 7, 7, 8, 8, 8, 8], [3, 4, 7, 7, 8, 8, 8, 8],
   [4, 4, 7, 7, 8, 8, 8, 8], [2, 5, 7, 7, 8, 8, 8, 8], [3, 5, 7, 7, 8, 8, 8, 8],
   [4, 5, 7, 7, 8, 8, 8, 8], [5, 5, 7, 7, 8, 8, 8, 8], [2, 6, 7, 7, 8, 8, 8, 8],
   [3, 6, 7, 7, 8, 8, 8, 8], [4, 6, 7, 7, 8, 8, 8, 8], [5, 6, 7, 7, 8, 8, 8, 8],
   [6, 6, 7, 7, 8, 8, 8, 8], [2, 7, 7, 7, 8, 8, 8, 8], [3, 7, 7, 7, 8, 8, 8, 8],
   [4, 7, 7, 7, 8, 8, 8, 8], [5, 7, 7, 7, 8, 8, 8, 8]]

private def algebraData12 : List (List ℕ) :=
  [[6, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 7, 8, 8, 8, 8], [2, 3, 4, 8, 8, 8, 8, 8],
   [3, 3, 4, 8, 8, 8, 8, 8], [2, 4, 4, 8, 8, 8, 8, 8], [3, 4, 4, 8, 8, 8, 8, 8],
   [4, 4, 4, 8, 8, 8, 8, 8], [2, 3, 5, 8, 8, 8, 8, 8], [3, 3, 5, 8, 8, 8, 8, 8],
   [2, 4, 5, 8, 8, 8, 8, 8], [3, 4, 5, 8, 8, 8, 8, 8], [4, 4, 5, 8, 8, 8, 8, 8],
   [2, 5, 5, 8, 8, 8, 8, 8], [3, 5, 5, 8, 8, 8, 8, 8], [4, 5, 5, 8, 8, 8, 8, 8],
   [5, 5, 5, 8, 8, 8, 8, 8], [2, 3, 6, 8, 8, 8, 8, 8], [3, 3, 6, 8, 8, 8, 8, 8],
   [2, 4, 6, 8, 8, 8, 8, 8], [3, 4, 6, 8, 8, 8, 8, 8], [4, 4, 6, 8, 8, 8, 8, 8],
   [2, 5, 6, 8, 8, 8, 8, 8], [3, 5, 6, 8, 8, 8, 8, 8], [4, 5, 6, 8, 8, 8, 8, 8],
   [5, 5, 6, 8, 8, 8, 8, 8], [2, 6, 6, 8, 8, 8, 8, 8], [3, 6, 6, 8, 8, 8, 8, 8],
   [4, 6, 6, 8, 8, 8, 8, 8], [5, 6, 6, 8, 8, 8, 8, 8], [6, 6, 6, 8, 8, 8, 8, 8],
   [2, 3, 7, 8, 8, 8, 8, 8], [3, 3, 7, 8, 8, 8, 8, 8]]

private def algebraData13 : List (List ℕ) :=
  [[2, 4, 7, 8, 8, 8, 8, 8], [3, 4, 7, 8, 8, 8, 8, 8], [4, 4, 7, 8, 8, 8, 8, 8],
   [2, 5, 7, 8, 8, 8, 8, 8], [3, 5, 7, 8, 8, 8, 8, 8], [4, 5, 7, 8, 8, 8, 8, 8],
   [5, 5, 7, 8, 8, 8, 8, 8], [2, 6, 7, 8, 8, 8, 8, 8], [3, 6, 7, 8, 8, 8, 8, 8],
   [4, 6, 7, 8, 8, 8, 8, 8], [5, 6, 7, 8, 8, 8, 8, 8], [6, 6, 7, 8, 8, 8, 8, 8],
   [2, 7, 7, 8, 8, 8, 8, 8], [3, 7, 7, 8, 8, 8, 8, 8], [4, 7, 7, 8, 8, 8, 8, 8],
   [5, 7, 7, 8, 8, 8, 8, 8], [6, 7, 7, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8],
   [2, 3, 8, 8, 8, 8, 8, 8], [3, 3, 8, 8, 8, 8, 8, 8], [2, 4, 8, 8, 8, 8, 8, 8],
   [3, 4, 8, 8, 8, 8, 8, 8], [4, 4, 8, 8, 8, 8, 8, 8], [2, 5, 8, 8, 8, 8, 8, 8],
   [3, 5, 8, 8, 8, 8, 8, 8], [4, 5, 8, 8, 8, 8, 8, 8], [5, 5, 8, 8, 8, 8, 8, 8],
   [2, 6, 8, 8, 8, 8, 8, 8], [3, 6, 8, 8, 8, 8, 8, 8], [4, 6, 8, 8, 8, 8, 8, 8],
   [5, 6, 8, 8, 8, 8, 8, 8], [6, 6, 8, 8, 8, 8, 8, 8]]

private def algebraData14 : List (List ℕ) :=
  [[2, 7, 8, 8, 8, 8, 8, 8], [3, 7, 8, 8, 8, 8, 8, 8], [4, 7, 8, 8, 8, 8, 8, 8],
   [5, 7, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8], [7, 7, 8, 8, 8, 8, 8, 8],
   [2, 8, 8, 8, 8, 8, 8, 8], [3, 8, 8, 8, 8, 8, 8, 8], [4, 8, 8, 8, 8, 8, 8, 8],
   [5, 8, 8, 8, 8, 8, 8, 8], [6, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8],
   [8, 8, 8, 8, 8, 8, 8, 8]]

private def allAlgebra : List (List ℕ) :=
  algebraData1 ++ algebraData2 ++ algebraData3 ++ algebraData4 ++
    algebraData5 ++ algebraData6 ++ algebraData7 ++ algebraData8 ++
    algebraData9 ++ algebraData10 ++ algebraData11 ++ algebraData12 ++
    algebraData13 ++ algebraData14

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem algebraChecked : profiles 8 = allAlgebra := by rfl

private def permutationData1 : List (List ℕ) :=
  [[1, 2, 3, 4, 5, 6, 0], [1, 2, 3, 4, 5, 0, 6], [1, 2, 3, 4, 6, 0, 5],
   [1, 2, 3, 4, 0, 6, 5], [1, 2, 3, 4, 0, 5, 6], [1, 2, 3, 5, 6, 0, 4],
   [1, 2, 3, 5, 0, 6, 4], [1, 2, 3, 5, 0, 4, 6], [1, 2, 3, 0, 5, 6, 4],
   [1, 2, 3, 0, 5, 4, 6], [1, 2, 3, 6, 0, 4, 5], [1, 2, 3, 0, 6, 4, 5],
   [1, 2, 3, 0, 4, 6, 5], [1, 2, 3, 0, 4, 5, 6], [1, 2, 4, 5, 6, 0, 3],
   [1, 2, 4, 5, 0, 6, 3], [1, 2, 4, 5, 0, 3, 6], [1, 2, 4, 0, 5, 6, 3],
   [1, 2, 4, 0, 5, 3, 6], [1, 2, 4, 6, 0, 3, 5], [1, 2, 4, 0, 6, 3, 5],
   [1, 2, 4, 0, 3, 6, 5], [1, 2, 4, 0, 3, 5, 6], [1, 2, 0, 4, 5, 6, 3],
   [1, 2, 0, 4, 5, 3, 6], [1, 2, 0, 4, 6, 3, 5], [1, 2, 0, 4, 3, 6, 5],
   [1, 2, 0, 4, 3, 5, 6], [1, 2, 5, 6, 0, 3, 4], [1, 2, 5, 0, 6, 3, 4],
   [1, 2, 5, 0, 3, 6, 4], [1, 2, 5, 0, 3, 4, 6]]

private def permutationData2 : List (List ℕ) :=
  [[1, 2, 0, 5, 6, 3, 4], [1, 2, 0, 5, 3, 6, 4], [1, 2, 0, 5, 3, 4, 6],
   [1, 2, 0, 3, 5, 6, 4], [1, 2, 0, 3, 5, 4, 6], [1, 2, 6, 0, 3, 4, 5],
   [1, 2, 0, 6, 3, 4, 5], [1, 2, 0, 3, 6, 4, 5], [1, 2, 0, 3, 4, 6, 5],
   [1, 2, 0, 3, 4, 5, 6], [1, 3, 4, 5, 6, 0, 2], [1, 3, 4, 5, 0, 6, 2],
   [1, 3, 4, 5, 0, 2, 6], [1, 3, 4, 0, 5, 6, 2], [1, 3, 4, 0, 5, 2, 6],
   [1, 3, 4, 6, 0, 2, 5], [1, 3, 4, 0, 6, 2, 5], [1, 3, 4, 0, 2, 6, 5],
   [1, 3, 4, 0, 2, 5, 6], [1, 3, 0, 4, 5, 6, 2], [1, 3, 0, 4, 5, 2, 6],
   [1, 3, 0, 4, 6, 2, 5], [1, 3, 0, 4, 2, 6, 5], [1, 3, 0, 4, 2, 5, 6],
   [1, 3, 5, 6, 0, 2, 4], [1, 3, 5, 0, 6, 2, 4], [1, 3, 5, 0, 2, 6, 4],
   [1, 3, 5, 0, 2, 4, 6], [1, 3, 0, 5, 6, 2, 4], [1, 3, 0, 5, 2, 6, 4],
   [1, 3, 0, 5, 2, 4, 6], [1, 3, 0, 2, 5, 6, 4]]

private def permutationData3 : List (List ℕ) :=
  [[1, 3, 0, 2, 5, 4, 6], [1, 3, 6, 0, 2, 4, 5], [1, 3, 0, 6, 2, 4, 5],
   [1, 3, 0, 2, 6, 4, 5], [1, 3, 0, 2, 4, 6, 5], [1, 3, 0, 2, 4, 5, 6],
   [1, 0, 3, 4, 5, 6, 2], [1, 0, 3, 4, 5, 2, 6], [1, 0, 3, 4, 6, 2, 5],
   [1, 0, 3, 4, 2, 6, 5], [1, 0, 3, 4, 2, 5, 6], [1, 0, 3, 5, 6, 2, 4],
   [1, 0, 3, 5, 2, 6, 4], [1, 0, 3, 5, 2, 4, 6], [1, 0, 3, 2, 5, 6, 4],
   [1, 0, 3, 2, 5, 4, 6], [1, 0, 3, 6, 2, 4, 5], [1, 0, 3, 2, 6, 4, 5],
   [1, 0, 3, 2, 4, 6, 5], [1, 0, 3, 2, 4, 5, 6], [1, 4, 5, 6, 0, 2, 3],
   [1, 4, 5, 0, 6, 2, 3], [1, 4, 5, 0, 2, 6, 3], [1, 4, 5, 0, 2, 3, 6],
   [1, 4, 0, 5, 6, 2, 3], [1, 4, 0, 5, 2, 6, 3], [1, 4, 0, 5, 2, 3, 6],
   [1, 4, 0, 2, 5, 6, 3], [1, 4, 0, 2, 5, 3, 6], [1, 4, 6, 0, 2, 3, 5],
   [1, 4, 0, 6, 2, 3, 5], [1, 4, 0, 2, 6, 3, 5]]

private def permutationData4 : List (List ℕ) :=
  [[1, 4, 0, 2, 3, 6, 5], [1, 4, 0, 2, 3, 5, 6], [1, 0, 4, 5, 6, 2, 3],
   [1, 0, 4, 5, 2, 6, 3], [1, 0, 4, 5, 2, 3, 6], [1, 0, 4, 2, 5, 6, 3],
   [1, 0, 4, 2, 5, 3, 6], [1, 0, 4, 6, 2, 3, 5], [1, 0, 4, 2, 6, 3, 5],
   [1, 0, 4, 2, 3, 6, 5], [1, 0, 4, 2, 3, 5, 6], [1, 0, 2, 4, 5, 6, 3],
   [1, 0, 2, 4, 5, 3, 6], [1, 0, 2, 4, 6, 3, 5], [1, 0, 2, 4, 3, 6, 5],
   [1, 0, 2, 4, 3, 5, 6], [1, 5, 6, 0, 2, 3, 4], [1, 5, 0, 6, 2, 3, 4],
   [1, 5, 0, 2, 6, 3, 4], [1, 5, 0, 2, 3, 6, 4], [1, 5, 0, 2, 3, 4, 6],
   [1, 0, 5, 6, 2, 3, 4], [1, 0, 5, 2, 6, 3, 4], [1, 0, 5, 2, 3, 6, 4],
   [1, 0, 5, 2, 3, 4, 6], [1, 0, 2, 5, 6, 3, 4], [1, 0, 2, 5, 3, 6, 4],
   [1, 0, 2, 5, 3, 4, 6], [1, 0, 2, 3, 5, 6, 4], [1, 0, 2, 3, 5, 4, 6],
   [1, 6, 0, 2, 3, 4, 5], [1, 0, 6, 2, 3, 4, 5]]

private def permutationData5 : List (List ℕ) :=
  [[1, 0, 2, 6, 3, 4, 5], [1, 0, 2, 3, 6, 4, 5], [1, 0, 2, 3, 4, 6, 5],
   [1, 0, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 0, 1], [2, 3, 4, 5, 0, 6, 1],
   [2, 3, 4, 5, 0, 1, 6], [2, 3, 4, 0, 5, 6, 1], [2, 3, 4, 0, 5, 1, 6],
   [2, 3, 4, 6, 0, 1, 5], [2, 3, 4, 0, 6, 1, 5], [2, 3, 4, 0, 1, 6, 5],
   [2, 3, 4, 0, 1, 5, 6], [2, 3, 0, 4, 5, 6, 1], [2, 3, 0, 4, 5, 1, 6],
   [2, 3, 0, 4, 6, 1, 5], [2, 3, 0, 4, 1, 6, 5], [2, 3, 0, 4, 1, 5, 6],
   [2, 3, 5, 6, 0, 1, 4], [2, 3, 5, 0, 6, 1, 4], [2, 3, 5, 0, 1, 6, 4],
   [2, 3, 5, 0, 1, 4, 6], [2, 3, 0, 5, 6, 1, 4], [2, 3, 0, 5, 1, 6, 4],
   [2, 3, 0, 5, 1, 4, 6], [2, 3, 0, 1, 5, 6, 4], [2, 3, 0, 1, 5, 4, 6],
   [2, 3, 6, 0, 1, 4, 5], [2, 3, 0, 6, 1, 4, 5], [2, 3, 0, 1, 6, 4, 5],
   [2, 3, 0, 1, 4, 6, 5], [2, 3, 0, 1, 4, 5, 6]]

private def permutationData6 : List (List ℕ) :=
  [[2, 0, 3, 4, 5, 6, 1], [2, 0, 3, 4, 5, 1, 6], [2, 0, 3, 4, 6, 1, 5],
   [2, 0, 3, 4, 1, 6, 5], [2, 0, 3, 4, 1, 5, 6], [2, 0, 3, 5, 6, 1, 4],
   [2, 0, 3, 5, 1, 6, 4], [2, 0, 3, 5, 1, 4, 6], [2, 0, 3, 1, 5, 6, 4],
   [2, 0, 3, 1, 5, 4, 6], [2, 0, 3, 6, 1, 4, 5], [2, 0, 3, 1, 6, 4, 5],
   [2, 0, 3, 1, 4, 6, 5], [2, 0, 3, 1, 4, 5, 6], [2, 4, 5, 6, 0, 1, 3],
   [2, 4, 5, 0, 6, 1, 3], [2, 4, 5, 0, 1, 6, 3], [2, 4, 5, 0, 1, 3, 6],
   [2, 4, 0, 5, 6, 1, 3], [2, 4, 0, 5, 1, 6, 3], [2, 4, 0, 5, 1, 3, 6],
   [2, 4, 0, 1, 5, 6, 3], [2, 4, 0, 1, 5, 3, 6], [2, 4, 6, 0, 1, 3, 5],
   [2, 4, 0, 6, 1, 3, 5], [2, 4, 0, 1, 6, 3, 5], [2, 4, 0, 1, 3, 6, 5],
   [2, 4, 0, 1, 3, 5, 6], [2, 0, 4, 5, 6, 1, 3], [2, 0, 4, 5, 1, 6, 3],
   [2, 0, 4, 5, 1, 3, 6], [2, 0, 4, 1, 5, 6, 3]]

private def permutationData7 : List (List ℕ) :=
  [[2, 0, 4, 1, 5, 3, 6], [2, 0, 4, 6, 1, 3, 5], [2, 0, 4, 1, 6, 3, 5],
   [2, 0, 4, 1, 3, 6, 5], [2, 0, 4, 1, 3, 5, 6], [2, 0, 1, 4, 5, 6, 3],
   [2, 0, 1, 4, 5, 3, 6], [2, 0, 1, 4, 6, 3, 5], [2, 0, 1, 4, 3, 6, 5],
   [2, 0, 1, 4, 3, 5, 6], [2, 5, 6, 0, 1, 3, 4], [2, 5, 0, 6, 1, 3, 4],
   [2, 5, 0, 1, 6, 3, 4], [2, 5, 0, 1, 3, 6, 4], [2, 5, 0, 1, 3, 4, 6],
   [2, 0, 5, 6, 1, 3, 4], [2, 0, 5, 1, 6, 3, 4], [2, 0, 5, 1, 3, 6, 4],
   [2, 0, 5, 1, 3, 4, 6], [2, 0, 1, 5, 6, 3, 4], [2, 0, 1, 5, 3, 6, 4],
   [2, 0, 1, 5, 3, 4, 6], [2, 0, 1, 3, 5, 6, 4], [2, 0, 1, 3, 5, 4, 6],
   [2, 6, 0, 1, 3, 4, 5], [2, 0, 6, 1, 3, 4, 5], [2, 0, 1, 6, 3, 4, 5],
   [2, 0, 1, 3, 6, 4, 5], [2, 0, 1, 3, 4, 6, 5], [2, 0, 1, 3, 4, 5, 6],
   [0, 2, 3, 4, 5, 6, 1], [0, 2, 3, 4, 5, 1, 6]]

private def permutationData8 : List (List ℕ) :=
  [[0, 2, 3, 4, 6, 1, 5], [0, 2, 3, 4, 1, 6, 5], [0, 2, 3, 4, 1, 5, 6],
   [0, 2, 3, 5, 6, 1, 4], [0, 2, 3, 5, 1, 6, 4], [0, 2, 3, 5, 1, 4, 6],
   [0, 2, 3, 1, 5, 6, 4], [0, 2, 3, 1, 5, 4, 6], [0, 2, 3, 6, 1, 4, 5],
   [0, 2, 3, 1, 6, 4, 5], [0, 2, 3, 1, 4, 6, 5], [0, 2, 3, 1, 4, 5, 6],
   [0, 2, 4, 5, 6, 1, 3], [0, 2, 4, 5, 1, 6, 3], [0, 2, 4, 5, 1, 3, 6],
   [0, 2, 4, 1, 5, 6, 3], [0, 2, 4, 1, 5, 3, 6], [0, 2, 4, 6, 1, 3, 5],
   [0, 2, 4, 1, 6, 3, 5], [0, 2, 4, 1, 3, 6, 5], [0, 2, 4, 1, 3, 5, 6],
   [0, 2, 1, 4, 5, 6, 3], [0, 2, 1, 4, 5, 3, 6], [0, 2, 1, 4, 6, 3, 5],
   [0, 2, 1, 4, 3, 6, 5], [0, 2, 1, 4, 3, 5, 6], [0, 2, 5, 6, 1, 3, 4],
   [0, 2, 5, 1, 6, 3, 4], [0, 2, 5, 1, 3, 6, 4], [0, 2, 5, 1, 3, 4, 6],
   [0, 2, 1, 5, 6, 3, 4], [0, 2, 1, 5, 3, 6, 4]]

private def permutationData9 : List (List ℕ) :=
  [[0, 2, 1, 5, 3, 4, 6], [0, 2, 1, 3, 5, 6, 4], [0, 2, 1, 3, 5, 4, 6],
   [0, 2, 6, 1, 3, 4, 5], [0, 2, 1, 6, 3, 4, 5], [0, 2, 1, 3, 6, 4, 5],
   [0, 2, 1, 3, 4, 6, 5], [0, 2, 1, 3, 4, 5, 6], [3, 4, 5, 6, 0, 1, 2],
   [3, 4, 5, 0, 6, 1, 2], [3, 4, 5, 0, 1, 6, 2], [3, 4, 5, 0, 1, 2, 6],
   [3, 4, 0, 5, 6, 1, 2], [3, 4, 0, 5, 1, 6, 2], [3, 4, 0, 5, 1, 2, 6],
   [3, 4, 0, 1, 5, 6, 2], [3, 4, 0, 1, 5, 2, 6], [3, 4, 6, 0, 1, 2, 5],
   [3, 4, 0, 6, 1, 2, 5], [3, 4, 0, 1, 6, 2, 5], [3, 4, 0, 1, 2, 6, 5],
   [3, 4, 0, 1, 2, 5, 6], [3, 0, 4, 5, 6, 1, 2], [3, 0, 4, 5, 1, 6, 2],
   [3, 0, 4, 5, 1, 2, 6], [3, 0, 4, 1, 5, 6, 2], [3, 0, 4, 1, 5, 2, 6],
   [3, 0, 4, 6, 1, 2, 5], [3, 0, 4, 1, 6, 2, 5], [3, 0, 4, 1, 2, 6, 5],
   [3, 0, 4, 1, 2, 5, 6], [3, 0, 1, 4, 5, 6, 2]]

private def permutationData10 : List (List ℕ) :=
  [[3, 0, 1, 4, 5, 2, 6], [3, 0, 1, 4, 6, 2, 5], [3, 0, 1, 4, 2, 6, 5],
   [3, 0, 1, 4, 2, 5, 6], [3, 5, 6, 0, 1, 2, 4], [3, 5, 0, 6, 1, 2, 4],
   [3, 5, 0, 1, 6, 2, 4], [3, 5, 0, 1, 2, 6, 4], [3, 5, 0, 1, 2, 4, 6],
   [3, 0, 5, 6, 1, 2, 4], [3, 0, 5, 1, 6, 2, 4], [3, 0, 5, 1, 2, 6, 4],
   [3, 0, 5, 1, 2, 4, 6], [3, 0, 1, 5, 6, 2, 4], [3, 0, 1, 5, 2, 6, 4],
   [3, 0, 1, 5, 2, 4, 6], [3, 0, 1, 2, 5, 6, 4], [3, 0, 1, 2, 5, 4, 6],
   [3, 6, 0, 1, 2, 4, 5], [3, 0, 6, 1, 2, 4, 5], [3, 0, 1, 6, 2, 4, 5],
   [3, 0, 1, 2, 6, 4, 5], [3, 0, 1, 2, 4, 6, 5], [3, 0, 1, 2, 4, 5, 6],
   [0, 3, 4, 5, 6, 1, 2], [0, 3, 4, 5, 1, 6, 2], [0, 3, 4, 5, 1, 2, 6],
   [0, 3, 4, 1, 5, 6, 2], [0, 3, 4, 1, 5, 2, 6], [0, 3, 4, 6, 1, 2, 5],
   [0, 3, 4, 1, 6, 2, 5], [0, 3, 4, 1, 2, 6, 5]]

private def permutationData11 : List (List ℕ) :=
  [[0, 3, 4, 1, 2, 5, 6], [0, 3, 1, 4, 5, 6, 2], [0, 3, 1, 4, 5, 2, 6],
   [0, 3, 1, 4, 6, 2, 5], [0, 3, 1, 4, 2, 6, 5], [0, 3, 1, 4, 2, 5, 6],
   [0, 3, 5, 6, 1, 2, 4], [0, 3, 5, 1, 6, 2, 4], [0, 3, 5, 1, 2, 6, 4],
   [0, 3, 5, 1, 2, 4, 6], [0, 3, 1, 5, 6, 2, 4], [0, 3, 1, 5, 2, 6, 4],
   [0, 3, 1, 5, 2, 4, 6], [0, 3, 1, 2, 5, 6, 4], [0, 3, 1, 2, 5, 4, 6],
   [0, 3, 6, 1, 2, 4, 5], [0, 3, 1, 6, 2, 4, 5], [0, 3, 1, 2, 6, 4, 5],
   [0, 3, 1, 2, 4, 6, 5], [0, 3, 1, 2, 4, 5, 6], [0, 1, 3, 4, 5, 6, 2],
   [0, 1, 3, 4, 5, 2, 6], [0, 1, 3, 4, 6, 2, 5], [0, 1, 3, 4, 2, 6, 5],
   [0, 1, 3, 4, 2, 5, 6], [0, 1, 3, 5, 6, 2, 4], [0, 1, 3, 5, 2, 6, 4],
   [0, 1, 3, 5, 2, 4, 6], [0, 1, 3, 2, 5, 6, 4], [0, 1, 3, 2, 5, 4, 6],
   [0, 1, 3, 6, 2, 4, 5], [0, 1, 3, 2, 6, 4, 5]]

private def permutationData12 : List (List ℕ) :=
  [[0, 1, 3, 2, 4, 6, 5], [0, 1, 3, 2, 4, 5, 6], [4, 5, 6, 0, 1, 2, 3],
   [4, 5, 0, 6, 1, 2, 3], [4, 5, 0, 1, 6, 2, 3], [4, 5, 0, 1, 2, 6, 3],
   [4, 5, 0, 1, 2, 3, 6], [4, 0, 5, 6, 1, 2, 3], [4, 0, 5, 1, 6, 2, 3],
   [4, 0, 5, 1, 2, 6, 3], [4, 0, 5, 1, 2, 3, 6], [4, 0, 1, 5, 6, 2, 3],
   [4, 0, 1, 5, 2, 6, 3], [4, 0, 1, 5, 2, 3, 6], [4, 0, 1, 2, 5, 6, 3],
   [4, 0, 1, 2, 5, 3, 6], [4, 6, 0, 1, 2, 3, 5], [4, 0, 6, 1, 2, 3, 5],
   [4, 0, 1, 6, 2, 3, 5], [4, 0, 1, 2, 6, 3, 5], [4, 0, 1, 2, 3, 6, 5],
   [4, 0, 1, 2, 3, 5, 6], [0, 4, 5, 6, 1, 2, 3], [0, 4, 5, 1, 6, 2, 3],
   [0, 4, 5, 1, 2, 6, 3], [0, 4, 5, 1, 2, 3, 6], [0, 4, 1, 5, 6, 2, 3],
   [0, 4, 1, 5, 2, 6, 3], [0, 4, 1, 5, 2, 3, 6], [0, 4, 1, 2, 5, 6, 3],
   [0, 4, 1, 2, 5, 3, 6], [0, 4, 6, 1, 2, 3, 5]]

private def permutationData13 : List (List ℕ) :=
  [[0, 4, 1, 6, 2, 3, 5], [0, 4, 1, 2, 6, 3, 5], [0, 4, 1, 2, 3, 6, 5],
   [0, 4, 1, 2, 3, 5, 6], [0, 1, 4, 5, 6, 2, 3], [0, 1, 4, 5, 2, 6, 3],
   [0, 1, 4, 5, 2, 3, 6], [0, 1, 4, 2, 5, 6, 3], [0, 1, 4, 2, 5, 3, 6],
   [0, 1, 4, 6, 2, 3, 5], [0, 1, 4, 2, 6, 3, 5], [0, 1, 4, 2, 3, 6, 5],
   [0, 1, 4, 2, 3, 5, 6], [0, 1, 2, 4, 5, 6, 3], [0, 1, 2, 4, 5, 3, 6],
   [0, 1, 2, 4, 6, 3, 5], [0, 1, 2, 4, 3, 6, 5], [0, 1, 2, 4, 3, 5, 6],
   [5, 6, 0, 1, 2, 3, 4], [5, 0, 6, 1, 2, 3, 4], [5, 0, 1, 6, 2, 3, 4],
   [5, 0, 1, 2, 6, 3, 4], [5, 0, 1, 2, 3, 6, 4], [5, 0, 1, 2, 3, 4, 6],
   [0, 5, 6, 1, 2, 3, 4], [0, 5, 1, 6, 2, 3, 4], [0, 5, 1, 2, 6, 3, 4],
   [0, 5, 1, 2, 3, 6, 4], [0, 5, 1, 2, 3, 4, 6], [0, 1, 5, 6, 2, 3, 4],
   [0, 1, 5, 2, 6, 3, 4], [0, 1, 5, 2, 3, 6, 4]]

private def permutationData14 : List (List ℕ) :=
  [[0, 1, 5, 2, 3, 4, 6], [0, 1, 2, 5, 6, 3, 4], [0, 1, 2, 5, 3, 6, 4],
   [0, 1, 2, 5, 3, 4, 6], [0, 1, 2, 3, 5, 6, 4], [0, 1, 2, 3, 5, 4, 6],
   [6, 0, 1, 2, 3, 4, 5], [0, 6, 1, 2, 3, 4, 5], [0, 1, 6, 2, 3, 4, 5],
   [0, 1, 2, 6, 3, 4, 5], [0, 1, 2, 3, 6, 4, 5], [0, 1, 2, 3, 4, 6, 5],
   [0, 1, 2, 3, 4, 5, 6]]

private def allPermutation : List (List ℕ) :=
  permutationData1 ++ permutationData2 ++ permutationData3 ++ permutationData4 ++
    permutationData5 ++ permutationData6 ++ permutationData7 ++ permutationData8 ++
    permutationData9 ++ permutationData10 ++ permutationData11 ++ permutationData12 ++
    permutationData13 ++ permutationData14

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem permutationChecked : avoidingPermutations 7 = allPermutation := by rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice1 :
    algebraData1.countP (lastPower · 3) = 0 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice2 :
    algebraData2.countP (lastPower · 3) = 0 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice3 :
    algebraData3.countP (lastPower · 3) = 1 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice4 :
    algebraData4.countP (lastPower · 3) = 11 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice5 :
    algebraData5.countP (lastPower · 3) = 5 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice6 :
    algebraData6.countP (lastPower · 3) = 8 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice7 :
    algebraData7.countP (lastPower · 3) = 9 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice8 :
    algebraData8.countP (lastPower · 3) = 18 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice9 :
    algebraData9.countP (lastPower · 3) = 13 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice10 :
    algebraData10.countP (lastPower · 3) = 18 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice11 :
    algebraData11.countP (lastPower · 3) = 24 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice12 :
    algebraData12.countP (lastPower · 3) = 18 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice13 :
    algebraData13.countP (lastPower · 3) = 18 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem algebraSlice14 :
    algebraData14.countP (lastPower · 3) = 3 := by
  decide_cbv

private theorem algebraCount : algebraCoefficient 8 3 = 146 := by
  unfold algebraCoefficient
  rw [← List.countP_eq_length_filter, algebraChecked]
  simp only [allAlgebra, List.countP_append, algebraSlice1, algebraSlice2, algebraSlice3, algebraSlice4,
    algebraSlice5, algebraSlice6, algebraSlice7, algebraSlice8,
    algebraSlice9, algebraSlice10, algebraSlice11, algebraSlice12,
    algebraSlice13, algebraSlice14, Nat.reduceAdd]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice1 :
    permutationData1.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 7 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice2 :
    permutationData2.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 10 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice3 :
    permutationData3.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 11 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice4 :
    permutationData4.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 12 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice5 :
    permutationData5.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 9 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice6 :
    permutationData6.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 13 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice7 :
    permutationData7.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 12 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice8 :
    permutationData8.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 16 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice9 :
    permutationData9.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 10 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice10 :
    permutationData10.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 14 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice11 :
    permutationData11.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 13 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice12 :
    permutationData12.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 12 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice13 :
    permutationData13.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 10 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem permutationSlice14 :
    permutationData14.countP (fun p => rightToLeftMinima (fundamental p) == 3) = 1 := by
  decide_cbv

private theorem permutationCount : permutationCoefficient 7 3 = 150 := by
  unfold permutationCoefficient
  rw [← List.countP_eq_length_filter, permutationChecked]
  simp only [allPermutation, List.countP_append, permutationSlice1, permutationSlice2, permutationSlice3, permutationSlice4,
    permutationSlice5, permutationSlice6, permutationSlice7, permutationSlice8,
    permutationSlice9, permutationSlice10, permutationSlice11, permutationSlice12,
    permutationSlice13, permutationSlice14, Nat.reduceAdd]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice1 :
    permutationData1.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 16 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice2 :
    permutationData2.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 14 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice3 :
    permutationData3.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 13 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice4 :
    permutationData4.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 9 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice5 :
    permutationData5.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 14 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice6 :
    permutationData6.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 13 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice7 :
    permutationData7.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 12 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice8 :
    permutationData8.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 6 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice9 :
    permutationData9.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 12 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice10 :
    permutationData10.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 13 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice11 :
    permutationData11.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 2 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice12 :
    permutationData12.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 13 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice13 :
    permutationData13.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 6 := by
  decide_cbv

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem shiftedSlice14 :
    permutationData14.countP (fun p => rightToLeftMinima (fundamental p) == 2) = 1 := by
  decide_cbv

private theorem shiftedCount : permutationCoefficient 7 2 = 144 := by
  unfold permutationCoefficient
  rw [← List.countP_eq_length_filter, permutationChecked]
  simp only [allPermutation, List.countP_append, shiftedSlice1, shiftedSlice2, shiftedSlice3, shiftedSlice4,
    shiftedSlice5, shiftedSlice6, shiftedSlice7, shiftedSlice8,
    shiftedSlice9, shiftedSlice10, shiftedSlice11, shiftedSlice12,
    shiftedSlice13, shiftedSlice14, Nat.reduceAdd]

/-- The mismatch persists if the permutation statistic is increased by one
to match the minimum finite tensor exponent. -/
theorem OMA.mo_315409_shifted_mismatch :
    algebraCoefficient 8 3 ≠ permutationCoefficient 7 2 := by
  rw [algebraCount, shiftedCount]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315409.main) := by
  intro claims
  have h : algebraCoefficient 8 3 = permutationCoefficient 7 3 := claims.2.2 6 3
  rw [algebraCount, permutationCount] at h
  contradiction
