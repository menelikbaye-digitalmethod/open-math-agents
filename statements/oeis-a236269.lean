import Mathlib

/-!
# OEIS A236269: First differences of Stanley sequence S(0,4) (A005487).

Source: https://oeis.org/A236269

OEIS: "m=4 is the first case where the first differences look almost random."
This is an informal remark. The statement below is a precise substitute: the set of differences
is not bounded above.
-/

namespace OMA.S_oeis_a236269

def nxt (L : List ℕ) : ℕ :=
  ((List.range' (L.headD 0 + 1) (L.headD 0 + 1)).find?
    (fun m => L.all (fun x => L.all (fun y => decide (x + m ≠ 2 * y))))).getD (2 * L.headD 0 + 1)

def terms : ℕ → List ℕ
  | 0 => [4, 0]
  | n + 1 => nxt (terms n) :: terms n

def s : ℕ → ℕ
  | 0 => 0
  | n + 1 => (terms n).headD 0

def a (n : ℕ) : ℕ := s n - s (n - 1)

theorem main : ¬ BddAbove (a '' Set.Ici 1) := by
  sorry

end OMA.S_oeis_a236269
