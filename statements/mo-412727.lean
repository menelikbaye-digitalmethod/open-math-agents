import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Ring.Parity

/-!
# A weight-preserving bijection on permutations

Source: https://mathoverflow.net/questions/412727
Credit: @koganei

Both sides use canonical disjoint-cycle notation on `Fin n`, with the least
letter first in each cycle and cycles in increasing order of least letter.
This lists every permutation exactly once, including the empty permutation.
In the subdiagonal Dyck path of the question, each horizontal ascent ends at
the index of a right-to-left minimum of the flattened word. Its length is the
number of letters since the preceding such index (or the beginning).
-/

namespace OMA.S_mo_412727

/-- A cycle with a distinguished first letter and its ordered remaining letters. -/
abbrev Cycle (n : ℕ) := Fin n × List (Fin n)

def word {n : ℕ} (cs : List (Cycle n)) : List (Fin n) :=
  cs.flatMap (fun c => c.1 :: c.2)

def canonical {n : ℕ} (cs : List (Cycle n)) : Prop :=
  (word cs).Perm (List.finRange n) ∧
    (∀ c ∈ cs, ∀ x ∈ c.2, c.1 < x) ∧ cs.Pairwise (fun c d => c.1 < d.1)

abbrev Permutations (n : ℕ) := {cs : List (Cycle n) // canonical cs}

/-- Fix the colour of the first cycle to represent simultaneous colour interchange. -/
abbrev OddColoured (n : ℕ) := {cs : List (Cycle n × Bool) //
  canonical (cs.map Prod.fst) ∧ (∀ c ∈ cs, Odd (1 + c.1.2.length)) ∧
    (cs.head?.map Prod.snd).getD false = false}

/-- `run` counts the letters since the last peak. A suffix minimum ends an ascent. -/
def oddAscents {n : ℕ} (run : ℕ) : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => if xs.all (fun y => decide (x < y)) then
      (run + 1) % 2 + oddAscents 0 xs
    else oddAscents (run + 1) xs

theorem main : ∀ n : ℕ, ∃ e : Permutations n ≃ OddColoured n,
    ∀ p, oddAscents 0 (word p.val) = (e p).val.length := by
  sorry

end OMA.S_mo_412727
