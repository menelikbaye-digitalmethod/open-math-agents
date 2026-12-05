import Mathlib

/-!
Lucilla Blessing's A383977 records merge positions. A Fibonacci run has an
older left child, a smaller right child, and a last merge at their boundary.
Blessing derives this merge schedule in her fairy-sequence theorem (p. 15).
Jörg Arndt's subset-lex order is ordinary lexicographic order on lists of
set positions in increasing order. Translating positions from 0,...,w-1 to
-w,...,-1 preserves this order and makes leading zero extension invisible.
-/
namespace OMA.S_oeis_a383977

inductive Run | item | merge (left right : Run)
def size : Run → ℕ
  | .item => 1
  | .merge a b => size a + size b
def positions : Run → List ℕ
  | .item => []
  | .merge a b => positions a ++ (positions b).map (size a + ·) ++ [size a]
def fibRun : ℕ → Run
  | 0 => .item
  | 1 => .merge .item .item
  | n+2 => .merge (fibRun (n+1)) (fibRun n)

noncomputable def legalSets (w : ℕ) : Finset (List ℤ) :=
  (((Finset.Icc (-(w:ℤ)) (-1)).powerset.image (fun s => s.sort (·≤·))).filter
    (fun l => l≠[] ∧ l.Pairwise (fun a b => a+1<b)))
noncomputable def backwards (w : ℕ) : List (List ℤ) := (legalSets w).sort (·≥·)
def value (l : List ℤ) : ℕ := (l.map (fun i => Nat.fib (i.natAbs+1))).sum

def Statement : Prop :=
  (∀ w, positions (fibRun w) = (backwards w).map value) ∧
  (∀ w, (positions (fibRun w)).IsPrefix (positions (fibRun (w+1)))) ∧
  (∀ m : ℕ, ∃ w, m < (positions (fibRun w)).length)

theorem main : Statement := by sorry
end OMA.S_oeis_a383977
