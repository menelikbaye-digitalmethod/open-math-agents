import Mathlib.Data.Nat.Find

/-!
# Iterated deletion in the triangular column game

Sources: https://oeis.org/A376239 and https://oeis.org/A376238
Conjecture of Ali Sada and M. F. Hasler (October 2024)
Credit: @NOELOO6

Internally columns, slots and labels start at zero. Column c initially
has labels T(c), ..., T(c)+c from bottom to top. On finding the next
label at the bottom of column i, its remaining slots shift down and
the top of every subsequent column moves to the previous column.
Thus the old column and slot below specify the entry at each new cell.

At deletion level r the retained positions consist of r consecutive
letters per row. Before retained group t, the first t deleted runs
had lengths 1 through t; the retained zero-based address of i is
i + T(i/r). The functions entry and firstOfRun use the published
one-based indexing. Every run of k-1 copies of k must be preceded
by r smaller entries.
-/
namespace OMA.S_oeis_a376238
open Classical
noncomputable section

abbrev Word := ℕ → ℕ

abbrev Board := ℕ → ℕ → ℕ

def tri : ℕ → ℕ | 0 => 0 | n+1 => tri n+n+1

def skip (j x : ℕ) := if x<j then x else x+1

def initial : Board := fun c s => tri c+s

def oldCol (i c s : ℕ) := if s=c then skip i c else c

def oldSlot (i c s : ℕ) := if s=c then skip i c else if c=i then s+1 else s

def advance (b : Board) (i : ℕ) : Board := fun c s => b (oldCol i c s) (oldSlot i c s)

def choose (b : Board) (n : ℕ) := if h : ∃ i,b i 0=n then Nat.find h else 0

def board : ℕ → Board | 0 => initial | n+1 => advance (board n) (choose (board n) n)

def game (n : ℕ) := choose (board n) n

def kept (r i : ℕ) := i+tri (i/r)

def erase (r : ℕ) (w : Word) : Word := fun i => w (kept r i)

def layers (first : Word) : ℕ → Word
  | 0 => first
  | n+1 => erase (n+1) (layers first n)

def entry (r n : ℕ) := layers game (r-1) (n-1)+1

def firstOfRun (r k : ℕ) := (k-1)*r+tri (k-2)+1

theorem main : (∀ n,1≤n → entry 2 n=entry 1 (n*(n+1)/2)) ∧
    ∀ r k : ℕ, 2≤r → 2≤k →
    (∀ u<r,entry r (firstOfRun r k-r+u)<k) ∧
    (∀ j<k-1,entry r (firstOfRun r k+j)=k) := by
  sorry

end
end OMA.S_oeis_a376238
