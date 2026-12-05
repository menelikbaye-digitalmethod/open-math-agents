import Mathlib

/-!
# A164032: ON cells of a 2-dimensional cellular automaton

Source: https://oeis.org/A164032

The %N line: number of "ON" cells in a certain 2-dimensional cellular automaton.
From the comments: "This automaton starts with one ON cell and evolves according to the rule
that a cell is ON in a given generation if and only if the number of ON cells, among the cell
itself and its eight nearest neighbors, was exactly one in the preceding generation."

Conjectures (formula section of the entry):
1. "It appears that this is the self-generating sequence defined by the following process:
   start with s={1,9} and repeatedly extend by concatenating s with 4*s, thus obtaining
   {1,9} -> {1,9,4,36} -> {1,9,4,36,4,36,16,144},... , etc."
2. "Also, it appears that if n=2^k+j, with n>2 and 1<=j<=2^k, then a(n)=4a(j), with a(1)=1,
   a(2)=9."
N. J. A. Sloane (Jul 21 2014) writes that both assertions are not difficult to prove and
sketches the argument.

Formalization notes.
* Cells are points of `ℤ × ℤ`; `box q` is the 3 X 3 block made of `q` and its eight
  nearest neighbors. A configuration is the finite set of ON cells.
* `step C` keeps exactly the cells `q` whose block contains exactly one ON cell of `C`. Only
  cells in the block of some ON cell can qualify, so filtering `C.biUnion box` loses nothing.
* `gen 0` is the single ON cell at the origin, and `a n = (gen (n - 1)).card`: the offset is 1
  and `a 1 = 1` counts the starting configuration.
* Conjecture 1 says that each stage `s k` of the process is the initial segment of length
  `2^(k+1)` of the sequence `a 1, a 2, ...`. Conjecture 2 is stated for all `k` and `j` with
  `2^k + j > 2` and `1 ≤ j ≤ 2^k`. The two are joined by a conjunction.
-/

namespace OMA.S_oeis_a164032

/-- The three integers `x - 1, x, x + 1`. -/
def win (x : ℤ) : Finset ℤ := {x - 1, x, x + 1}

/-- The cell `q` together with its eight nearest neighbors. -/
def box (q : ℤ × ℤ) : Finset (ℤ × ℤ) := win q.1 ×ˢ win q.2

/-- One generation: a cell is ON iff exactly one cell of its block was ON. -/
def step (C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (C.biUnion box).filter (fun q => (C.filter (fun p => p ∈ box q)).card = 1)

/-- The configuration after `g` generations, starting from one ON cell. -/
def gen : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | g + 1 => step (gen g)

/-- A164032, offset 1. -/
def a (n : ℕ) : ℕ := (gen (n - 1)).card

/-- The stages of the self-generating process: `{1,9}`, then `s` followed by `4*s`. -/
def s : ℕ → List ℕ
  | 0 => [1, 9]
  | k + 1 => s k ++ (s k).map (fun x => 4 * x)

/-- Both conjectures of the entry. -/
theorem main :
    (∀ k : ℕ, (List.range (2 ^ (k + 1))).map (fun i => a (i + 1)) = s k) ∧
    (∀ k j : ℕ, 2 < 2 ^ k + j → 1 ≤ j → j ≤ 2 ^ k → a (2 ^ k + j) = 4 * a j) := by
  sorry

end OMA.S_oeis_a164032
