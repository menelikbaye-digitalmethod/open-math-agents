import Mathlib

/-!
# A335793: Number of hare pop-stack sortable Cayley permutations

Source: https://oeis.org/A335793
Credit: Michael De Vlieger (sequence), Colin Barker (conjecture)
Text credit: OEIS Foundation, CC BY-SA 4.0.

Cerbai identifies the sortable words with the Cayley permutations avoiding
231, 312 and 2121. Bean, Bell and Ollson give an unambiguous insertion grammar
for that class in Section 5.2 of https://arxiv.org/abs/2505.08480.

The fields s through g count grammar derivations from the eight nonterminals
by the number of inserted letters. Substitute the two rules that insert no
letter (A can start from S, and C from F) in the transition. The field initial
counts the empty suffix used by a one-letter terminal. Add the empty Cayley
permutation at length zero. Barker's recurrence starts at length four.
-/

namespace OMA.S_oeis_a335793

structure State where
  s : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  initial : ℤ

def step (x : State) : State where
  s := x.a + x.b + x.c + x.initial
  a := 2 * x.a + 2 * x.b + 2 * x.c + 2 * x.initial
  b := x.b + x.d + x.e + x.initial
  c := x.a + x.b + x.c + x.f + x.g
  d := x.d + x.initial
  e := x.b + x.e
  f := x.a + x.f + x.g
  g := x.a + x.f + x.g
  initial := 0

def seed : State where
  s := 0
  a := 0
  b := 0
  c := 0
  d := 0
  e := 0
  f := 0
  g := 0
  initial := 1

def run : ℕ → State
  | 0 => seed
  | n + 1 => step (run n)

def observe (x : State) : ℤ := x.s

def count : ℕ → ℤ
  | 0 => 1
  | n + 1 => observe (run (n + 1))

theorem main : ∀ n : ℕ,
    count (n + 4) = 5 * count (n + 3) - 6 * count (n + 2) + 4 * count (n + 1) := by sorry

end OMA.S_oeis_a335793
