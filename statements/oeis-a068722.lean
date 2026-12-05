import Mathlib

/-!
# A068722: Zumkeller's conjecture relating A068722 to A255437 (false as stated)

Source: https://oeis.org/A068722
Credit: @ivillar

Status: false as stated (counterexample n = 1: a(1) = 35, while the first occurrence of 2*1+1 = 3 in A255437
is at position 3; also A255437(35) = 9, not 3), kept as the target of a disproof.

A068722 (offset 0, R. H. Hardin): number of solenoidal flows (flow in = flow out) in a 3 X 3 square array with
integer velocities -n .. n; data 1, 35, 247, 925, 2501, 5551, ...
A255437 (offset 1): in positive integers, replace k^2 with the first k odd numbers; data 1, 2, 3, 1, 3, 5, 6,
7, 8, 1, 3, 5, 10, 11, ...

Conjecture (Reinhard Zumkeller, Mar 23 2015): A255437(a(n)) = 2*n+1, i.e. a(n) = gives the position of the
first occurrence of 2*n+1 in A255437.
(On the data, A255437(a(n)) = (2n+1)^2 and a(n) is the position of the first occurrence of (2n+1)^2, for
n <= 24; this is not part of the statement.)

Formalization: the flows, as in the example of the entry. The 3 X 3 cells are joined by 12 interior walls:
h i j (i < 3, j < 2) gives the velocity to the right through the wall between cells (i, j) and (i, j+1), and
v i j (i < 2, j < 3) the velocity downwards through the wall between cells (i, j) and (i+1, j). A velocity in
-n..n is stored as k - n with k < 2n+1; the outer walls carry velocity 0 (as in the examples of the entry).
At every cell the flow in (through the walls to the left and above) equals the flow out (through the walls to
the right and below). a(n) is the number of such flows.
A255437 is the concatenation of the blocks B(x) = [1, 3, ..., 2k-1] if x = k^2 and B(x) = [x] otherwise, for
x = 1, 2, 3, ...; A255437(m) is its m-th term (m >= 1), which lies in the blocks of x <= m (every block is
nonempty). `main` is the conjecture: for every n, A255437(a(n)) = 2n+1, and 2n+1 does not occur in A255437 at
any position i with 1 <= i < a(n).
-/

namespace OMA.S_oeis_a068722

/-- The velocity through the wall to the right of cell (i, j); 0 on the outer walls (j = 2). -/
def hv (n : ℕ) (h : Fin 3 → Fin 2 → Fin (2 * n + 1)) (i j : ℕ) : ℤ :=
  if hi : i < 3 then (if hj : j < 2 then ((h ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) : ℤ) - n else 0) else 0

/-- The velocity through the wall below cell (i, j); 0 on the outer walls (i = 2). -/
def vv (n : ℕ) (v : Fin 2 → Fin 3 → Fin (2 * n + 1)) (i j : ℕ) : ℤ :=
  if hi : i < 2 then (if hj : j < 3 then ((v ⟨i, hi⟩ ⟨j, hj⟩ : ℕ) : ℤ) - n else 0) else 0

/-- Flow in = flow out at every cell (i, j) of the 3 X 3 array. -/
def IsFlow (n : ℕ) (h : Fin 3 → Fin 2 → Fin (2 * n + 1)) (v : Fin 2 → Fin 3 → Fin (2 * n + 1)) : Prop :=
  ∀ i j : Fin 3,
    (if (j : ℕ) = 0 then 0 else hv n h i ((j : ℕ) - 1)) + (if (i : ℕ) = 0 then 0 else vv n v ((i : ℕ) - 1) j) =
      hv n h i j + vv n v i j

/-- A068722: the number of solenoidal flows with velocities in -n..n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : (Fin 3 → Fin 2 → Fin (2 * n + 1)) × (Fin 2 → Fin 3 → Fin (2 * n + 1)) // IsFlow n p.1 p.2}

/-- The block of x: the first k odd numbers if x = k^2, and [x] otherwise. -/
def blk (x : ℕ) : List ℕ :=
  match (List.range (x + 1)).find? (fun k => decide (k * k = x)) with
  | some k => (List.range k).map (fun i => 2 * i + 1)
  | none => [x]

/-- A255437 (offset 1): the m-th term of the concatenation of the blocks of 1, 2, 3, ... -/
def A255437 (m : ℕ) : ℕ := ((List.range m).flatMap (fun x => blk (x + 1))).getD (m - 1) 0

/-- Zumkeller's conjecture, kept as the target of a disproof. -/
theorem main : ∀ n : ℕ, A255437 (a n) = 2 * n + 1 ∧
    ∀ i : ℕ, 1 ≤ i → i < a n → A255437 i ≠ 2 * n + 1 := by
  sorry

end OMA.S_oeis_a068722
