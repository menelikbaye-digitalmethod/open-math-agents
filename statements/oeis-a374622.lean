import Mathlib

/-!
# A374622. Maximum order of a chordal ring mixed graph with diameter k

Source: https://oeis.org/A374622
Graph definition and even-diameter conjecture: https://doi.org/10.3390/sym16091135
Credit: @sarveshkapre

Use Definition 7 with the forward arc i → i+1 and the chord from an even
position i to i+c, traversable in both directions. The coordinate of the
single ring is ZMod 1. The diameter is the least uniform upper bound on
directed walk length.

The sequence starts at diameter 3. The printed generating function prepends
the two coefficients 2 and 4 before the first actual sequence value 8.
The series identity below clears the printed denominator. The leading
coefficients make no graph claim for diameters 1 or 2.
-/

namespace OMA.S_oeis_a374622

abbrev Vertex (s : ℕ) := ZMod 1 × ZMod (2*s)

def step (s : ℕ) (c : ℤ) (x : Vertex s) (chord : Bool) : Vertex s :=
  if chord then
    if x.2.val % 2 = 0 then (x.1+1,x.2+c) else (x.1-1,x.2-c)
  else (x.1,x.2+1)

def Reach (s : ℕ) (c : ℤ) : ℕ → Vertex s → Vertex s → Prop
  | 0, x, y => y = x
  | n+1, x, y => ∃ k, Reach s c n (step s c x k) y

def DiamLE (s : ℕ) (c : ℤ) (k : ℕ) : Prop :=
  ∀ x y : Vertex s, ∃ n ≤ k, Reach s c n x y

def Diameter (s : ℕ) (c : ℤ) (k : ℕ) : Prop :=
  DiamLE s c k ∧ ∀ j < k, ¬ DiamLE s c j

def orders (k : ℕ) : Set ℕ :=
  {N | ∃ s : ℕ, ∃ c : ℤ, 0 < s ∧ 0 < c ∧ c < 2*(s:ℤ) ∧ Odd c ∧
    N = 2*s ∧ Diameter s c k}

def predicted (k : ℕ) : ℕ :=
  if k % 2 = 1 then 2 * ((k + 1) / 2) ^ 2
  else if k % 4 = 0 then 2 * (k / 2) ^ 2 + 2
  else 2 * (k / 2) * (k / 2 - 1) + 4

open PowerSeries

theorem main :
    (∀ k : ℕ, 3 ≤ k → IsGreatest (orders k) (predicted k)) ∧
    (mk (fun n => (predicted (n + 1) : ℤ)) *
      ((1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3) ^ 2) =
    2 * (1 + X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 +
      4 * X ^ 6 - X ^ 7 + X ^ 8)) := by
  sorry

end OMA.S_oeis_a374622
