import Mathlib

/-!
# Coefficient sums for the Stern–Brocot subtree from 0 to 1

A061313 counts the fewest operations from 1, with doubling or subtraction
of 1. All paths ending at a positive number stay positive, since a
nonpositive integer cannot return to the positive integers.

Encode a rational endpoint by (p,g), denoting p/(p+g). Mediation adds
these pairs componentwise. In the OEIS enumeration, indices 0 and 1 give
the endpoints 0/1 and 1/1. For n≥2 the index of the mediant in the
ordinary binary heap is n−1. The most significant bit is removed and
the remaining bits select left (0) or right (1) intervals.

The continued fraction uses the ceiling Euclidean algorithm, stopping
when the current quotient is integral. Its single term at 1/1 is 1.
Sources: OEIS A061313, A007305, A007306. The related statement in
Left to Solve PR 38892 uses the same interior indices and the same
continued fraction for the length question A008687.
-/

namespace OMA.S_oeis_a061313

inductive PathCost : ℕ → ℕ → Prop
  | start : PathCost 1 0
  | double {n k : ℕ} : PathCost n k → PathCost (2*n) (k+1)
  | subtract {n k : ℕ} : PathCost (n+2) k → PathCost (n+1) (k+1)

noncomputable def steps (n : ℕ) := sInf {k : ℕ | PathCost n k}

def path (m : ℕ) : List Bool :=
  if m<2 then [] else path (m/2)++[m%2==1]
termination_by m
decreasing_by omega

def walk (u v : ℕ×ℕ) : List Bool → ℕ×ℕ
  | [] => u+v
  | false::w => walk u (u+v) w
  | true::w => walk (u+v) v w

def sbFrac (n : ℕ) : ℕ×ℕ :=
  if n=0 then (0,1) else if n=1 then (1,1) else
    let z := walk (0,1) (1,0) (path (n-1))
    (z.1,z.1+z.2)

def hirzSum (p q : ℕ) : ℕ :=
  if h : q=0 then 0 else if p%q=0 then p/q else
    p/q+1+hirzSum q (q-p%q)
termination_by q
decreasing_by
  have hh := Nat.mod_lt p (Nat.pos_of_ne_zero h)
  omega

theorem main : ∀ n : ℕ, 1≤n → hirzSum (sbFrac n).1 (sbFrac n).2=steps n+2 := by
  sorry

end OMA.S_oeis_a061313
