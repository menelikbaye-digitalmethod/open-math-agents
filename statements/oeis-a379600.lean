import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Sort

/-!
# Strict nesting in the greedy sequence of primitive right triangles
Source: Felix Huber, https://oeis.org/A379600.
Credit: @jatin6

We generate all sequence terms up to an arbitrary semiperimeter bound by
Euclid's parametrization, as in the source. Each greedy choice minimizes
semiperimeter, breaking ties by area. In a convex open triangle, strict
containment of the three vertices suffices for strict containment of their hull.
-/

namespace OMA.S_oeis_a379600

structure Triangle where
  short : ℕ
  long : ℕ
  hyp : ℕ
  deriving DecidableEq, Repr

def Triangle.semi (t : Triangle) : ℕ := (t.short + t.long + t.hyp) / 2

def primitive (t : Triangle) : Prop :=
  0 < t.short ∧ t.short < t.long ∧ t.long < t.hyp ∧
  t.short^2 + t.long^2 = t.hyp^2 ∧ t.short.gcd t.long = 1

def parametrized (m n : ℕ) : Triangle :=
  let a := m*m - n*n
  let b := 2*m*n
  ⟨min a b, max a b, m*m+n*n⟩

def candidates (bound : ℕ) : List Triangle :=
  (List.range (bound.sqrt + 1)).flatMap fun m =>
    (List.range m).filterMap fun n =>
      if 0 < n ∧ m*(m+n) ≤ bound ∧ m.gcd n = 1 ∧ (m-n)%2 = 1 then
        some (parametrized m n) else none

def before (s t : Triangle) : Bool :=
  decide (s.semi < t.semi ∨
    (s.semi = t.semi ∧ s.short*s.long ≤ t.short*t.long))

/-- Ascending greedy prefix. The seed has index one in the OEIS entry. -/
def prefixThrough (bound : ℕ) : List Triangle :=
  if bound < 6 then [] else
    (List.insertionSort (fun s t => before s t = true) (candidates bound) |>.foldl (fun acc t =>
      let prev := acc.headD ⟨3,4,5⟩
      if prev.short < t.short ∧ prev.long < t.long ∧ prev.hyp < t.hyp then
        t :: acc else acc) [⟨3,4,5⟩]).reverse

def inside (outer : Triangle) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1 * outer.long + p.2 * outer.short < (outer.short : ℝ) * outer.long

def sqDist (p q : ℝ × ℝ) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

def strictlyFits (inner outer : Triangle) : Prop :=
  ∃ p q r : ℝ × ℝ, inside outer p ∧ inside outer q ∧ inside outer r ∧
    sqDist p q = (inner.short : ℝ)^2 ∧ sqDist p r = (inner.long : ℝ)^2 ∧
    sqDist q r = (inner.hyp : ℝ)^2

/-- At every consecutive pair no smaller-semiperimeter primitive outer
triangle strictly encloses the previous triangle, in any orientation. -/
theorem main : ∀ (bound i : ℕ) (prev next outer : Triangle),
    (prefixThrough bound)[i]? = some prev →
    (prefixThrough bound)[i+1]? = some next →
    primitive outer → outer.semi < next.semi → ¬ strictlyFits prev outer := by
  sorry

end OMA.S_oeis_a379600
