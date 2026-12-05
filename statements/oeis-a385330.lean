import Mathlib.Data.Rat.Floor

/-!
# The unique replacement in Nagy's rotating-star construction
Source: https://oeis.org/A385330 (Tamas Sandor Nagy, June 2025)
Credit: @NOELOO6

Coordinates are in turns. A regular m-star is represented by all lifts
of its m vertices to the rational line, namely its first point plus an
integer multiple of 1/m. The previous star's last point has lift one
step behind its first point. The floor formula finds the first point of
each grid strictly ahead of that lift; the construction takes the nearest
one among all older stars and the current star, then bisects the gap.
The index t of a stage corresponds to the star of order t+1.

The result characterizes every overlap. Integer turns are the origin
of the circle. The second point of the 2-star revisits the 1-star there.
-/

namespace OMA.S_oeis_a385330

structure Star where
  order : ℕ
  phase : ℚ
deriving DecidableEq

def onGrid (s : Star) (q : ℚ) : Prop := ∃ j : ℤ,q=s.phase+j/s.order

def lastPoint (s : Star) := s.phase-1/s.order

def nextOn (s : Star) (t : ℚ) : ℚ :=
  s.phase+((⌊(t-s.phase)*s.order⌋:ℤ)+1)/s.order

def nextPoint (c : Star) (older : List Star) (t : ℚ) : ℚ :=
  older.foldr (fun s b => min (nextOn s t) b) (nextOn c t)

structure Scene where
  current : Star
  older : List Star
deriving DecidableEq

def step (s : Scene) : Scene :=
  let l:=lastPoint s.current
  let u:=nextPoint s.current s.older l
  ⟨⟨s.current.order+1,(l+u)/2⟩,s.current::s.older⟩

def stage : ℕ → Scene
  | 0 => ⟨⟨1,0⟩,[]⟩
  | n+1 => step (stage n)

theorem main : ∀ i j : ℕ, i < j → ∀ q : ℚ,
    (onGrid (stage i).current q ∧ onGrid (stage j).current q) ↔
      i=0 ∧ j=1 ∧ ∃ k : ℤ,q=k := by
  sorry

end OMA.S_oeis_a385330
