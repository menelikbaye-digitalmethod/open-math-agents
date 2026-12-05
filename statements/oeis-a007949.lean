import Mathlib

namespace OMA.S_oeis_a007949

abbrev Word := ℕ → Bool

def HasPrefix (w : Word) (xs : List Bool) : Prop :=
  ∀ i : ℕ, ∀ h : i < xs.length, w i = xs[i]

/-- A cube anywhere in the infinite word is a cube at the end of a finite prefix. -/
def CubeFree (w : Word) : Prop :=
  ∀ before period : List Bool, period ≠ [] → ¬HasPrefix w (before ++ period ++ period ++ period)

def LexLE (w v : Word) : Prop :=
  w = v ∨ ∃ i : ℕ, (∀ j < i, w j = v j) ∧ w i = false ∧ v i = true

def A : List ℕ := [1,42,39,42,39,42,28]

def B : List ℕ := [42,39,42,39,35,7,32,7,35,7,32,7,35,7,32,4]

def C : List ℕ := A ++ A ++ [1] ++ B ++ [39] ++ B ++ [39] ++ B

/-- Hasler's group at a positive input with 3-adic valuation e. -/
def group (e : ℕ) : List ℕ := C.take (C.length - 2*e) ++ [28]

/-- The first two exceptional zeros have already been emitted. The six other
initial lengths and the successively appended ruler-controlled groups follow. -/
def lengths : ℕ → List ℕ
  | 0 => [1,3,2,7,15,13]
  | j+1 => lengths j ++ group (padicValNat 3 (j+1))

/-- An ordinary chunk of positive length l copies the first l−1 symbols and ends in one. -/
def chunk (w : Word) (l : ℕ) : List Bool := (List.range (l-1)).map w ++ [true]

def prediction (w : Word) (j : ℕ) : List Bool := [false,false] ++ (lengths j).flatMap (chunk w)

/-- The finite ruler prediction in the example and program of A286940 for
Wilson's lexicographically earliest infinite binary cubefree word A282317. -/
def Statement : Prop :=
  ∃ w : Word, CubeFree w ∧ (∀ v : Word, CubeFree v → LexLE w v) ∧
    ∀ j : ℕ, j ≤ 3^8 → HasPrefix w (prediction w j)

theorem main : Statement := by sorry

end OMA.S_oeis_a007949
